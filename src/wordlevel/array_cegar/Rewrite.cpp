#include "Rewrite.h"
#include "ArrayDomain.h"
#include "Formula.h"
#include "FormulaEvaluation.h"
#include "Replay.h"

#include <algorithm>
#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

namespace car::arrays {

namespace {

// Trace the current run of unequal values at this address. Only the
// boundary and its predecessor can contribute a symbolic slot address.
std::pair<Address, size_t> FindSymbolicAddress(const Replay &r, const Pair &q, size_t t, const BitVector &z) {
    const auto &model = r.abstraction;
    const auto &ir = model.IR();
    size_t k = t;
    while (k) {
        const auto &v = r.v[k - 1];
        if (v.Read(ir, q.lhs, z) == v.Read(ir, q.rhs, z)) break;
        --k;
    }
    using Item = std::pair<Id, size_t>;
    std::vector<Item> work;
    std::set<Item> seen;
    for (Term term : {q.lhs, q.rhs}) {
        if (term.uniform) continue;
        work.emplace_back(term.id, k);
        if (k) work.emplace_back(term.id, k - 1);
    }
    std::optional<Item> best;
    while (!work.empty()) {
        const auto [x, s] = work.back();
        work.pop_back();
        if (!seen.emplace(x, s).second) continue;
        const auto &n = ir.Node(x);
        const auto &v = r.v[s];
        if (n.tag == BTOR2_TAG_write) {
            auto a = n.args[1];
            if (!model.Constant(a) && v.Scalar(a) == z &&
                (!best || s > best->second || (s == best->second && a < best->first)))
                best = Item{a, s};
            work.emplace_back(n.args[0], s);
        } else if (n.tag == BTOR2_TAG_ite) {
            work.emplace_back(n.args[v.Scalar(n.args[0]).IsOne() ? 1 : 2], s);
        } else if (s == k && k && model.Next().count(x)) {
            work.emplace_back(model.Next().at(x), k - 1);
        } else if (!s && model.Inits().count(x)) {
            const auto init = model.Inits().at(x);
            if (ir.Sort(ir.Node(init).sortId).tag == BTOR2_TAG_SORT_array) work.emplace_back(init, 0);
        }
    }
    if (best) return {model.OriginalAddress(best->first), best->second};
    return {Address::Constant(z), t};
}

void RequestConflictSlot(const Replay &r, const Conflict &conflict, AnalysisResult &result,
                         std::string_view reason) {
    const auto &[t, q] = conflict;
    std::pair<Address, size_t> target{Address::Witness(q), t};
    if (r.v.at(t).equal.at(q)) {
        BitVector difference;
        if (EqualAt(r, q, t, &difference)) throw std::logic_error("expected unequal arrays");
        target = FindSymbolicAddress(r, q, t, difference);
    }
    const auto &[a, s] = target;
    if (!r.RequestSlotOnMiss(result.batch, q.group, a, s, r.v[s].AddressValue(a)))
        throw std::logic_error("comparison difference already covered by a point");
    if (!result.verbose) return;
    result.details.push_back("direct slot group=" + std::to_string(q.group) + " conflict=" +
                             std::to_string(t) + " source=" + std::to_string(s) + " reason=" + std::string(reason));
}

struct RewriteTerms {
    size_t source;
    Term lhs, rhs;
    bool init, step;
};

Term ArrayTerm(const Btor2IR &ir, Id id) {
    const auto &node = ir.Node(id);
    if (ir.Sort(node.sortId).tag == BTOR2_TAG_SORT_bitvec) return {id, true};
    return node.tag == BTOR2_TAG_const ? Term{node.args[0], true} : Term{id};
}

RewriteTerms SelectRewriteTerms(const ArrayAbstraction &model, const Conflict &conflict) {
    const auto &[t, q] = conflict;
    if (!t && (model.ExpandsInit(q.lhs) || model.ExpandsInit(q.rhs))) return {0, q.lhs, q.rhs, true, false};
    const auto &next = model.Next();
    if (t && !q.lhs.uniform && !q.rhs.uniform && next.count(q.lhs.id) && next.count(q.rhs.id))
        return {t - 1, ArrayTerm(model.IR(), next.at(q.lhs.id)), ArrayTerm(model.IR(), next.at(q.rhs.id)),
                false, true};
    return {t, q.lhs, q.rhs, false, false};
}

struct Store {
    Id index, data;
};
struct Path {
    Term root;
    std::vector<Store> writes; // outermost first
};

Path FollowArrayPath(const ArrayAbstraction &model, const ReplayFrame &frame, Formulas &f, Term term,
                     bool init, std::vector<Expr> &conditions) {
    Path path;
    while (!term.uniform) {
        const auto &n = model.IR().Node(term.id);
        const auto &a = n.args;
        if (n.tag == BTOR2_TAG_write) {
            path.writes.push_back({a[1], a[2]});
            term = ArrayTerm(model.IR(), a[0]);
        } else if (n.tag == BTOR2_TAG_ite) {
            const bool yes = frame.Scalar(a[0]).IsOne();
            Expr condition = f.Scalar(a[0]);
            conditions.push_back(yes ? condition : f.Not(condition));
            term = ArrayTerm(model.IR(), a[yes ? 1 : 2]);
        } else if (init && model.Inits().count(n.id)) {
            term = ArrayTerm(model.IR(), model.Inits().at(n.id));
        } else {
            if (n.tag != BTOR2_TAG_state && n.tag != BTOR2_TAG_input)
                throw std::logic_error("array rewrite did not reach a root");
            break;
        }
    }
    path.root = term;
    return path;
}

struct Decomposition {
    Expr gamma, chi;
    Pair roots;
    std::map<Address, Id> indices; // static address keys and source IDs
};

Decomposition Decompose(const Replay &replay, const RewriteTerms &terms, Id group, Formulas &f) {
    const auto &model = replay.abstraction;
    const auto &frame = replay.v.at(terms.source);
    std::vector<Expr> conditions, checks;
    if (terms.init) conditions.push_back(f.First());
    Path x = FollowArrayPath(model, frame, f, terms.lhs, terms.init, conditions);
    Path y = FollowArrayPath(model, frame, f, terms.rhs, terms.init, conditions);
    Decomposition d{f.And(conditions), 0, Pair::Make(group, x.root, y.root), {}};

    // Remove every write on the left, then every write on the right.
    // The opposite side of a check retains exactly its unprocessed stores.
    auto eliminate = [&](Path &side, const Path &opposite) {
        for (const auto &[index, data] : side.writes) {
            const Address j = model.OriginalAddress(index);
            if (d.indices.count(j)) continue; // syntactically shadowed
            const Expr address = f.Scalar(index);
            Expr read = opposite.root.uniform ? f.Scalar(opposite.root.id)
                                              : f.ReadValue(model.RootRead(opposite.root.id, j));
            for (auto it = opposite.writes.rbegin(); it != opposite.writes.rend(); ++it)
                read = f.Ite(f.Equal(address, f.Scalar(it->index)), f.Scalar(it->data), read);
            std::vector<Expr> alternatives;
            for (const auto &[key, prev] : d.indices)
                alternatives.push_back(f.Equal(address, f.Scalar(prev)));
            alternatives.push_back(f.Equal(f.Scalar(data), read));
            checks.push_back(f.Or(alternatives));
            d.indices.emplace(j, index);
        }
        side.writes.clear();
    };
    eliminate(x, y);
    eliminate(y, x);
    d.chi = f.And(checks);
    return d;
}

bool WitnessSurvivesWrites(const ReplayFrame &frame, const Decomposition &d, const Btor2IR &ir) {
    if (frame.equal.at(d.roots)) return false;
    const auto &w = frame.omega.at(d.roots);
    if (frame.Read(ir, d.roots.lhs, w) == frame.Read(ir, d.roots.rhs, w)) return false;
    for (const auto &[address, id] : d.indices)
        if (frame.AddressValue(address) == w) return false;
    return true;
}

// The circuit needs every branch of the accepted formula, including ports
// which will not be used in this particular supporting-read traversal.
void RegisterSymbols(const Replay &replay, Expr premise, RefinementBatch &batch) {
    const auto &old = replay.build.Snapshot();
    for (Expr e : FormulaNodes(replay.abstraction, {premise})) {
        const auto &f = replay.abstraction.Expression(e);
        if (f.op == Op::Read && !f.read.original && !old.reads.count(f.read)) batch.reads.insert(f.read);
        if ((f.op == Op::Pair || f.op == Op::Witness) && !old.pairs.count(f.pair)) batch.pairs.insert(f.pair);
    }
}

// Traverse each component of F separately. In particular, a new root
// comparison or witness is a leaf whose value is not present in v.
std::set<Read> CollectSupportingReads(const Replay &replay, size_t s, std::vector<Expr> work,
                                      FormulaValues &values) {
    const auto &model = replay.abstraction;
    const auto &frame = replay.v.at(s);
    std::set<Read> reads;
    std::vector<Id> source;
    auto record = [&](const Read &r) {
        if (reads.insert(r).second && r.address.kind == Address::Kind::Native) source.push_back(r.address.id);
    };

    std::unordered_set<Expr> seen;
    while (!work.empty()) {
        Expr e = work.back();
        work.pop_back();
        if (!seen.insert(e).second) continue;
        const auto &f = model.Expression(e);
        if (f.op == Op::Scalar) source.push_back(f.scalar);
        if (f.op == Op::Read) record(f.read);
        if (f.op == Op::Ite) {
            work.push_back(f.args[0]);
            work.push_back(f.args[Evaluate(replay, s, f.args[0], values).IsOne() ? 1 : 2]);
            continue;
        }
        if (f.op == Op::And || f.op == Op::Or) {
            auto decisive = std::find_if(f.args.begin(), f.args.end(), [&](Expr operand) {
                return Evaluate(replay, s, operand, values).IsOne() == (f.op == Op::Or);
            });
            if (decisive != f.args.end()) {
                work.push_back(*decisive);
                continue;
            }
        }
        work.insert(work.end(), f.args.begin(), f.args.end());
    }

    std::unordered_set<Id> visited;
    while (!source.empty()) {
        const auto &node = model.IR().Node(source.back());
        source.pop_back();
        if (!visited.insert(node.id).second) continue;
        if (node.tag == BTOR2_TAG_input || node.tag == BTOR2_TAG_state) continue;
        const auto &a = node.args;
        if (node.tag == BTOR2_TAG_read) {
            record(model.OriginalReads().at(node.id));
        } else if (model.Comparisons().count(node.id)) {
            const auto &q = model.Comparisons().at(node.id);
            if (q.lhs.uniform && q.rhs.uniform && !(q.lhs == q.rhs)) {
                source.push_back(q.lhs.id);
                source.push_back(q.rhs.id);
            }
        } else if (node.tag == BTOR2_TAG_ite) {
            source.push_back(a[0]);
            source.push_back(a[frame.Scalar(a[0]).IsOne() ? 1 : 2]);
        } else if ((node.tag == BTOR2_TAG_and || node.tag == BTOR2_TAG_or) &&
                   model.IR().Sort(node.sortId).width == 1) {
            const bool decisive = node.tag == BTOR2_TAG_or;
            if (frame.Scalar(a[0]).IsOne() == decisive)
                source.push_back(a[0]);
            else if (frame.Scalar(a[1]).IsOne() == decisive)
                source.push_back(a[1]);
            else {
                source.push_back(a[0]);
                source.push_back(a[1]);
            }
        } else {
            for (unsigned i = 0; i < node.OperandCount(); ++i) source.push_back(a.at(i));
        }
    }
    return reads;
}

} // namespace

void RefineEqualityConflict(const Replay &replay, const Conflict &conflict, AnalysisResult &result) {
    auto &model = replay.abstraction;
    const auto &[t, q] = conflict;
    const auto &old = replay.build.Snapshot();
    auto fallback = [&](const char *reason) { RequestConflictSlot(replay, conflict, result, reason); };
    if (!model.Options().lemmas) return fallback("lemmas disabled");

    Formulas f(model);
    const auto terms = SelectRewriteTerms(model, conflict);
    const size_t s = terms.source;
    const auto &frame = replay.v.at(s);
    const auto d = Decompose(replay, terms, q.group, f);
    const auto &r = d.roots;
    const bool equal = replay.v.at(t).equal.at(q);
    FormulaValues values;
    const bool chi = Evaluate(replay, s, d.chi, values).IsOne();
    Lemma lemma;
    lemma.step = terms.step;
    lemma.conclusion = q;
    lemma.positive = !equal;
    std::vector<Expr> premises{d.gamma};

    if (!chi) {
        if (!equal) throw std::logic_error("write mismatch in an equal array pair");
        premises.push_back(f.Not(d.chi));
    } else {
        // Only matching writes require an extensional comparison of the
        // roots. Their registered comparison bit may itself be incorrect.
        const bool same = EqualAt(replay, r, s);
        if (!same && !equal) return fallback("writes repaired the root differences");
        if (same == equal) throw std::logic_error("array rewrite is inconsistent with conflict");
        if (!terms.step && r == q) return fallback("same-frame self implication");
        if (same) {
            premises.push_back(d.chi);
            premises.push_back(f.Comparison(r));
        } else if (r.lhs.uniform && r.rhs.uniform) {
            // Count symbolic addresses, including distinct terms aliased in v.
            if (AtCapacity(d.indices.size(), model.IndexWidth(q.group)))
                return fallback("writes may cover the domain");
            premises.push_back(f.Not(f.Comparison(r)));
        } else {
            premises.push_back(f.Not(f.Comparison(r)));
            if (!d.indices.empty()) {
                if (old.pairs.count(r) && !WitnessSurvivesWrites(frame, d, model.IR()))
                    return fallback("no surviving root witness");
                lemma.witness = r;
                const Expr w = f.Witness(r);
                std::vector<Id> indices;
                for (const auto &[key, id] : d.indices) indices.push_back(id);
                std::sort(indices.begin(), indices.end());
                for (Id id : indices) premises.push_back(f.Not(f.Equal(w, f.Scalar(id))));
            }
        }
    }

    lemma.premise = f.And(premises);
    if (lemma.premise == f.Bool(false)) return fallback("contradictory premise");
    if (old.lemmas.count(lemma)) return fallback("lemma already active");
    if (result.verbose)
        result.details.push_back("conflict=" + std::to_string(t) + " source=" + std::to_string(s) + " lemma=" +
                                 (terms.step ? "step" : "same") + " premise=" + std::to_string(lemma.premise) +
                                 (lemma.positive ? " implies eq(" : " implies neq(") + std::to_string(q.lhs.id) +
                                 "," + std::to_string(q.rhs.id) + ")");
    auto &batch = result.batch;
    if (batch.lemmas.insert(lemma).second) RegisterSymbols(replay, lemma.premise, batch);
    // Even if the batch already contains this lemma, a different source
    // frame can require other delays and a different branch of the same ite.
    for (const auto &read : CollectSupportingReads(replay, s, std::move(premises), values)) {
        const Id group = model.ArrayGroup(read.array);
        const bool missed = replay.RequestSlotOnMiss(batch, group, read.address, s, frame.AddressValue(read.address));
        if (missed && result.verbose) {
            result.details.push_back("support source=" + std::to_string(s) +
                                     " array=" + std::to_string(read.array) + " address=" +
                                     DescribeAddress(read.address));
        }
    }
}

} // namespace car::arrays
