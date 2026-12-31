#include "ArrayAbstraction.h"
#include "ArrayDomain.h"
#include "Formula.h"

#include <algorithm>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_set>

namespace car {
using namespace arrays;

ArrayAbstraction::ArrayAbstraction(const Btor2IR &ir, ArrayOptions options) : m_ir(ir), m_options(options) {
    ir.ValidateSupportedArrays();
    IndexGroups();
    IndexValues();
    IndexInitialTerms();

    auto term = [&](Id id) {
        const auto &node = ir.Node(id);
        return node.tag == BTOR2_TAG_const ? Term{node.args[0], true} : Term{id};
    };
    for (const auto &n : ir.Nodes()) {
        const auto &[a, b, c] = n.args;
        if ((n.tag == BTOR2_TAG_eq || n.tag == BTOR2_TAG_neq) && m_groups.count(a)) {
            const auto q = Pair::Make(ArrayGroup(a), term(a), term(b));
            m_pairs.emplace(n.id, q);
            if (!(q.lhs == q.rhs) && !(q.lhs.uniform && q.rhs.uniform)) m_initialPairs.insert(q);
        } else if (n.tag == BTOR2_TAG_read || n.tag == BTOR2_TAG_write) {
            m_native.emplace(ArrayGroup(a), b);
            if (n.tag == BTOR2_TAG_read) m_reads.emplace(n.id, Read{n.id, a, OriginalAddress(b)});
        }
    }
    for (const auto &[id, r] : m_reads) m_firstRead.emplace(std::make_pair(r.array, r.address), id);
}

void ArrayAbstraction::IndexGroups() {
    const auto &ir = m_ir;
    // Temporary union-find over array values, including cross-time init/next.
    // Scalar dependencies (addresses, conditions and data) do not merge groups.
    std::unordered_map<int64_t, int64_t> parent;
    std::unordered_map<int64_t, unsigned> rank;
    auto array = [&](int64_t id) {
        const auto &node = ir.Node(id);
        return node.sortId && ir.Sort(node.sortId).tag == BTOR2_TAG_SORT_array;
    };
    auto find = [&](int64_t id) {
        parent.try_emplace(id, id);
        int64_t root = id;
        while (parent.at(root) != root) root = parent.at(root);
        while (parent.at(id) != id) {
            const int64_t nextParent = parent.at(id);
            parent.at(id) = root;
            id = nextParent;
        }
        return root;
    };
    auto merge = [&](int64_t lhs, int64_t rhs) {
        if (ir.Node(lhs).sortId != ir.Node(rhs).sortId)
            throw std::runtime_error("array dependency requires matching array sorts");
        lhs = find(lhs);
        rhs = find(rhs);
        if (lhs == rhs) return;
        if (rank[lhs] < rank[rhs]) std::swap(lhs, rhs);
        parent.at(rhs) = lhs;
        if (rank[lhs] == rank[rhs]) ++rank[lhs];
    };
    for (const auto &node : ir.Nodes()) {
        switch (node.tag) {
        case BTOR2_TAG_eq:
        case BTOR2_TAG_neq:
            if (array(node.args[0])) merge(node.args[0], node.args[1]);
            break;
        case BTOR2_TAG_const:
        case BTOR2_TAG_input:
        case BTOR2_TAG_state:
            if (array(node.id)) find(node.id);
            break;
        case BTOR2_TAG_write: merge(node.id, node.args[0]); break;
        case BTOR2_TAG_ite:
            if (array(node.id)) {
                merge(node.id, node.args[1]);
                merge(node.id, node.args[2]);
            }
            break;
        case BTOR2_TAG_init:
        case BTOR2_TAG_next:
            if (!(node.tag == BTOR2_TAG_init ? m_init : m_next).emplace(node.args[0], node.args[1]).second)
                throw std::runtime_error("duplicate init/next definition");
            if (array(node.args[0]) && array(node.args[1])) merge(node.args[0], node.args[1]);
            break;
        default: break;
        }
    }
    // Public representatives are original minimum IDs, independent of union
    // order, rank and unordered-map iteration.
    std::unordered_map<int64_t, int64_t> minimum;
    for (const auto &[id, unused] : parent) {
        (void)unused;
        const int64_t root = find(id);
        auto [it, inserted] = minimum.emplace(root, id);
        if (!inserted) it->second = std::min(it->second, id);
    }
    for (const auto &[id, root] : parent) {
        const int64_t group = minimum.at(root);
        m_groups.emplace(id, group);
        auto &roots = m_roots[group];
        const auto tag = ir.Node(id).tag;
        if (tag == BTOR2_TAG_input || tag == BTOR2_TAG_state) roots.push_back(id);
    }
    for (auto &[group, roots] : m_roots) {
        (void)group;
        std::sort(roots.begin(), roots.end());
    }
}

// Reads can control writes in other groups. The joint combinational order
// depends only on PropertyIR, even when the next build uses different slots.
void ArrayAbstraction::IndexValues() {
    std::unordered_map<Id, bool> done; // false while on the DFS stack
    std::vector<std::pair<Id, unsigned>> work;
    for (const auto &root : m_ir.Nodes()) {
        switch (root.tag) {
        case BTOR2_TAG_init:
        case BTOR2_TAG_next:
        case BTOR2_TAG_bad:
        case BTOR2_TAG_constraint:
        case BTOR2_TAG_output:
        case BTOR2_TAG_fair:
        case BTOR2_TAG_justice: continue;
        default: break;
        }
        if (!done.try_emplace(root.id, false).second) continue;
        work.emplace_back(root.id, 0);
        while (!work.empty()) {
            auto &[id, next] = work.back();
            const auto &node = m_ir.Node(id);
            if (next < node.OperandCount()) {
                const Id child = std::abs(node.args.at(next++));
                auto [it, inserted] = done.try_emplace(child, false);
                if (inserted)
                    work.emplace_back(child, 0);
                else if (!it->second)
                    throw std::runtime_error("cyclic array/scalar expression at " + std::to_string(child));
            } else {
                if (node.tag != BTOR2_TAG_input && node.tag != BTOR2_TAG_state) m_valueOrder.push_back(id);
                done.at(id) = true;
                work.pop_back();
            }
        }
    }
}

// Intern the expanded array DAG without substituting any scalar operands.
// An init alias reuses its RHS identity. Never unroll next here.
void ArrayAbstraction::IndexInitialTerms() {
    using Key = std::tuple<Btor2Tag, Id, Id, size_t, size_t>;
    std::map<Key, size_t> keys;
    auto intern = [&](Key k) { return keys.emplace(k, keys.size() + 1).first->second; };
    std::unordered_set<Id> active;
    for (const auto &[id, group] : m_groups) {
        if (m_initial.count(id)) continue;
        std::vector<std::pair<Id, bool>> work{{id, false}};
        while (!work.empty()) {
            auto [x, post] = work.back();
            work.pop_back();
            if (m_initial.count(x)) continue;
            const auto &node = m_ir.Node(x);
            const auto &a = node.args;
            if (!post) {
                if (!active.insert(x).second)
                    throw std::runtime_error("cyclic array initialization at " + std::to_string(x));
                work.emplace_back(x, true);
                if (node.tag == BTOR2_TAG_write) work.emplace_back(a[0], false);
                if (node.tag == BTOR2_TAG_ite) {
                    work.emplace_back(a[1], false);
                    work.emplace_back(a[2], false);
                }
                if (m_init.count(x) && m_groups.count(m_init.at(x))) work.emplace_back(m_init.at(x), false);
                continue;
            }
            active.erase(x);
            InitialTerm result{};
            if (node.tag == BTOR2_TAG_write) {
                const auto &base = m_initial.at(a[0]);
                result = {intern({node.tag, a[1], a[2], base.identity, 0}), 0, base.expanded};
            } else if (node.tag == BTOR2_TAG_ite) {
                const auto &yes = m_initial.at(a[1]), &no = m_initial.at(a[2]);
                result = {intern({node.tag, a[0], 0, yes.identity, no.identity}), 0,
                          yes.expanded || no.expanded};
            } else if (node.tag == BTOR2_TAG_const || m_init.count(x)) {
                Id rhs = node.tag == BTOR2_TAG_const ? a[0] : m_init.at(x);
                result = m_groups.count(rhs)
                             ? m_initial.at(rhs)
                             : InitialTerm{intern({BTOR2_TAG_const, rhs, 0, 0, 0}), rhs, false};
                result.expanded = node.tag != BTOR2_TAG_const;
            } else {
                result = {intern({node.tag, x, 0, 0, 0}), 0, false};
            }
            m_initial.emplace(x, result);
        }
    }
}

bool ArrayAbstraction::ExpandsInit(Term t) const { return !t.uniform && m_initial.at(t.id).expanded; }

Initial ArrayAbstraction::InitialValue(const Pair &q) const {
    auto initial = [&](Term t) { return t.uniform ? InitialTerm{0, t.id, false} : m_initial.at(t.id); };
    auto a = initial(q.lhs), b = initial(q.rhs);
    if ((a.identity && a.identity == b.identity) || (a.defaultValue && a.defaultValue == b.defaultValue))
        return {Initial::Kind::Same};
    if (a.defaultValue && b.defaultValue) return {Initial::Kind::Defaults, a.defaultValue, b.defaultValue};
    return {};
}

uint32_t ArrayAbstraction::IndexWidth(Id group) const {
    return m_ir.Sort(m_ir.Sort(m_ir.Node(group).sortId).indexSort).width;
}

std::optional<BitVector> ArrayAbstraction::Constant(Id id) const {
    return m_ir.Constant(id);
}

Address ArrayAbstraction::OriginalAddress(Id id) const {
    if (auto value = Constant(id)) return Address::Constant(*value);
    return Address::Native(id);
}

Read ArrayAbstraction::RootRead(Id root, const Address &address) const {
    auto it = m_firstRead.find({root, address});
    return it == m_firstRead.end() ? Read{0, root, address} : m_reads.at(it->second);
}

ArrayAbstraction::Precision ArrayAbstraction::InitialPrecision() const {
    Precision p;
    p.pairs = m_initialPairs;
    if (!m_options.initialConstantSlots) return p;

    // A point replicates every root and visits every array term in its group.
    // Bound only the speculative first build: large constant write chains can
    // otherwise cost quadratic space and time. Refinement remains unrestricted.
    size_t remainingBits = 16 * 1024;   // index literals and root cells
    size_t remainingVisits = 64 * 1024; // pointwise translations
    std::map<Id, size_t> visits;
    for (const auto &[id, group] : m_groups) ++visits[group];
    for (const auto &[id, read] : m_reads) ++visits[ArrayGroup(read.array)];
    for (const auto &q : m_initialPairs) visits[q.group] += 3; // comparison and two witness reads

    // m_native indexes ordinary read and write operands by canonical group.
    // Deduplicate by bit pattern, including signed references and literal aliases.
    for (const auto &[group, roots] : m_roots) {
        const auto width = IndexWidth(group);
        const auto element = m_ir.Sort(m_ir.Node(group).sortId).elementSort;
        const auto dataWidth = m_ir.Sort(element).width;
        if (width > remainingBits || roots.size() > (remainingBits - width) / dataWidth) continue;
        const size_t bits = width + roots.size() * dataWidth;
        const size_t perPoint = visits.at(group);
        const size_t limit = std::min(remainingBits / bits, remainingVisits / perPoint);
        if (!limit) continue;
        std::set<Address> fixed;
        auto it = m_native.lower_bound({group, std::numeric_limits<Id>::min()});
        for (; it != m_native.end() && it->first == group && fixed.size() <= limit; ++it)
            if (auto value = Constant(it->second)) fixed.insert(Address::Constant(*value));
        if (fixed.empty() || fixed.size() > limit) continue;

        const bool full = m_options.earlyExpand && width < std::numeric_limits<size_t>::digits &&
                          EarlyExpand(fixed.size(), width);
        const size_t count = full ? size_t{1} << width : fixed.size();
        if (count > limit) continue;
        remainingBits -= count * bits;
        remainingVisits -= count * perPoint;
        if (full) {
            p.full.insert(group);
        } else {
            for (const auto &address : fixed) p.targets.push_back({group, address, 0});
        }
    }
    return p;
}

Expr ArrayAbstraction::Intern(Formula f) {
    auto &symbols = m_formulas.symbols;
    auto position = symbols.lower_bound(f);
    if (position != symbols.end() && !(f < position->first)) return position->second;

    // Children are already interned. Only port registration can change across builds.
    const Expr id = m_formulas.byId.size() + 1;
    f.witness = 0;
    for (Expr e : f.args) {
        if (!e || e >= id) throw std::invalid_argument("invalid formula dependency");
        const Expr child = Expression(e).witness;
        if (!child || child == f.witness) continue;
        if (f.witness && !(Expression(f.witness).pair == Expression(child).pair))
            throw std::invalid_argument("multiple witnesses in a lemma");
        f.witness = child;
    }
    auto width = [&](size_t i) { return Expression(f.args[i]).width; };
    bool valid = f.args.empty();
    f.width = 1;
    switch (f.op) {
    case Op::Scalar: f.width = m_ir.Sort(m_ir.Node(f.scalar).sortId).width; break;
    case Op::Constant:
        valid = valid && f.bits.size() <= std::numeric_limits<uint32_t>::max() &&
                f.bits.find_first_not_of("01") == std::string::npos;
        f.width = static_cast<uint32_t>(f.bits.size());
        break;
    case Op::Read:
        if (f.read.original) valid = valid && m_reads.at(f.read.original) == f.read;
        f.width = m_ir.Sort(m_ir.Sort(m_ir.Node(f.read.array).sortId).elementSort).width;
        break;
    case Op::Witness:
        f.width = IndexWidth(f.pair.group);
        f.witness = id;
        break;
    case Op::Pair:
    case Op::First: break;
    case Op::Not:
        valid = f.args.size() == 1;
        if (valid) f.width = width(0);
        break;
    case Op::And:
    case Op::Or:
        valid = std::all_of(f.args.begin(), f.args.end(), [&](Expr e) { return Expression(e).width == 1; });
        break;
    case Op::Equal: valid = f.args.size() == 2 && width(0) == width(1); break;
    case Op::Ite:
        valid = f.args.size() == 3 && width(0) == 1 && width(1) == width(2);
        if (valid) f.width = width(1);
        break;
    default: valid = false; break;
    }
    if (!valid || !f.width) throw std::invalid_argument("invalid lemma operand");

    auto entry = symbols.emplace_hint(position, std::move(f), id);
    try {
        m_formulas.byId.push_back(&entry->first);
    } catch (...) {
        symbols.erase(entry);
        throw;
    }
    return id;
}

void ArrayAbstraction::CheckBuild(const BuildResult &build) const {
    if (build.owner != this) throw std::invalid_argument("foreign array abstraction build");
}

size_t ArrayAbstraction::SlotCount(const BuildResult &build) const {
    size_t count = 0;
    for (const auto &[group, points] : build.Ports().points)
        for (const auto &p : points) count += p.cells.size();
    return count;
}

void ArrayAbstraction::ValidateAddress(Id g, const Address &a, const Precision &p) const {
    if (ArrayGroup(g) != g) throw std::invalid_argument("noncanonical group");
    switch (a.kind) {
    case Address::Kind::Native:
        if (m_native.count({g, a.id}) && m_ir.Sort(m_ir.Node(a.id).sortId).width == IndexWidth(g) &&
            OriginalAddress(a.id) == a)
            return;
        break;
    case Address::Kind::Constant:
        if (a.bits.size() == IndexWidth(g) && a.bits.find_first_not_of("01") == std::string::npos &&
            a.id == 0 && a.pair == Pair{})
            return;
        break;
    case Address::Kind::Witness:
        if (a.pair.group == g && p.pairs.count(a.pair) && a == Address::Witness(a.pair)) return;
        break;
    }
    throw std::invalid_argument("invalid array address source or width for group " + std::to_string(g));
}

void ArrayAbstraction::ValidateAuxiliaryPair(const Pair &q) const {
    if (!(q.lhs < q.rhs) || q.lhs.uniform || ArrayGroup(q.group) != q.group)
        throw std::invalid_argument("noncanonical auxiliary pair");
    const auto &sort = m_ir.Sort(m_ir.Node(q.group).sortId);
    for (Term t : {q.lhs, q.rhs}) {
        const auto &n = m_ir.Node(t.id);
        if (t.uniform
                ? n.sortId != sort.elementSort
                : (ArrayGroup(t.id) != q.group || (n.tag != BTOR2_TAG_state && n.tag != BTOR2_TAG_input)))
            throw std::invalid_argument("invalid auxiliary root pair");
    }
}

void ArrayAbstraction::ValidateSupportRead(const Read &r, const Precision &p) const {
    auto tag = m_ir.Node(r.array).tag;
    if (r.original || !(r == RootRead(r.array, r.address)) ||
        (tag != BTOR2_TAG_input && tag != BTOR2_TAG_state) || r.address.kind == Address::Kind::Witness)
        throw std::invalid_argument("invalid support port");
    ValidateAddress(ArrayGroup(r.array), r.address, p);
}

void ArrayAbstraction::ValidateLemmas(const std::set<Lemma> &lemmas, const Precision &p) const {
    std::vector<Expr> roots;
    roots.reserve(lemmas.size());
    for (const auto &l : lemmas) {
        if (!p.pairs.count(l.conclusion) || !l.premise || l.premise > m_formulas.byId.size() ||
            Expression(l.premise).width != 1)
            throw std::invalid_argument("invalid lemma conclusion or predicate");
        const Expr witness = Expression(l.premise).witness;
        if (bool(witness) != l.witness.has_value() ||
            (witness && (l.witness->group != l.conclusion.group || !(Expression(witness).pair == *l.witness))))
            throw std::invalid_argument("incorrect lemma witness binding");
        roots.push_back(l.premise);
    }
    for (Expr e : FormulaNodes(*this, std::move(roots))) {
        const auto &f = Expression(e);
        if (f.op == Op::Read && !f.read.original && !p.reads.count(f.read))
            throw std::invalid_argument("unregistered support read");
        if ((f.op == Op::Pair || f.op == Op::Witness) && !p.pairs.count(f.pair))
            throw std::invalid_argument("unregistered lemma comparison");
    }
}

void ArrayAbstraction::ValidatePrecision(const Precision &p) const {
    for (auto g : p.full)
        if (ArrayGroup(g) != g) throw std::invalid_argument("invalid full array group");
    for (const Pair &q : m_initialPairs)
        if (!p.pairs.count(q)) throw std::invalid_argument("missing original comparison");
    for (const auto &q : p.pairs)
        if (!m_initialPairs.count(q)) ValidateAuxiliaryPair(q);
    std::map<std::pair<Id, Address>, std::set<unsigned>> sequences;
    for (const auto &t : p.targets) {
        ValidateAddress(t.group, t.address, p);
        auto &delays = sequences[{t.group, t.address}];
        const auto width = IndexWidth(t.group);
        if (AtCapacity(delays.size(), width)) throw std::invalid_argument("overfull sequence");
        if (!delays.insert(t.delay).second || (t.address.kind == Address::Kind::Constant && t.delay))
            throw std::invalid_argument("repeated or noncanonical array target");
        if (m_options.coverage == CoverageMode::DC && !p.full.count(t.group) &&
            t.address.kind != Address::Kind::Constant && AtCapacity(delays.size(), width))
            throw std::invalid_argument("saturated DC sequence must be expanded");
    }
    for (const auto &r : p.reads) ValidateSupportRead(r, p);
    ValidateLemmas(p.lemmas, p);
}

std::optional<ArrayAbstraction::Precision>
ArrayAbstraction::ExtendPrecision(const BuildResult &build, const RefinementBatch &batch,
                                  Expansions *expanded) const {
    CheckBuild(build);
    if (expanded) expanded->clear();
    const auto &old = build.Snapshot();
    auto next = old;
    // The current snapshot passed Build's full check. Validate only additions,
    // allowing new premises to depend on symbols in this batch.
    for (const auto &q : batch.pairs)
        if (next.pairs.insert(q).second) ValidateAuxiliaryPair(q);
    for (const auto &r : batch.reads)
        if (next.reads.insert(r).second) ValidateSupportRead(r, next);
    for (const auto &l : batch.lemmas)
        if (!old.pairs.count(l.conclusion) || old.full.count(l.conclusion.group))
            throw std::invalid_argument("lemma must target an active comparison");
    ValidateLemmas(batch.lemmas, next);
    next.lemmas.insert(batch.lemmas.begin(), batch.lemmas.end());

    std::map<std::pair<Id, Address>, std::set<unsigned>> sequences;
    std::map<Id, size_t> totals;
    if (!batch.targets.empty()) {
        for (const auto &t : old.targets) {
            sequences[{t.group, t.address}].insert(t.delay);
            ++totals[t.group];
        }
    }
    // Targets come from observations of the old circuit. In particular a
    // witness introduced by this batch is not yet an eligible slot address.
    for (auto t : batch.targets) {
        if (t.address.kind == Address::Kind::Native) t.address = OriginalAddress(t.address.id);
        if (t.address.kind == Address::Kind::Constant) t.delay = 0;
        ValidateAddress(t.group, t.address, old);
        if (old.full.count(t.group)) continue;
        auto &delays = sequences[{t.group, t.address}];
        const auto width = IndexWidth(t.group);
        if (AtCapacity(delays.size(), width) || !delays.insert(t.delay).second) continue;
        const auto group = t.group;
        const bool dc = m_options.coverage == CoverageMode::DC &&
                        t.address.kind != Address::Kind::Constant && AtCapacity(delays.size(), width);
        next.targets.push_back(std::move(t));
        const auto count = ++totals[group];
        if (dc || (m_options.earlyExpand && EarlyExpand(count, width))) {
            const bool first = next.full.insert(group).second;
            if (expanded && (first || dc))
                (*expanded)[group] = dc ? ExpansionReason::DCCapacity : ExpansionReason::Early;
        }
    }
    if (next.targets.size() == old.targets.size() && next.lemmas.size() == old.lemmas.size() &&
        next.full.size() == old.full.size())
        return std::nullopt;
    return next;
}

} // namespace car
