#include "Equality.h"
#include "Formula.h"
#include "FormulaEvaluation.h"
#include "Replay.h"
#include "Rewrite.h"
#include "WLSimulator.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace car::arrays {

namespace {

bool InitialOnly(const ArrayAbstraction &a, Expr e) {
    const auto &f = a.Expression(e);
    if (f.op == Op::First) return true;
    if (f.op != Op::And) return false;
    return std::any_of(f.args.begin(), f.args.end(), [&](Expr x) { return a.Expression(x).op == Op::First; });
}

// Order the joint source DAG and active same-frame premises. Multiple
// occurrences of a relation, including reversed neq, share a vertex. Auxiliary
// comparisons are numbered after the source nodes in canonical pair order.
std::vector<Pair> DependencyOrder(const Replay &r, bool initial) {
    const auto &a = r.abstraction;
    const auto &pairs = r.build.Snapshot().pairs;
    using Vertex = uint64_t;
    std::map<Pair, Vertex> number;
    std::map<Vertex, Pair> relation;
    for (const auto &[id, q] : a.Comparisons())
        if (pairs.count(q)) number.emplace(q, id);
    Vertex next = uint64_t{1} << 63;
    for (const auto &q : pairs) {
        if (!number.count(q)) number.emplace(q, next++);
        relation.emplace(number.at(q), q);
    }
    auto source = [&](Id ref) -> Vertex {
        Id id = std::abs(ref);
        auto it = a.Comparisons().find(id);
        if (it != a.Comparisons().end() && pairs.count(it->second)) return number.at(it->second);
        return id;
    };
    struct Node {
        size_t incoming{0};
        std::vector<Vertex> consumers;
    };
    std::map<Vertex, Node> graph;
    auto edge = [&](Vertex from, Vertex to) {
        graph[from].consumers.push_back(to);
        ++graph[to].incoming;
    };
    for (const auto &n : a.IR().Nodes()) {
        if (!n.sortId || n.tag == BTOR2_TAG_init || n.tag == BTOR2_TAG_next) continue;
        const Vertex v = source(n.id);
        if (relation.count(v)) continue; // operands wired below
        graph.try_emplace(v);
        for (unsigned i = 0; i < n.OperandCount(); ++i) edge(source(n.args.at(i)), v);
        if (initial && a.Inits().count(n.id)) edge(source(a.Inits().at(n.id)), v);
    }
    for (const auto &[id, q] : relation) {
        edge(source(q.lhs.id), id);
        edge(source(q.rhs.id), id);
        std::vector<Expr> work;
        for (const auto &m : r.build.Ports().monitor.at(q)) {
            if (m.lemma.step || (!initial && InitialOnly(a, m.lemma.premise))) continue;
            work.push_back(m.lemma.premise);
        }
        for (Expr e : FormulaNodes(a, std::move(work))) {
            const auto &f = a.Expression(e);
            if (f.op == Op::Pair) edge(number.at(f.pair), id);
            if (f.op == Op::Scalar) edge(source(f.scalar), id);
            if (f.op == Op::Read) {
                edge(source(f.read.array), id);
                if (f.read.address.kind == Address::Kind::Native) edge(source(f.read.address.id), id);
            }
        }
    }
    std::set<Vertex> ready;
    for (const auto &[id, node] : graph)
        if (!node.incoming) ready.insert(id);
    std::vector<Pair> order;
    while (!ready.empty()) {
        auto id = *ready.begin();
        ready.erase(ready.begin());
        if (relation.count(id)) order.push_back(relation.at(id));
        for (auto to : graph.at(id).consumers)
            if (!--graph.at(to).incoming) ready.insert(to);
    }
    for (const auto &[id, q] : relation) {
        if (!graph.at(id).incoming) continue;
        std::string reason = "cyclic comparison dependencies at pair " + PairName(q);
        for (const auto &m : r.build.Ports().monitor.at(q))
            if (!m.lemma.step) reason += "  " + DescribeLemma(a, m.lemma);
        throw std::logic_error(reason);
    }
    return order;
}

// Each deletion trial starts with the same concrete choices. Its only
// departures from source semantics are retained old values in E minus J.
// No premise is evaluated against a recorded value of a changed upstream node.
class EqualityTrial {
    using Frame = WLSimulator::Frame;
    struct Trigger {
        bool premise{false};
        bool witnessValid{true};
    };

  public:
    EqualityTrial(const Replay &r, const std::set<Conflict> &conflicts, const std::set<Conflict> &corrected)
        : replay(r), all(conflicts), active(corrected) {}

    bool Run(WLSimulator &sim, const std::vector<Pair> &initial, const std::vector<Pair> &normal) {
        WLSimulator::SimulationOptions options;
        options.onArrayOp = [&](size_t t, const Btor2IRNode &node, const BitVector &exact,
                                const Frame &frame) {
            if (node.tag == BTOR2_TAG_read) return exact;
            const auto &q = replay.abstraction.Comparisons().at(node.id);
            if (!replay.build.Snapshot().pairs.count(q)) return exact;
            Begin(t);
            const bool negated = node.tag == BTOR2_TAG_neq;
            return BitVector::FromUInt64(1, Resolve(q, frame, exact.IsOne() != negated) != negated);
        };
        options.onFrame = [&](size_t t, const Frame &frame) {
            Begin(t);
            // Some auxiliary pairs have no occurrence in the source IR.
            for (const Pair &q : t ? normal : initial) Resolve(q, frame);
            if (t + 1 == replay.v.size()) return;
            std::map<Expr, Trigger> next;
            for (const auto &[q, monitors] : replay.build.Ports().monitor)
                for (const auto &m : monitors)
                    if (m.lemma.step && !next.count(m.lemma.premise))
                        next.emplace(m.lemma.premise, TriggerAt(m.lemma, frame));
            previous.swap(next);
        };
        auto run = sim.Simulate(replay.concrete, {}, WLSimulator::MissingChoices::Reject, options);
        return run.bad.back() && std::all_of(run.constraintsHold.begin(), run.constraintsHold.end(),
                                             [](bool valid) { return valid; });
    }

  private:
    void Begin(size_t t) {
        if (time == t) return;
        time = t;
        values.clear();
        resolved.clear();
        resolving.clear();
    }

    bool Truth(const Pair &q, const Frame &frame) const {
        if (!q.lhs.uniform && !q.rhs.uniform) return !frame.FindArrayDifference(q.lhs.id, q.rhs.id);
        auto array = [&](Term term) {
            return term.uniform ? ArrayValue{frame.Scalar(term.id), {}} : frame.Array(term.id);
        };
        return SameValues(array(q.lhs), array(q.rhs), replay.abstraction.IndexWidth(q.group), nullptr);
    }

    Trigger TriggerAt(const Lemma &l, const Frame &frame) {
        if (time && InitialOnly(replay.abstraction, l.premise)) return {};
        const bool premise = EvaluatePremise(replay, time, l.premise, values, frame,
                                             [&](const Pair &q) { return Resolve(q, frame); });
        if (!premise || !l.witness) return {premise, true};
        const auto &q = *l.witness;
        const auto &w = replay.v[time].omega.at(q);
        auto point = [&](Term term) {
            return term.uniform ? frame.Scalar(term.id) : frame.ReadArray(term.id, w);
        };
        return {true, point(q.lhs) != point(q.rhs)};
    }

    bool Resolve(const Pair &q, const Frame &frame, std::optional<bool> exact = {}) {
        if (auto it = resolved.find(q); it != resolved.end()) return it->second;
        if (!resolving.insert(q).second)
            throw std::logic_error("reentrant comparison " + std::to_string(q.lhs.id) + "," +
                                   std::to_string(q.rhs.id) + " at frame " + std::to_string(time));
        const bool truth = exact ? *exact : Truth(q, frame);
        bool value = truth;
        const Conflict event{time, q};
        if (all.count(event) && !active.count(event)) {
            const bool old = replay.v.at(time).equal.at(q);
            value = old;
            if (old != truth) {
                for (const auto &m : replay.build.Ports().monitor.at(q)) {
                    const Lemma &l = m.lemma;
                    // The implication is true for this tentative conclusion,
                    // or its step premise has not been sampled yet.
                    if (old == l.positive || (l.step && !time)) continue;
                    Trigger trigger = l.step ? previous.at(l.premise) : TriggerAt(l, frame);
                    if (trigger.premise && trigger.witnessValid) {
                        value = truth;
                        break;
                    }
                }
            }
        }
        resolving.erase(q);
        resolved.emplace(q, value);
        return value;
    }

    const Replay &replay;
    const std::set<Conflict> &all, &active;
    size_t time{std::numeric_limits<size_t>::max()};
    std::map<Pair, bool> resolved;
    std::set<Pair> resolving;
    FormulaValues values;
    std::map<Expr, Trigger> previous;
};
} // namespace

std::vector<Conflict> SelectEqualityConflicts(const Replay &r, AnalysisResult &result) {
    const auto initial = DependencyOrder(r, true);
    // The initial graph already includes all normal edges. Single-frame
    // counterexamples need no second ordering.
    const auto normal = r.v.size() > 1 ? DependencyOrder(r, false) : std::vector<Pair>{};
    std::vector<Conflict> events;
    for (size_t t = 0; t < r.v.size(); ++t) {
        for (const auto &q : t ? normal : initial) {
            if (r.v[t].equal.at(q) == EqualAt(r, q, t)) continue;
            if (r.build.Snapshot().full.count(q.group))
                throw std::logic_error("conflict in a fully expanded array group");
            events.emplace_back(t, q);
        }
    }
    if (events.empty()) throw std::logic_error("no comparison conflict in repaired endpoint");
    result.comparisonCorrections = events.size();
    if (r.abstraction.Options().selection == EqualitySelection::Earliest) return {events.front()};

    const std::set<Conflict> conflicts(events.begin(), events.end());
    auto corrected = conflicts;
    WLSimulator sim(r.abstraction.IR());
    auto endpoint = [&](const std::set<Conflict> &chosen) {
        ++result.simulations;
        return EqualityTrial(r, conflicts, chosen).Run(sim, initial, normal);
    };
#ifndef NDEBUG
    if (!endpoint({}) || endpoint(conflicts))
        throw std::logic_error("equality replay does not reproduce its two reference endpoints");
#endif
    bool changed;
    do {
        changed = false;
        for (auto it = events.rbegin(); it != events.rend(); ++it) {
            auto event = corrected.extract(*it);
            if (event.empty()) continue;
            ++result.trials;
            if (endpoint(corrected))
                corrected.insert(std::move(event));
            else
                changed = true;
        }
    } while (changed);
    if (corrected.empty()) throw std::logic_error("empty greedy comparison refinement");
    events.erase(
        std::remove_if(events.begin(), events.end(), [&](const Conflict &e) { return !corrected.count(e); }),
        events.end());
    return events;
}

void RefineEquality(const Replay &r, AnalysisResult &result) {
    const auto selected = SelectEqualityConflicts(r, result);
    result.retained = selected.size();
    for (const auto &event : selected) RefineEqualityConflict(r, event, result);
}

} // namespace car::arrays
