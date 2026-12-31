#include "example.h"
#include "array_cegar/Formula.h"
#include "array_cegar/FormulaEvaluation.h"
#include "array_cegar/Rewrite.h"

#include <algorithm>
#include <cstddef>
#include <exception>
#include <iostream>
#include <optional>
#include <set>
#include <utility>
#include <vector>

namespace {

AnalysisResult Refine(const Replay &replay, size_t t, const Pair &q) {
    AnalysisResult result;
    RefineEqualityConflict(replay, {t, q}, result);
    return result;
}

const Lemma &OnlyLemma(const AnalysisResult &result, bool step, bool positive) {
    Check(result.batch.lemmas.size() == 1, "expected one lemma");
    const auto &l = *result.batch.lemmas.begin();
    Check(l.step == step && l.positive == positive, "wrong lemma kind or polarity");
    return l;
}

// §8.2. A write at t=3 explaining a violation at T=6 needs delay 3.
// Repeated instances must keep both support requests even after deduplication.
void SupportingSlots() {
    Model m(3);
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id i = m.Input(m.index), u = m.Input(m.bit), enable = m.Input(m.bit);
    Id cmp = m.Eq(a, b);
    Id x = m.State(m.bit, m.zero), y = m.State(m.bit, m.zero);
    m.Next(a, m.Write(a, i, u));
    m.Next(b, b);
    m.Next(x, cmp);
    m.Next(y, x);
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {enable, y}));

    ArrayAbstraction model(m.ir);
    const auto q = model.Comparisons().at(cmp);
    auto build = model.Build(model.InitialPrecision());
    auto trace = Choices(build, 7);
    for (size_t t = 0; t <= 6; ++t) {
        SetPair(trace, build.Ports().pairs.at(q), t, t <= 5);
        trace.steps[t].inputValues[i] = BV(3, t == 3 ? 5 : 2);
        trace.steps[t].inputValues[u] = Bit(t >= 3);
    }
    trace.steps[6].inputValues[enable] = Bit(true);
    auto replay = Diagnose(model, build, trace);
    auto result = Refine(replay, 4, q);
    OnlyLemma(result, true, false);
    const Address addr = Address::Native(i);
    Check(result.batch.reads == std::set<Read>{{0, b, addr}}, "expected new B[i]");
    Check(result.batch.targets == std::set<Target>{{q.group, addr, 3}}, "wrong source delay");
    RefineEqualityConflict(replay, {5, q}, result);
    OnlyLemma(result, true, false);
    Check(result.batch.targets == std::set<Target>{{q.group, addr, 3}, {q.group, addr, 2}},
          "same-batch duplicate lost support");
    auto precision = model.ExtendPrecision(build, result.batch).value();
    auto updated = model.Build(precision);
    const auto &monitor = updated.Ports().monitor.at(q).at(0);
    auto choices = Choices(updated, 7);
    for (const auto &[target, p] : updated.Ports().selector)
        choices.steps[0].stateValues[p] = trace.steps.at(6 - target.delay).inputValues.at(i);
    for (size_t t = 0; t <= 6; ++t) {
        SetPair(choices, updated.Ports().pairs.at(q), t, t <= 5);
        for (Id input : {i, u, enable})
            choices.steps[t].inputValues[input] = trace.steps[t].inputValues.at(input);
    }
    auto run = WLSimulator(updated.IR()).Simulate(choices, {monitor.signal, monitor.history});
    Check(run.observations[3].at(monitor.history).IsZero() &&
              run.observations[4].at(monitor.history).IsOne() &&
              run.observations[4].at(monitor.signal).IsZero(),
          "wrong step monitor timing");
}

// §8.4. Clearing the previous witness may repair the last difference,
// or expose a surviving difference written one cycle earlier.
void WitnessRepair(bool extra) {
    Model m(3);
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id p = m.Add(BTOR2_TAG_zero, m.index);
    Id h = m.Input(m.index), start = m.Input(m.bit), second = m.Input(m.bit);
    Id clear = m.Input(m.bit), enable = m.Input(m.bit);
    Id hold = m.Add(BTOR2_TAG_ite, m.array, {start, m.Write(a, p, m.one), a});
    Id write = m.Add(BTOR2_TAG_ite, m.array, {second, m.Write(a, h, m.one), hold});
    m.Next(a, m.Add(BTOR2_TAG_ite, m.array, {clear, m.Write(a, p, m.zero), write}));
    m.Next(b, b);
    Id cmp = m.Eq(a, b);
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {enable, extra ? cmp : -cmp}));

    ArrayAbstraction model(m.ir);
    auto initial = model.InitialPrecision();
    initial.targets.clear(); // The false witness at p must still be possible.
    auto build = model.Build(initial);
    const auto q = model.Comparisons().at(cmp);
    auto trace = Choices(build, 4);
    trace.steps[0].inputValues[start] = Bit(true);
    trace.steps[1].inputValues[second] = Bit(extra);
    trace.steps[1].inputValues[h] = BV(3, 5);
    trace.steps[2].inputValues[clear] = Bit(true);
    trace.steps[3].inputValues[enable] = Bit(true);
    for (size_t t = 0; t <= 3; ++t) SetPair(trace, build.Ports().pairs.at(q), t, t == 0 || (extra && t == 3));
    auto replay = Diagnose(model, build, trace);
    auto result = Refine(replay, 3, q);
    Target expected{q.group, extra ? Address::Native(h) : Address::Witness(q), extra ? 2u : 0u};
    Check(result.batch.lemmas.empty() && result.batch.targets == std::set<Target>{expected},
          "wrong slot after witness repair");
}

// §8.6. The same symbolic scalar premise can hold after the init relation
// no longer holds. The circuit must permit A=B at t=1.
void InitialWrite() {
    Model m(2);
    Id r = m.State(m.array), s = m.State(m.array);
    Id i = m.State(m.index), u = m.State(m.bit);
    Id a = m.State(m.array, m.Write(r, i, u)), b = m.State(m.array, s);
    for (Id id : {r, s, i, u, b}) m.Next(id, id);
    m.Next(a, b);
    Id cmp = m.Eq(a, b);
    m.Bad(cmp);

    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(cmp);
    auto trace = Choices(build, 1);
    trace.steps[0].stateValues[u] = Bit(true);
    SetPair(trace, build.Ports().pairs.at(q), 0, true);
    auto replay = Diagnose(model, build, trace);
    auto result = Refine(replay, 0, q);
    OnlyLemma(result, false, false);
    Check(result.batch.reads == std::set<Read>{{0, s, Address::Native(i)}}, "wrong init support");
    Check(result.batch.targets == std::set<Target>{{q.group, Address::Native(i), 0}}, "wrong init slot");
    auto refined = model.Build(model.ExtendPrecision(build, result.batch).value());
    auto choices = Choices(refined, 2);
    choices.steps[0].stateValues[u] = Bit(true);
    const auto &ports = refined.Ports();
    const auto &binding = ports.pairs.at(q);
    SetPair(choices, binding, 0, false);
    SetPair(choices, binding, 1, true);
    const auto signal = ports.monitor.at(q).at(0).signal;
    auto run = WLSimulator(refined.IR()).Simulate(choices, {signal, ports.first});
    Check(run.observations[0].at(ports.first).IsOne() && run.observations[1].at(ports.first).IsZero(),
          "first is not confined to t=0");
    Check(run.constraintsHold[0] && run.constraintsHold[1] && run.bad[1], "valid successor excluded");
    const auto candidate = model.AnalyzeCounterexample(refined, choices);
    Check(candidate.kind == AnalysisResult::Kind::ConcreteCandidate &&
              WLSimulator(m.ir).Verify(candidate.trace).kind == WLSimulator::VerificationKind::Confirmed,
          "failed to recover concrete init successor");
    SetPair(choices, binding, 0, true);
    run = WLSimulator(refined.IR()).Simulate(choices, {signal});
    Check(run.observations[0].at(signal).IsZero() && run.observations[1].at(signal).IsOne(),
          "first missing from init lemma");
}

// §8.7. Coincidence in a replay must not reduce the static bound on |K|.
void UniformArrays(unsigned width, bool distinct) {
    Model m(width);
    Id zero = m.Add(BTOR2_TAG_const, m.array, {m.zero});
    Id one = m.Add(BTOR2_TAG_const, m.array, {m.one});
    Id i = m.Input(m.index), j = m.Input(m.index);
    Id a = m.Write(zero, i, m.one);
    if (distinct) a = m.Write(a, j, m.one);
    Id cmp = m.Eq(a, one);
    m.Bad(cmp);

    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(cmp);
    auto trace = Choices(build, 2);
    trace.steps[0].inputValues[i] = trace.steps[0].inputValues[j] = BitVector::One(width);
    SetPair(trace, build.Ports().pairs.at(q), 0, false);
    SetPair(trace, build.Ports().pairs.at(q), 1, true);
    auto replay = Diagnose(model, build, trace);
    auto result = Refine(replay, 1, q);
    if (width == 1 && distinct) {
        Check(result.batch.lemmas.empty() &&
                  result.batch.targets == std::set<Target>{{q.group, Address::Native(i), 1}},
              "written domain requires previous-frame symbolic address");
        return;
    }
    const auto &l = OnlyLemma(result, false, false);
    Check(!l.witness && model.Expression(l.premise).op == Op::Constant &&
              model.Expression(l.premise).bits == "1" && result.batch.targets.empty(),
          "uniform inequality should be unconditional");
}

ArrayValue TwoCells(unsigned mask) {
    return {Bit(false), {{Bit(false), Bit(mask & 1)}, {Bit(true), Bit(mask & 2)}}};
}

// Generate real production formulas for the five rows, then vary every
// address and datum independently. The oracle works directly on two cells.
void CheckTable() {
    Model m(1);
    Id r = m.Input(m.array), s = m.Input(m.array), g = m.Input(m.bit);
    Id i = m.Input(m.bit), j = m.Input(m.bit), k = m.Input(m.bit);
    Id u = m.Input(m.bit), v = m.Input(m.bit), w = m.Input(m.bit);
    Id x = m.Add(BTOR2_TAG_ite, m.array, {g, m.Write(m.Write(r, i, u), j, v), r});
    Id y = m.Write(s, k, w);
    Id cmp = m.Eq(x, y);
    m.Bad(cmp);

    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(cmp);
    const auto roots = Pair::Make(q.group, {r}, {s});
    auto snapshot = [&](const Build &round, unsigned right, bool mismatch, bool old) {
        Replay replay{model, round, {}, {}, {}};
        replay.concrete.steps.resize(1);
        replay.frozen[q.group] = {};
        auto &frame = replay.v.emplace_back();
        frame.roots[r] = TwoCells(0);
        frame.roots[s] = TwoCells(right);
        for (Id id : {i, j, k, u, w}) frame.scalar[id] = Bit(false);
        frame.scalar[g] = Bit(true);
        frame.scalar[v] = Bit(mismatch);
        frame.equal[q] = old;
        frame.omega[q] = Bit(true);
        return replay;
    };
    auto row1 = Refine(snapshot(build, 0, false, false), 0, q);
    auto row2 = Refine(snapshot(build, 0, true, true), 0, q);
    auto row3 = Refine(snapshot(build, 1, false, false), 0, q);
    auto row4 = Refine(snapshot(build, 2, true, true), 0, q);
    auto row5 = Refine(snapshot(build, 2, false, true), 0, q);
    auto positive = OnlyLemma(row1, false, true);
    auto mismatch = OnlyLemma(row2, false, false);
    Check(row3.batch.lemmas.empty() &&
              row3.batch.targets == std::set<Target>{{q.group, Address::Witness(q), 0}},
          "lost repaired-difference fallback");
    Check(mismatch == OnlyLemma(row4, false, false), "write mismatch should not depend on roots");
    auto survives = OnlyLemma(row5, false, false);
    Check(row1.batch.pairs == std::set<Pair>{roots} && row5.batch.pairs == std::set<Pair>{roots} &&
              survives.witness == roots && row2.batch.pairs.empty(),
          "unexpected root registration");
    for (auto *row : {&row1, &row2, &row3, &row4, &row5})
        model.Build(model.ExtendPrecision(build, row->batch).value());

    // The same relation with an existing root must use an actual, surviving
    // source witness. Test stale, masked, and genuine witnesses separately.
    auto p = model.InitialPrecision();
    p.pairs.insert(roots);
    auto withRoot = model.Build(p);
    for (unsigned which = 0; which < 4; ++which) {
        auto replay = snapshot(withRoot, which == 2 ? 3 : 2, false, true);
        replay.v.front().equal[roots] = which == 0;
        replay.v.front().omega[roots] = Bit(which == 3);
        auto result = Refine(replay, 0, q);
        if (which == 3)
            Check(OnlyLemma(result, false, false) == survives, "valid witness rejected");
        else
            Check(result.batch.lemmas.empty() && result.batch.targets.size() == 1,
                  "invalid prior witness used");
    }

    // Registering the same formula in an earlier precision is distinct
    // from merging simultaneous requests for it.
    auto previous = model.Build(model.ExtendPrecision(build, row1.batch).value());
    auto repeated = snapshot(previous, 0, false, false);
    repeated.v[0].equal[roots] = false;
    auto fallback = Refine(repeated, 0, q);
    Check(fallback.batch.lemmas.empty() && fallback.batch.targets.size() == 1,
          "previously active lemma was relearned");

    auto eval = snapshot(withRoot, 0, false, false);
    auto &frame = eval.v.front();
    unsigned checked = 0;
    for (unsigned left = 0; left < 4; ++left)
        for (unsigned right = 0; right < 4; ++right)
            for (unsigned bits = 0; bits < 128; ++bits) {
                auto bit = [&](unsigned n) { return (bits >> n) & 1; };
                unsigned n = 0;
                for (Id id : {g, i, j, k, u, v, w}) frame.scalar[id] = Bit(bit(n++));
                frame.roots[r] = TwoCells(left);
                frame.roots[s] = TwoCells(right);
                frame.equal[roots] = left == right;
                unsigned a[] = {left & 1, left >> 1};
                unsigned b[] = {right & 1, right >> 1};
                a[bit(1)] = bit(4);
                a[bit(2)] = bit(5);
                b[bit(3)] = bit(6);
                const bool same = a[0] == b[0] && a[1] == b[1];
                const bool chi = a[bit(1)] == b[bit(1)] && a[bit(2)] == b[bit(2)] && a[bit(3)] == b[bit(3)];
                for (unsigned z = 0; z < 2; ++z) {
                    if (left != right && !(((left ^ right) >> z) & 1)) continue;
                    frame.omega[roots] = Bit(z);
                    auto premise = [&](const Lemma &l) { return Evaluate(eval, 0, l.premise).IsOne(); };
                    const bool pos = premise(positive), neg = premise(mismatch), old = premise(survives);
                    Check(pos == (bit(0) && chi && left == right), "bad equality antecedent");
                    Check(neg == (bit(0) && !chi), "bad mismatch antecedent");
                    Check(old == (bit(0) && left != right && z != bit(1) && z != bit(2) && z != bit(3)),
                          "bad witness antecedent");
                    Check((!pos || same) && (!(neg || old) || !same), "unsound learned lemma");
                    ++checked;
                }
            }
    Check(checked == 3072, "incomplete symbolic alias enumeration");
}

// Only active branches of the individual premises contribute targets.
// Inactive branches must still receive ports. Here i itself is a read.
void SupportDependencies() {
    Model m(1);
    Id r = m.Input(m.array), s = m.Input(m.array), indexes = m.Input(m.array);
    Id gate = m.Input(m.array), data = m.State(m.array, m.one), ignored = m.Input(m.array);
    Id k = m.Input(m.index), j = m.Input(m.index);
    Id i = m.ReadBit(indexes, k);
    Id skip = m.ReadBit(ignored, j);
    Id branch = m.Add(BTOR2_TAG_and, m.bit, {m.ReadBit(gate, k), skip});
    Id datum = m.Add(BTOR2_TAG_or, m.bit, {m.ReadBit(data, k), skip});
    Id chosen = m.Add(BTOR2_TAG_ite, m.bit, {branch, skip, datum});
    Id x = m.Add(BTOR2_TAG_ite, m.array, {branch, r, m.Write(r, i, chosen)});
    Id y = m.Write(s, j, m.zero);
    Id cmp = m.Eq(x, y);
    m.Bad(cmp);

    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(cmp);
    auto trace = Choices(build, 1);
    SetPair(trace, build.Ports().pairs.at(q), 0, true);
    auto replay = Diagnose(model, build, trace);
    auto result = Refine(replay, 0, q);
    OnlyLemma(result, false, false);
    auto addr = Address::Native(k);
    Check(result.batch.targets == std::set<Target>{{indexes, addr, 0}, {gate, addr, 0}, {data, addr, 0}},
          "wrong supporting reads through nested address, ite, and/or");
    Check(result.batch.reads == std::set<Read>{{0, r, Address::Native(j)}, {0, s, Address::Native(i)}},
          "dead branch elided from the port set");
    auto next = model.Build(model.ExtendPrecision(build, result.batch).value());
    for (auto &read : result.batch.reads)
        Check(next.Ports().reads.at(read).miss != 0, "missing auxiliary read port");
}

// A reversed neq on the transition guard yields !e_q. A positive root
// propagation rule would then require both !e_q and e_q at the source.
void ContradictoryGuard() {
    Model m(1);
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id cmp = m.Eq(a, b);
    Id neq = m.Add(BTOR2_TAG_neq, m.bit, {b, a});
    m.Next(a, m.Add(BTOR2_TAG_ite, m.array, {neq, a, b}));
    m.Next(b, b);
    m.Bad(-cmp);

    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(cmp);
    auto trace = Choices(build, 3);
    for (unsigned t = 0; t < 3; ++t) SetPair(trace, build.Ports().pairs.at(q), t, t == 0);
    auto replay = Diagnose(model, build, trace);
    const auto result = Refine(replay, 2, q);
    Check(result.batch.lemmas.empty() &&
              result.batch.targets == std::set<Target>{{q.group, Address::Witness(q), 0}},
          "contradictory path learned as a lemma");
}

void MixedRoot() {
    Model m(2);
    Id r = m.Input(m.array), g = m.Input(m.bit), d = m.Input(m.bit);
    Id constant = m.Add(BTOR2_TAG_const, m.array, {-d});
    Id x = m.Add(BTOR2_TAG_ite, m.array, {g, constant, r});
    Id cmp = m.Eq(x, r);
    m.Bad(-cmp);

    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(cmp);
    auto trace = Choices(build, 1);
    trace.steps[0].inputValues[g] = trace.steps[0].inputValues[d] = Bit(true);
    SetPair(trace, build.Ports().pairs.at(q), 0, false);
    auto replay = Diagnose(model, build, trace);
    const auto result = Refine(replay, 0, q);
    OnlyLemma(result, false, true);
    auto roots = Pair::Make(q.group, {r}, {-d, true});
    Check(result.batch.pairs == std::set<Pair>{roots}, "wrong mixed root pair");
    auto next = model.Build(model.ExtendPrecision(build, result.batch).value());
    auto choices = Choices(next, 1);
    choices.steps[0].inputValues[g] = choices.steps[0].inputValues[d] = Bit(true);
    SetPair(choices, next.Ports().pairs.at(q), 0, false);
    SetPair(choices, next.Ports().pairs.at(roots), 0, true);
    const auto signal = next.Ports().monitor.at(q).at(0).signal;
    auto run = WLSimulator(next.IR()).Simulate(choices, {signal});
    Check(run.observations[0].at(signal).IsZero(), "mixed pair not propagated");
    choices.steps[0].inputValues[g] = Bit(false);
    run = WLSimulator(next.IR()).Simulate(choices, {signal});
    Check(run.observations[0].at(signal).IsOne(), "mixed pair escaped path guard");
}

// The pi_A address hits the existing selector p=1. The all-read repair
// moves it to zero, where the true arrays differ. Collect support on v.
void MovedSupport(bool existing) {
    Model m(1);
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id indexes = m.State(m.array, m.zero), x = m.Input(m.bit), y = m.Input(m.bit);
    Id i = m.ReadBit(indexes, x);
    m.ReadBit(b, y);
    if (existing) {
        m.ReadBit(b, i);
        m.ReadBit(b, i);
    }
    Id cmp = m.Eq(m.Write(a, i, -i), b), enable = m.Input(m.bit);
    for (auto id : {a, b, indexes}) m.Next(id, id);
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {enable, cmp}));

    ArrayAbstraction model(m.ir);
    const auto q = model.Comparisons().at(cmp);
    auto p = model.InitialPrecision();
    p.targets.push_back({q.group, Address::Native(y), 0});
    auto build = model.Build(p);
    auto trace = Choices(build, 2);
    const auto &ports = build.Ports();
    trace.steps[0].stateValues[ports.selector.at(p.targets.front())] = Bit(true);
    for (unsigned t = 0; t <= 1; ++t) {
        SetPair(trace, ports.pairs.at(q), t, t == 1);
        auto &in = trace.steps[t].inputValues;
        in[ports.reads.at(model.OriginalReads().at(i)).miss] = Bit(true);
        in[y] = Bit(true);
        in[enable] = Bit(t == 1);
    }
    auto replay = Diagnose(model, build, trace);
    Check(replay.v[1].Scalar(i).IsZero(), "address not repaired");
    auto result = Refine(replay, 1, q);
    OnlyLemma(result, false, false);
    const auto &batch = result.batch;
    Check(batch.targets ==
              std::set<Target>{{indexes, Address::Native(x), 0}, {q.group, Address::Native(i), 0}},
          "lost target because pi_A hit a point");
    Check(batch.reads.size() == size_t(!existing), "incorrect port reuse for B[i]");
    auto next = model.ExtendPrecision(build, batch).value();
    Check(next.full.count(q.group) && model.Build(next).Ports().monitor.at(q).empty(),
          "same-batch expansion kept a new lemma active");
}

// Both uniform leaves arise from state initialization. Their symbolic
// defaults must remain in the formula, including a cross-group read.
void SymbolicDefaults() {
    Model m(2);
    Id i = m.State(m.index), j = m.State(m.index), d = m.State(m.bit);
    Id memory = m.State(m.array, m.zero);
    Id a = m.State(m.array, m.ReadBit(memory, j)), b = m.State(m.array, d);
    Id cmp = m.Eq(m.Write(a, i, m.one), b);
    m.Bad(cmp);

    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(cmp);
    auto trace = Choices(build, 1);
    trace.steps[0].stateValues[d] = Bit(true);
    SetPair(trace, build.Ports().pairs.at(q), 0, true);
    auto replay = Diagnose(model, build, trace);
    const auto result = Refine(replay, 0, q);
    const auto &lemma = OnlyLemma(result, false, false);
    Check(result.batch.pairs.empty() && !lemma.witness && result.batch.reads.empty(),
          "unexpected auxiliary root or read for uniform arrays");
    Check(result.batch.targets == std::set<Target>{{memory, Address::Native(j), 0}},
          "lost support for a uniform default read");
    Check(Evaluate(replay, 0, lemma.premise).IsOne(), "missing uniform premise");
    replay.v.front().scalar[d] = Bit(false);
    Check(Evaluate(replay, 0, lemma.premise).IsZero(), "replay value leaked into default comparison");
    auto next = model.Build(model.ExtendPrecision(build, result.batch).value());
    Check(next.Ports().first != 0, "missing initial guard on uniform lemma");
}

void SparseDifferences() {
    // The first default-only gap is 0. Refinement prefers an explicit
    // difference, unlike the simulator's least-address diagnostic.
    ArrayValue a{Bit(false), {{BV(80, 5), Bit(false)}, {BV(80, 3), Bit(false)}}};
    ArrayValue b{Bit(true), {}};
    Check(Difference(a, b, 80) == BV(80, 3) && Difference(b, a, 80) == BV(80, 3),
          "wrong explicit difference priority");
    a.entries = {{BV(80, 0), Bit(true)}};
    b.entries = {{BV(80, 1), Bit(false)}};
    Check(Difference(a, b, 80) == BV(80, 2), "wrong first default gap");

    // Exhaust every sparse representation of a total one-bit array on 4 cells.
    std::vector<ArrayValue> arrays;
    for (unsigned mask = 0; mask < 162; ++mask) {
        ArrayValue value{Bit(mask >= 81), {}};
        unsigned digits = mask % 81;
        for (int i = 3; i >= 0; --i, digits /= 3)
            if (digits % 3) value.entries.push_back({BV(2, i), Bit(digits % 3 == 2)});
        arrays.push_back(std::move(value));
    }
    auto explicitAt = [](const ArrayValue &v, const BitVector &z) {
        return std::any_of(v.entries.begin(), v.entries.end(), [&](const auto &cell) { return cell.index == z; });
    };
    for (const auto &x : arrays) {
        for (const auto &y : arrays) {
            std::optional<BitVector> expected, gap;
            for (unsigned i = 0; i != 4; ++i) {
                auto z = BV(2, i);
                if (ReadAt(x, z) == ReadAt(y, z)) continue;
                if (explicitAt(x, z) || explicitAt(y, z)) {
                    expected = z;
                    break;
                }
                if (!gap) gap = z;
            }
            Check(Difference(x, y, 2) == (expected ? expected : gap), "finite-domain comparison");
        }
    }
}

void SharedFormula() {
    Model m(2);
    Id x = m.Input(m.bit);
    m.Bad(x);
    ArrayAbstraction model(m.ir);
    auto build = model.Build(model.InitialPrecision());
    Replay replay{model, build, {}, History(2), {}};
    replay.v[0].scalar[x] = Bit(true);
    replay.v[1].scalar[x] = Bit(false);
    Formulas f(model);
    const auto input = f.Scalar(x);
    const auto shared = f.Not(input);
    const auto root = f.Ite(input, shared, input);
    const auto *node = &model.Expression(shared);
    auto last = root;
    for (int i = 0; i < 4096; ++i) last = f.Ite(input, last, shared);
    Check(node == &model.Expression(shared) && f.Not(input) == shared, "unstable interned expression");
    auto copy = model;
    Check(&copy.Expression(shared) != node && Formulas(copy).Not(input) == shared, "foreign formula keys");
    const auto *copyNode = &copy.Expression(shared);
    auto moved = std::move(copy);
    Check(&moved.Expression(shared) == copyNode && Formulas(moved).Not(input) == shared, "moved index");
    Check(FormulaNodes(model, {root, shared, root}).size() == 3, "shared formula counted twice");
    FormulaValues values;
    Check(Evaluate(replay, 0, shared, values).IsZero() && values.size() == 2, "wrong shared value");
    Check(FormulaNodes(model, {root}, &values) == std::set<Expr>{root}, "revisited cached nodes");
    Check(Evaluate(replay, 0, last, values).IsZero() && values.size() == 4099, "deep DAG evaluation");
    Check(Evaluate(replay, 1, shared).IsOne(), "value escaped into another frame");
}

} // namespace

int main() {
    try {
        SparseDifferences();
        SharedFormula();
        SupportingSlots();
        WitnessRepair(false);
        WitnessRepair(true);
        InitialWrite();
        UniformArrays(1, false);
        UniformArrays(1, true);
        UniformArrays(80, true);
        SymbolicDefaults();
        MovedSupport(false);
        MovedSupport(true);
        SupportDependencies();
        ContradictoryGuard();
        MixedRoot();
        CheckTable();
        std::cout << "array rewrite checks passed\n";
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
