#include "example.h"
#include "array_cegar/Equality.h"

#include <cstddef>
#include <exception>
#include <iostream>
#include <set>
#include <vector>

namespace {

// Design §8.3. Learn !RS -> !AB' first. In the next round correcting RS
// must propagate to AB without masking an independent CD violation.
void Copy(bool independent, EqualitySelection strategy) {
    Model m(2);
    Id r = m.State(m.array, m.zero), s = m.State(m.array, m.zero);
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id c = m.State(m.array, m.zero), d = m.State(m.array, m.one);
    Id i = m.Input(m.index), u = m.Input(m.bit), enable = m.Input(m.bit);
    m.Next(a, r);
    m.Next(b, s);
    m.Next(r, m.Write(s, i, u));
    m.Next(s, s);
    m.Next(c, c);
    m.Next(d, d);
    m.Add(BTOR2_TAG_constraint, 0, {u});
    Id cd = m.Eq(c, d), ab = m.Eq(a, b);
    Id violation = independent ? m.Add(BTOR2_TAG_or, m.bit, {ab, cd}) : ab;
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {enable, violation}));

    ArrayOptions opts;
    opts.selection = strategy;
    ArrayAbstraction model(m.ir, opts);
    auto q = model.Comparisons().at(ab);
    auto p = model.Comparisons().at(cd);
    auto root = Pair::Make(q.group, {r}, {s});
    auto run = [&](const Build &build, bool second) {
        auto choices = Choices(build, 3);
        for (size_t t = 0; t != 3; ++t) {
            choices.steps[t].inputValues[u] = Bit(true);
            choices.steps[t].inputValues[enable] = Bit(t == 2);
            SetPair(choices, build.Ports().pairs.at(q), t, true);
            SetPair(choices, build.Ports().pairs.at(p), t, second && independent && t == 2);
            if (second) SetPair(choices, build.Ports().pairs.at(root), t, t != 2);
        }
        return Diagnose(model, build, choices);
    };
    auto start = model.Build(model.InitialPrecision());
    auto first = run(start, false);
    AnalysisResult result;
    RefineEquality(first, result);
    Check(result.batch.pairs == std::set<Pair>{root} && result.batch.targets.empty() &&
              result.batch.lemmas.size() == 1,
          "missing auxiliary pair or copy lemma");
    auto next = model.Build(model.ExtendPrecision(start, result.batch).value());
    auto replay = run(next, true);
    result = {};
    auto selected = SelectEqualityConflicts(replay, result);
    std::vector<Conflict> expected{{1, root}};
    if (independent && strategy == EqualitySelection::Greedy) expected.emplace_back(2, p);
    Check(selected == expected && result.comparisonCorrections == (independent ? 3 : 2),
          "wrong propagation or independent conflict lost");
    result = {};
    RefineEquality(replay, result);
    Check(result.batch.targets == std::set<Target>{{q.group, Address::Native(i), 2}},
          "wrong source frame of the root-pair support");
    Check(result.batch.lemmas.size() == expected.size(), "wrong batch size");
    for (const auto &lemma : result.batch.lemmas)
        Check(lemma.step && !lemma.positive && !(lemma.conclusion == q), "relearned successor");
    auto final = model.Build(model.ExtendPrecision(next, result.batch).value());
    Check(final.Ports().monitor.at(root).size() == 1, "missing root monitor");
}

// An unaffected comparison in a full group must follow the changed data,
// even though it was correct in the original diagnostic replay.
void CrossGroup() {
    Model m(1);
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id c = m.State(m.array, m.zero), d = m.State(m.array, m.zero);
    for (Id x : {a, b, c, d}) m.Next(x, x);
    Id ab = m.Eq(a, b), cd = m.Eq(m.Write(c, m.zero, ab), d);
    m.Bad(cd);
    ArrayAbstraction model(m.ir);
    Pair q = model.Comparisons().at(ab), p = model.Comparisons().at(cd);
    auto precision = model.InitialPrecision();
    precision.full.insert(p.group);
    auto build = model.Build(precision);
    auto choices = Choices(build, 2);
    SetPair(choices, build.Ports().pairs.at(q), 0, true);
    SetPair(choices, build.Ports().pairs.at(q), 1, false);
    const auto &e = build.Ports().pairs.at(p);
    choices.steps[0].stateValues[e.equal] = Bit(false);
    choices.steps[0].inputValues[e.nextInput] = Bit(true);
    auto replay = Diagnose(model, build, choices);
    AnalysisResult result;
    auto selected = SelectEqualityConflicts(replay, result);
    Check(selected == std::vector<Conflict>{{1, q}}, "failed cross-group recomputation");
}

void SourceWitness(bool valid) {
    Model m(2);
    Id r = m.State(m.array, m.zero), s = m.State(m.array, m.zero);
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id j = m.Add(BTOR2_TAG_zero, m.index), i = m.Add(BTOR2_TAG_one, m.index);
    Id enable = m.Input(m.bit);
    m.Next(a, m.Write(r, j, m.zero));
    m.Next(b, s);
    m.Next(r, m.Write(s, i, m.one));
    m.Next(s, s);
    Id cmp = m.Eq(a, b);
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {cmp, enable}));
    ArrayAbstraction model(m.ir);
    auto q = model.Comparisons().at(cmp);
    auto roots = Pair::Make(q.group, {r}, {s});
    auto run = [&](const Build &build, bool second) {
        auto trace = Choices(build, 3);
        trace.steps[2].inputValues[enable] = Bit(true);
        for (size_t t = 0; t < 3; ++t) {
            SetPair(trace, build.Ports().pairs.at(q), t, true);
            // Invert validity at t=2 so that using the terminal witness fails.
            if (second) SetPair(trace, build.Ports().pairs.at(roots), t, t != 2, (valid == (t == 1)) ? 1 : 2);
        }
        return Diagnose(model, build, trace);
    };
    auto initial = model.InitialPrecision();
    initial.targets.clear(); // Exact cells at i and j would already refute the fixture.
    auto first = model.Build(initial);
    AnalysisResult result;
    RefineEquality(run(first, false), result);
    Check(result.batch.lemmas.size() == 1 && result.batch.lemmas.begin()->witness == roots,
          "old-difference lemma missing");
    auto second = model.Build(model.ExtendPrecision(first, result.batch).value());
    auto replay = run(second, true);
    result = {};
    auto selected = SelectEqualityConflicts(replay, result);
    Check(selected == std::vector<Conflict>{valid ? Conflict{1, roots} : Conflict{2, q}},
          "propagated through a stale witness or used the wrong frame");
}

// Design §8.1. Both causes are necessary to clear the final alarm.
void Alarm() {
    Model m(2);
    Id a = m.State(m.array), b = m.State(m.array, a), alarm = m.State(m.bit, m.zero);
    Id cmp = m.Eq(a, b);
    m.Next(a, a);
    m.Next(b, b);
    m.Next(alarm, m.Add(BTOR2_TAG_or, m.bit, {alarm, -cmp}));
    m.Bad(alarm);
    ArrayAbstraction model(m.ir);
    auto q = model.Comparisons().at(cmp);
    auto build = model.Build(model.InitialPrecision());
    auto trace = Choices(build, 4);
    for (size_t t = 0; t < 4; ++t) SetPair(trace, build.Ports().pairs.at(q), t, t == 0 || t == 3);
    auto replay = Diagnose(model, build, trace);
    AnalysisResult result;
    Check(SelectEqualityConflicts(replay, result) == std::vector<Conflict>{{1, q}, {2, q}},
          "alarm lost a necessary cause");
    result = model.AnalyzeCounterexample(build, trace);
    Check(result.retained == 2 && result.batch.targets.empty() && result.batch.lemmas.size() == 1 &&
              result.batch.lemmas.begin()->step,
          "failed to merge duplicate hold lemmas");
}

// Synthetic root pairs are allocated after their users in the source IR.
// They must nonetheless precede their dependents in the deletion order.
void SameFrame(bool init) {
    Model m(2);
    Id r = m.State(m.array), s = m.State(m.array), g = m.Input(m.bit);
    Id a = init ? m.State(m.array, r) : m.Add(BTOR2_TAG_ite, m.array, {g, r, s});
    Id b = init ? m.State(m.array, s) : s;
    Id cmp = m.Eq(a, b);
    m.Bad(-cmp);
    ArrayAbstraction model(m.ir);
    auto q = model.Comparisons().at(cmp);
    auto roots = Pair::Make(q.group, {r}, {s});
    auto run = [&](const Build &build, bool second) {
        auto choices = Choices(build, 1);
        choices.steps[0].inputValues[g] = Bit(true);
        SetPair(choices, build.Ports().pairs.at(q), 0, false);
        if (second) SetPair(choices, build.Ports().pairs.at(roots), 0, false);
        return Diagnose(model, build, choices);
    };
    auto first = model.Build(model.InitialPrecision());
    AnalysisResult result;
    RefineEquality(run(first, false), result);
    Check(result.batch.lemmas.size() == 1 && !result.batch.lemmas.begin()->step &&
              result.batch.pairs.count(roots),
          "missing same-frame root pair");
    auto second = model.Build(model.ExtendPrecision(first, result.batch).value());
    auto replay = run(second, true);
    result = {};
    Check(SelectEqualityConflicts(replay, result) == std::vector<Conflict>{{0, roots}} &&
              result.comparisonCorrections == 2,
          "same-frame propagation out of order");
}
} // namespace

int main() {
    try {
        for (bool variant : {false, true}) {
            Copy(variant, EqualitySelection::Greedy);
            Copy(variant, EqualitySelection::Earliest);
            SourceWitness(variant);
            SameFrame(variant);
        }
        CrossGroup();
        Alarm();
        std::cout << "Equality selection and propagation passed\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
