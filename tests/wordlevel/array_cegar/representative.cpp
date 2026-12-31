#include "example.h"

#include <algorithm>
#include <cstddef>
#include <exception>
#include <iostream>
#include <map>
#include <set>

namespace {

size_t legal = 0, inconsistent = 0, changed = 0, derived = 0;

// Independently scan from slot zero for each cell. Compare the unmodified
// circuit execution with an empty repair, which never patches a miss input.
WLSimulator::Execution CheckNormalization(ArrayAbstraction &model, const Build &build, const WLTrace &raw) {
    const auto &ports = build.Ports();
    std::set<Id> observe{ports.bad, ports.guardedBad};
    std::map<Id, Id> copy;
    const auto &initial = raw.steps.front();
    for (const auto &[group, points] : ports.points) {
        for (const auto &point : points) {
            const auto *first = &point;
            if (!build.Snapshot().full.count(group)) {
                for (const auto &candidate : points)
                    if (candidate.Index(initial) == point.Index(initial)) {
                        first = &candidate;
                        break;
                    }
            }
            for (const auto &[root, cell] : point.cells)
                if (first != &point) copy.emplace(cell, first->cells.at(root));
        }
    }
    for (const auto &n : build.IR().Nodes()) {
        if (n.tag == BTOR2_TAG_state || n.tag == BTOR2_TAG_input) observe.insert(n.id);
        if (n.tag == BTOR2_TAG_constraint) observe.insert(n.args[0]);
    }
    for (const auto &[id, expr] : ports.scalar) observe.insert(expr);
    for (const auto &[read, port] : ports.reads) observe.insert(port.value);
    for (const auto &[q, pair] : ports.pairs)
        if (pair.omega) observe.insert({pair.left.value, pair.right.value});
    for (const auto &[q, monitors] : ports.monitor)
        for (const auto &m : monitors) observe.insert({m.signal, m.premise});

    auto before = WLSimulator(build.IR()).Simulate(raw, {observe.begin(), observe.end()});
    Check(std::all_of(before.constraintsHold.begin(), before.constraintsHold.end(), [](bool b) { return b; }),
          "expected a legal execution without consistency");
    ++legal;
    const std::set<ReadEvent> empty;
    bool different = false;
    auto normalized = raw;
    for (int pass = 0; pass < 2; ++pass) {
        Replay replay{model, build, {}, {}, {}};
        ReadReplay reads(replay, pass ? normalized : raw);
        Check(reads.SimulateAbstract() == before.bad.back(), "abstract endpoint changed");
        size_t frames = 0;
        bool endpoint = reads.Repair(&empty, [&](size_t t, const WLSimulator::Frame &frame) {
            Check(t == frames++, "skipped normalized frame");
            const auto &expected = before.observations.at(t);
            for (Id id : observe) {
                const Id source = copy.count(id) ? copy.at(id) : id;
                const auto value = frame.Scalar(id);
                Check(value == expected.at(source), "changed observable or wrong representative");
                if (id == source) continue;
                Check(value == frame.Scalar(source), "inconsistent normalized cells");
                if (pass || value == expected.at(id)) continue;
                different = true;
                auto &step = normalized.steps[t];
                if (step.inputValues.count(id)) step.inputValues.at(id) = value;
                else if (step.stateValues.count(id)) step.stateValues.at(id) = value;
                else ++derived;
                ++changed;
            }
        });
        Check(frames == raw.steps.size() && endpoint == before.bad.back(), "empty repair changed endpoint");
    }
    if (different) ++inconsistent;
    return before;
}

// Exhaust all four cell bits, both comparison polarities, and a hit or miss
// at the witness. At a hit the two first cells determine the witness reads.
void Compare(CoverageMode mode) {
    Model m(2);
    Id a = m.Input(m.array), b = m.Input(m.array);
    Id x = m.Input(m.index), y = m.Input(m.index), flag = m.Input(m.bit);
    Id read = m.ReadBit(a, y), cmp = m.Eq(a, b);
    m.ReadBit(b, x);
    m.Add(BTOR2_TAG_constraint, 0, {m.Eq(flag, read)});
    m.Bad(m.Add(BTOR2_TAG_or, m.bit, {read, -cmp}));

    ArrayAbstraction model(m.ir, {mode});
    auto p = model.InitialPrecision();
    p.targets = {{a, Address::Native(y), 0}, {a, Address::Native(x), 0}};
    const auto aux = model.RootRead(a, Address::Native(x));
    p.reads.insert(aux);
    auto build = model.Build(p);
    const auto &ports = build.Ports();
    const auto &points = ports.points.at(a);
    const auto &pair = ports.pairs.at(model.Comparisons().at(cmp));
    Check(!aux.original && points.size() == 2, "comparison fixture lost a port");
    size_t accepted = 0, refined = 0;
    for (unsigned mask = 0; mask < 64; ++mask) {
        auto bit = [mask](unsigned k) { return (mask >> k) & 1u; };
        auto choices = Choices(build, 1);
        auto &inputs = choices.steps[0].inputValues;
        for (size_t i = 0; i < points.size(); ++i) {
            inputs.at(points[i].cells.at(a)) = Bit(bit(2 * i));
            inputs.at(points[i].cells.at(b)) = Bit(bit(2 * i + 1));
        }
        inputs.at(flag) = Bit(bit(0));
        for (const auto &[r, port] : ports.reads) inputs.at(port.miss) = Bit(!bit(0));
        const bool equal = bit(4), hit = !bit(5);
        SetPair(choices, pair, 0, equal, hit ? 0 : 1);
        const bool same = bit(0) == bit(1);
        const bool allowed = (!equal || (same && bit(2) == bit(3))) && (!hit || equal == same);
        if (!allowed) {
            Check(!WLSimulator(build.IR()).Simulate(choices, {}).constraintsHold.front(),
                  "comparison or witness constraint was removed");
            continue;
        }
        auto run = CheckNormalization(model, build, choices);
        ++accepted;
        const auto &obs = run.observations[0];
        Check(obs.at(ports.scalar.at(read)) == Bit(bit(0)) && obs.at(ports.reads.at(aux).value) == Bit(bit(0)),
              "ordinary or auxiliary read ignored first hit");
        Check(obs.at(pair.left.value) == Bit(hit ? bit(0) : !equal) &&
                  obs.at(pair.right.value) == Bit(hit ? bit(1) : false),
              "witness bypassed the first hit");
        Check(run.bad[0] == (bit(0) || !equal), "coverage or bad changed");
        if (!run.bad[0]) continue;
        auto result = model.AnalyzeCounterexample(build, choices);
        if (!bit(0) && same) {
            Check(result.kind == AnalysisResult::Kind::Refined && result.comparisonCorrections == 1 &&
                      result.batch.targets == std::set<Target>{{a, Address::Witness(model.Comparisons().at(cmp)), 0}},
                  "failed to refine a spurious inequality " + result.reason);
            ++refined;
        } else {
            Check(result.kind == AnalysisResult::Kind::ConcreteCandidate &&
                      WLSimulator(m.ir).Verify(result.trace).kind == WLSimulator::VerificationKind::Confirmed,
                  "first-hit candidate failed source verification");
        }
    }
    Check(accepted == 32 && refined == 4, "incomplete comparison enumeration");
}

// Initial copy, free inputs, initialized and uninitialized states without
// next, and a synchronous write/copy chain with data from another group.
void Transitions(CoverageMode mode, unsigned width, bool repeat) {
    Model m(width);
    Id a = m.State(m.array), b = m.State(m.array, a);
    Id u = m.Input(m.array), d = m.State(m.array, m.zero), v = m.State(m.array);
    Id r = m.Input(m.array), single = m.Input(m.array), empty = m.Input(m.array);
    Id x = m.Input(m.index), y = m.Input(m.index), z = m.Input(m.index);
    Id sel = m.Input(m.bit), hold = m.Input(m.bit);
    Id base = m.Add(BTOR2_TAG_ite, m.array, {sel, u, m.Add(BTOR2_TAG_ite, m.array, {hold, d, v})});
    Id data = m.ReadBit(r, x);
    m.ReadBit(r, z);
    m.Next(a, m.Write(m.Write(base, y, m.ReadBit(a, x)), y, data));
    m.Next(b, a);
    m.ReadBit(b, z);
    m.ReadBit(a, y);
    m.ReadBit(empty, y);
    m.ReadBit(single, x);
    Id full = width == 3 ? m.Input(m.array) : 0;
    if (full) m.ReadBit(full, y);
    m.Bad(m.Eq(m.ReadBit(u, z), sel));

    ArrayAbstraction model(m.ir, {mode});
    auto p = model.InitialPrecision();
    if (full) p.full.insert(full);
    p.targets = {{a, Address::Native(z), 2}, {r, Address::Native(x), 0},
                 {a, Address::Native(y), 0}, {a, Address::Native(x), 1},
                 {r, Address::Native(z), 0}, {single, Address::Native(x), 0}};
    if (repeat) p.targets.push_back({a, Address::Native(z), 0});
    auto build = model.Build(p);
    const auto &points = build.Ports().points;
    Check(points.at(single).size() == 1 && points.at(empty).empty() &&
              (!full || points.at(full).size() == 8), "wrong group sizes");
    auto trace = Choices(build, 4);
    const auto low = BV(width, 3);
    auto other = BV(width, 5);
    if (width > 64) {
        other = low;
        other.SetBit(width - 1, true);
    }
    for (const auto &[target, id] : build.Ports().selector)
        trace.steps[0].stateValues.at(id) = target.address.id == y ? other : low;
    for (size_t t = 0; t < trace.steps.size(); ++t) {
        auto &step = trace.steps[t];
        auto &inputs = step.inputValues;
        inputs.at(x) = inputs.at(z) = low;
        inputs.at(y) = other;
        inputs.at(sel) = Bit(t == 0 || t == 3);
        inputs.at(hold) = Bit(t == 1);
        for (size_t i = 0; i < points.at(a).size(); ++i) {
            const auto &cells = points.at(a)[i].cells;
            const bool value = (t == 0 || t == 3) != (i > 0);
            inputs.at(cells.at(u)) = Bit(value);
            if (!t) step.stateValues.at(cells.at(a)) = Bit(!value);
            else step.stateValues.emplace(cells.at(d), Bit(value));
            step.stateValues[cells.at(v)] = Bit(!value);
        }
        inputs.at(points.at(r)[0].cells.at(r)) = Bit(t % 2);
        inputs.at(points.at(r)[1].cells.at(r)) = Bit(!(t % 2));
        inputs.at(points.at(single)[0].cells.at(single)) = Bit(true);
        if (full)
            for (const auto &point : points.at(full))
                inputs.at(point.cells.at(full)) = Bit(point.fixed.GetBit(0) != bool(t % 2));
    }
    auto run = CheckNormalization(model, build, trace);
    const bool overlap = repeat && (mode == CoverageMode::UC || mode == CoverageMode::OC);
    Check(run.bad.back() == !overlap, "unexpected guard at last frame");
    if (run.bad.back()) {
        const auto result = model.AnalyzeCounterexample(build, trace);
        Check(result.kind == AnalysisResult::Kind::ConcreteCandidate &&
                  WLSimulator(m.ir).Verify(result.trace).kind == WLSimulator::VerificationKind::Confirmed,
              "dynamic array projection failed " + result.reason);
    }
}

// Generate both monitors via normal CEGAR analysis, then replay with
// disagreeing free cells and a witness that hits the representative.
void Learned(CoverageMode mode) {
    Model m(3);
    Id a = m.State(m.array), b = m.State(m.array, a);
    Id i = m.Input(m.index), j = m.Input(m.index), data = m.Input(m.bit);
    Id pick = m.Input(m.bit), trigger = m.Input(m.bit);
    Id write = m.Write(a, i, data);
    m.Next(a, a);
    m.Next(b, write);
    m.ReadBit(b, j);
    Id same = m.Eq(a, write), step = m.Eq(a, b);
    Id branch = m.Add(BTOR2_TAG_ite, m.bit, {pick, same, step});
    m.Bad(m.Add(BTOR2_TAG_or, m.bit, {branch, trigger}));
    ArrayAbstraction model(m.ir, {mode});
    const auto now = model.Comparisons().at(same), later = model.Comparisons().at(step);
    auto initial = model.Build(model.InitialPrecision());
    auto p = model.InitialPrecision();
    for (bool transition : {false, true}) {
        auto raw = Choices(initial, transition ? 2 : 1);
        raw.steps[0].inputValues.at(pick) = Bit(true);
        raw.steps[0].inputValues.at(data) = Bit(true);
        for (size_t t = 0; t < raw.steps.size(); ++t) {
            SetPair(raw, initial.Ports().pairs.at(now), t, !transition || t);
            SetPair(raw, initial.Ports().pairs.at(later), t, true);
        }
        auto result = model.AnalyzeCounterexample(initial, raw);
        Check(result.kind == AnalysisResult::Kind::Refined && result.batch.lemmas.size() == 1 &&
                  result.batch.lemmas.begin()->step == transition && result.batch.reads.size() == 1,
              "failed to learn the expected write lemma " + result.reason);
        p.lemmas.insert(result.batch.lemmas.begin(), result.batch.lemmas.end());
        p.reads.insert(result.batch.reads.begin(), result.batch.reads.end());
    }
    p.targets = {{a, Address::Native(j), 0}, {a, Address::Native(i), 1}};
    auto build = model.Build(p);
    const auto &ports = build.Ports();
    auto raw = Choices(build, 2);
    auto &initialValues = raw.steps[0].stateValues;
    for (const auto &point : ports.points.at(a)) initialValues.at(point.selector) = BV(3, 3);
    initialValues.at(ports.points.at(a)[1].cells.at(a)) = Bit(true);
    for (size_t t = 0; t < 2; ++t) {
        auto &inputs = raw.steps[t].inputValues;
        inputs.at(i) = inputs.at(j) = BV(3, 3);
        inputs.at(data) = inputs.at(pick) = Bit(true);
        inputs.at(trigger) = Bit(t);
        inputs.at(ports.reads.at(*p.reads.begin()).miss) = Bit(true);
        SetPair(raw, ports.pairs.at(now), t, false, 3);
        SetPair(raw, ports.pairs.at(later), t, !t, 3);
    }
    auto run = CheckNormalization(model, build, raw);
    const auto &monitor = ports.monitor.at(later).at(0);
    Check(run.bad[1] && run.observations[0].at(ports.monitor.at(now).at(0).premise).IsOne() &&
              run.observations[0].at(monitor.history).IsZero() && run.observations[1].at(monitor.history).IsOne(),
          "learned monitors did not fire");
    const auto result = model.AnalyzeCounterexample(build, raw);
    Check(result.kind == AnalysisResult::Kind::ConcreteCandidate && result.trace.steps.size() == 2 &&
              WLSimulator(m.ir).Verify(result.trace).kind == WLSimulator::VerificationKind::Confirmed,
          "monitor trace failed confirmation");
}

void MixedPoints(CoverageMode mode) {
    Model m(80);
    const Id a = m.Input(m.array), i = m.Input(m.index);
    const Id zero = m.Add(BTOR2_TAG_zero, m.index);
    const Id fixed = m.ReadBit(a, -zero), dynamic = m.ReadBit(a, i);
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {fixed, dynamic}));
    ArrayAbstraction model(m.ir, {mode});
    auto p = model.InitialPrecision();
    p.targets.push_back({a, Address::Constant(BitVector::Ones(80)), 0});
    p.targets.push_back({a, Address::Native(i), 0});
    // The same address can be pinned before or after a symbolic target.
    // Give the second cell a conflicting value. The first must win both reads.
    for (int order = 0; order < 2; ++order) {
        auto build = model.Build(p);
        auto raw = Choices(build, 1);
        auto &step = raw.steps.front();
        const auto &points = build.Ports().points.at(a);
        step.inputValues.at(i) = BitVector::Ones(80);
        step.stateValues.at(points[1 - order].selector) = BitVector::Ones(80);
        step.inputValues.at(points[0].cells.at(a)) = Bit(true);
        Check(CheckNormalization(model, build, raw).bad.front(), "lost first matching cell");
        auto result = model.AnalyzeCounterexample(build, raw);
        Check(result.kind == AnalysisResult::Kind::ConcreteCandidate &&
                  WLSimulator(m.ir).Verify(result.trace).kind == WLSimulator::VerificationKind::Confirmed,
              "mixed point projection failed " + result.reason);
        std::swap(p.targets[0], p.targets[1]);
    }
}

void ReadRefinement(CoverageMode mode) {
    Model m(3);
    Id a = m.Input(m.array), i = m.Input(m.index), j = m.Input(m.index), k = m.Input(m.index);
    m.ReadBit(a, i);
    m.ReadBit(a, j);
    Id read = m.ReadBit(a, k);
    m.Bad(read);
    ArrayAbstraction model(m.ir, {mode});
    auto p = model.InitialPrecision();
    p.targets = {{a, Address::Native(i), 0}, {a, Address::Native(j), 0}};
    auto build = model.Build(p);
    auto raw = Choices(build, 1);
    auto &inputs = raw.steps[0].inputValues;
    inputs.at(build.Ports().points.at(a)[1].cells.at(a)) = Bit(true);
    inputs.at(k) = BV(3, 2);
    inputs.at(build.Ports().reads.at(model.OriginalReads().at(read)).miss) = Bit(true);
    Check(CheckNormalization(model, build, raw).bad.back(), "missing read endpoint");
    auto result = model.AnalyzeCounterexample(build, raw);
    const auto next = model.ExtendPrecision(build, result.batch);
    Check(result.kind == AnalysisResult::Kind::Refined && result.retained == 1 &&
              result.batch.targets == std::set<Target>{{a, Address::Native(k), 0}} &&
              next && next->targets.size() == 3,
          "missing ordinary read progress " + result.reason);
}

} // namespace

int main() {
    try {
        for (auto mode : {CoverageMode::DC, CoverageMode::GC, CoverageMode::UC, CoverageMode::OC}) {
            Compare(mode);
            for (unsigned width : {3, 80})
                for (bool repeat : {false, true}) Transitions(mode, width, repeat);
            Learned(mode);
            MixedPoints(mode);
            ReadRefinement(mode);
        }
        Check(inconsistent && derived, "normalization checks were vacuous");
        std::cout << "PASS representative slots, " << legal << " legal executions, " << inconsistent
                  << " inconsistent executions, " << changed << " changed cell values including " << derived
                  << " derived values\n";
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
