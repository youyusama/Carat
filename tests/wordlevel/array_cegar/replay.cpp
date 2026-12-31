#include "array_cegar/ReadReplay.h"
#include "array_cegar/Replay.h"

#include <algorithm>
#include <cstddef>
#include <exception>
#include <initializer_list>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>

using namespace car;
using namespace car::arrays;

namespace {

void Check(bool ok, const std::string &why) {
    if (!ok) throw std::runtime_error(why);
}

BitVector Bit(unsigned value) { return BitVector::FromUInt64(1, value); }

struct Model {
    Btor2IR ir;
    Id bit, index, array, zero, one;
    explicit Model(unsigned width = 1) {
        bit = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 1});
        index = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, width});
        array = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_array, 0, index, bit});
        zero = Add(BTOR2_TAG_zero, bit);
        one = Add(BTOR2_TAG_one, bit);
    }
    Id Add(Btor2Tag tag, Id sort, std::initializer_list<Id> args = {}) {
        Btor2IRNode node;
        node.id = ir.FreshId();
        node.sortId = sort;
        node.tag = tag;
        node.nargs = args.size();
        std::copy(args.begin(), args.end(), node.args.begin());
        ir.AddNode(node);
        return node.id;
    }
    Id State(Id sort, Id init = 0) {
        Id id = Add(BTOR2_TAG_state, sort);
        if (init) Add(BTOR2_TAG_init, sort, {id, init});
        return id;
    }
    Id ReadAt(Id a, Id i) { return Add(BTOR2_TAG_read, bit, {a, i}); }
    Id Write(Id a, Id i, Id u) { return Add(BTOR2_TAG_write, array, {a, i, u}); }
    void Next(Id a, Id rhs) { Add(BTOR2_TAG_next, ir.Node(a).sortId, {a, rhs}); }
    void Bad(Id x) { Add(BTOR2_TAG_bad, 0, {x}); }
};

// Supply arbitrary observations even for initialized states and later latch
// values. The projection must retain only the actual free choices.
WLTrace Blank(const ArrayAbstraction::BuildResult &build, size_t frames) {
    WLTrace trace;
    trace.steps.resize(frames);
    for (const auto &n : build.IR().Nodes()) {
        if (n.tag != BTOR2_TAG_input && n.tag != BTOR2_TAG_state) continue;
        for (auto &step : trace.steps) {
            auto &ports = n.tag == BTOR2_TAG_input ? step.inputValues : step.stateValues;
            ports.emplace(n.id, BitVector::Zero(build.IR().Sort(n.sortId).width));
        }
    }
    return trace;
}

// Exercise miss repair even for a constant address, as in a group that
// exceeded the initial slot budget. Preserve all original comparisons.
Precision WithoutSlots(const ArrayAbstraction &model) {
    auto p = model.InitialPrecision();
    p.targets.clear();
    p.full.clear();
    return p;
}

void BlockDeletion() {
    // Use distinct addresses so each surviving frame still has its own target.
    // A raw one matters only at the selected frames or in the optional XOR.
    Model m(10);
    const Id a = m.State(m.array, m.zero), index = m.Add(BTOR2_TAG_input, m.index);
    const Id r = m.ReadAt(a, index), enabled = m.Add(BTOR2_TAG_input, m.bit);
    const Id previous = m.State(m.bit, m.zero), compare = m.Add(BTOR2_TAG_input, m.bit);
    const Id seen = m.State(m.bit, m.zero);
    const Id selected = m.Add(BTOR2_TAG_and, m.bit, {r, enabled});
    const Id different = m.Add(BTOR2_TAG_xor, m.bit, {previous, r});
    const Id mismatch = m.Add(BTOR2_TAG_and, m.bit, {compare, different});
    const Id hit = m.Add(BTOR2_TAG_or, m.bit, {selected, mismatch});
    const Id bad = m.Add(BTOR2_TAG_or, m.bit, {seen, hit});
    m.Next(a, a);
    m.Next(previous, r);
    m.Next(seen, bad);
    m.Bad(bad);
    ArrayAbstraction abs(m.ir);
    const auto build = abs.Build(abs.InitialPrecision());
    const Id miss = build.Ports().reads.at(abs.OriginalReads().at(r)).miss;
    const auto run = [&](unsigned frames, const std::set<unsigned> &required, bool checkPair = false) {
        auto trace = Blank(build, frames);
        std::set<Target> expected;
        for (unsigned t = 0; t < frames; ++t) {
            auto &input = trace.steps[t].inputValues;
            input.at(index) = BitVector::FromUInt64(10, t);
            input.at(miss) = Bit(1);
            input.at(compare) = Bit(checkPair && t == 1);
            if (required.count(t)) {
                input.at(enabled) = Bit(1);
                expected.insert({a, Address::Native(index), frames - 1 - t});
            }
        }
        auto result = abs.AnalyzeCounterexample(build, std::move(trace));
        Check(result.kind == AnalysisResult::Kind::Refined, result.reason);
        Check(result.readCorrections == frames && result.retained == required.size() &&
                  result.batch.targets == expected && abs.ExtendPrecision(build, result.batch).has_value(),
              "block deletion lost a required correction or failed to extend precision");
#ifdef NDEBUG
        constexpr size_t initial = 4;
#else
        constexpr size_t initial = 6; // includes the empty-repair cross-check
#endif
        Check(result.simulations == initial + 2 * result.trials, "read trial accounting");
        return result.trials;
    };

    Check(run(63, {62}) == 64, "small correction set did not use the original fixed-point scan");
    // Removing either of the first two corrections alone makes the XOR true.
    // Removing both together still blocks the endpoint.
    Check(run(64, {63}, true) < 16, "missed a non-monotone block deletion");
    Check(run(129, {0, 35, 66, 128}) < 80, "scattered corrections prevented block pruning");
    std::set<unsigned> all;
    for (unsigned t = 0; t < 64; ++t) all.insert(t);
    Check(run(64, all) == 80, "dense correction set exceeded the block budget or skipped a survivor");
}

void ReadTargetValues(CoverageMode mode) {
    // Every raw one must be corrected to clear the accumulated bad bit.
    Model m(80);
    const Id a = m.State(m.array, m.zero), copy = m.State(m.array, a), b = m.State(m.array, m.zero);
    const Id i = m.Add(BTOR2_TAG_input, m.index), j = m.Add(BTOR2_TAG_input, m.index);
    const Id ri = m.ReadAt(a, i), rj = m.ReadAt(copy, j), rb = m.ReadAt(b, i);
    const Id rc = m.ReadAt(a, m.Add(BTOR2_TAG_zero, m.index));
    const Id seen = m.State(m.bit, m.zero);
    Id bad = seen;
    for (Id r : {ri, rj, rb, rc}) bad = m.Add(BTOR2_TAG_or, m.bit, {bad, r});
    m.Next(a, a);
    m.Next(copy, a);
    m.Next(b, b);
    m.Next(seen, bad);
    m.Bad(bad);

    ArrayAbstraction abs(m.ir, {mode});
    const auto build = abs.Build(WithoutSlots(abs));
    auto trace = Blank(build, 5);
    const auto miss = [&](size_t t, Id r) {
        trace.steps[t].inputValues.at(build.Ports().reads.at(abs.OriginalReads().at(r)).miss) = Bit(1);
    };
    const auto low = BitVector::One(80);
    auto high = low;
    high.SetBit(79, true);
    trace.steps[0].inputValues.at(i) = low;
    trace.steps[1].inputValues.at(j) = low;
    trace.steps[1].inputValues.at(i) = high;
    trace.steps[2].inputValues.at(i) = high;
    miss(0, ri);
    miss(1, rj); // same group and low address, shorter delay
    miss(1, ri);
    miss(2, ri); // same port and high address, shorter delay
    miss(2, rb); // independent group at the same high address
    miss(0, rc);
    miss(3, rj); // j is zero here, but the constant already has delay zero

    const auto result = abs.AnalyzeCounterexample(build, std::move(trace));
    Check(result.kind == AnalysisResult::Kind::Refined, result.reason);
    const std::set<Target> expected{{a, Address::Native(j), 3}, {a, Address::Native(i), 2},
                                    {b, Address::Native(i), 2}, {a, Address::Constant(BitVector::Zero(80)), 0}};
    Check(result.retained == 7 && result.batch.targets == expected,
          "read targets did not keep the shortest delay per group and full-width address");
    const auto next = abs.ExtendPrecision(build, result.batch);
    Check(next && next->targets.size() == expected.size(), "deduplicated targets did not extend precision");
    const auto refined = abs.Build(*next);
    Check(abs.SelectorCount(refined) == 3 && !refined.Ports().reads.at(abs.OriginalReads().at(rc)).miss,
          "a constant learned during refinement should need neither a selector nor a fallback");
}

void ReadTargetSplit(CoverageMode mode) {
    Model m;
    const Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    const Id i = m.Add(BTOR2_TAG_input, m.index), j = m.Add(BTOR2_TAG_input, m.index);
    const Id ri = m.ReadAt(a, i), rj = m.ReadAt(a, j), nested = m.ReadAt(b, ri);
    m.Bad(m.Add(BTOR2_TAG_or, m.bit, {m.Add(BTOR2_TAG_or, m.bit, {ri, rj}), nested}));
    ArrayAbstraction abs(m.ir, {mode});
    auto precision = abs.InitialPrecision();
    precision.targets.push_back({b, Address::Constant(Bit(1)), 0});
    const auto analyze = [&](const ArrayAbstraction::BuildResult &build, unsigned index) {
        auto trace = Blank(build, 1);
        auto &step = trace.steps.front();
        step.inputValues.at(i) = Bit(index);
        Check(build.Ports().points.at(b).front().fixed.IsOne(), "wrong fixed address");
        for (const auto &[read, port] : build.Ports().reads) step.inputValues.at(port.miss) = Bit(1);
        return abs.AnalyzeCounterexample(build, std::move(trace));
    };

    // b[ri] hits 1 on the original trace and misses 0 after correcting ri.
    // The two a reads tie at zero. Stable port order selects the last one.
    const auto first = abs.Build(precision);
    const auto same = analyze(first, 0);
    Check(same.kind == AnalysisResult::Kind::Refined, same.reason);
    Check(same.retained == 3 && same.batch.targets == std::set<Target>{{a, Address::Native(j), 0}},
          "unstable tie or target requested for a hit on the original endpoint");
    const auto second = abs.Build(abs.ExtendPrecision(first, same.batch).value());
    const auto split = analyze(second, 1);
    Check(split.kind == AnalysisResult::Kind::Refined, split.reason);
    Check(split.retained == 2 && split.batch.targets == std::set<Target>{{a, Address::Native(i), 0}},
          "the earlier alias prevented refinement after the addresses separated");
    const auto next = abs.ExtendPrecision(second, split.batch);
    Check(next && next->targets.size() == 3, "refining the split address discarded an old target");
}

void NestedReads() {
    // Design §8.5. Under correction of r2 alone its address is still 1.
    Model m;
    Id a = m.State(m.array, m.zero), base = m.State(m.array, m.zero);
    Id b = m.Write(base, m.one, m.one);
    Id r1 = m.ReadAt(a, m.zero), r2 = m.ReadAt(b, r1);
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {r1, r2}));
    ArrayAbstraction abs(m.ir);
    auto build = abs.Build(WithoutSlots(abs));
    auto trace = Blank(build, 1);
    for (const auto &[read, port] : build.Ports().reads) trace.steps[0].inputValues.at(port.miss) = Bit(1);
    const auto result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::Refined, result.reason);
    Check(result.readCorrections == 2 && result.retained == 1 && result.trials == 3,
          "nested read deletion order or fixed point");
    Check(result.batch.targets == std::set<Target>{{a, Address::Constant(Bit(0)), 0}},
          "nested read retained an obsolete correction");
}

void RepairIsolation() {
    Model m;
    Id a = m.State(m.array, m.zero), r = m.ReadAt(a, m.zero);
    m.Bad(r);
    ArrayAbstraction model(m.ir);
    auto build = model.Build(WithoutSlots(model));
    auto trace = Blank(build, 1);
    auto port = build.Ports().reads.at(model.OriginalReads().at(r));
    trace.steps[0].inputValues.at(port.miss) = Bit(1);
    Replay replay{model, build, {}, {}, {}};
    ReadReplay reads(replay, std::move(trace));
    Check(!reads.ReplayConcrete() && reads.SimulateAbstract(), "bad repair isolation fixture");
    const auto before = replay.simulations;
    Check(!reads.Repair(nullptr, {}, false) && replay.v.empty() && replay.simulations == before + 2 &&
              reads.CandidateCount() == 1,
          "read-only repair retained history, dropped candidates, or repeated a simulation");

    bool interrupted = false;
    try {
        reads.Repair(nullptr, [&](size_t, const WLSimulator::Frame &frame) {
            Check(frame.Scalar(port.value).IsZero(), "miss input was not patched");
            throw std::runtime_error("stop after patch");
        });
    } catch (const std::runtime_error &err) {
        interrupted = std::string(err.what()).find("stop after patch") != std::string::npos;
    }
    const std::set<ReadEvent> empty;
    Check(interrupted && reads.Repair(&empty), "observer exception left the miss input patched");
    Check(!reads.Repair() && replay.v.at(0).Scalar(r).IsZero(), "diagnostic history was not restored");
}

void FinalConstraint() {
    Model m;
    Id a = m.State(m.array, m.zero);
    Id i = m.Add(BTOR2_TAG_input, m.index);
    Id x = m.State(m.bit, m.one), phase = m.State(m.bit, m.zero);
    Id r = m.ReadAt(a, -i);
    m.Next(a, a);
    m.Next(x, r);
    m.Next(phase, m.one);
    m.Add(BTOR2_TAG_constraint, 0, {x});
    m.Bad(phase);
    ArrayAbstraction abs(m.ir);
    const auto build = abs.Build(abs.InitialPrecision());
    auto trace = Blank(build, 2);
    Id miss = build.Ports().reads.at(abs.OriginalReads().at(r)).miss;
    trace.steps[0].inputValues.at(miss) = Bit(1);
    auto result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::Refined, result.reason);
    Check(result.batch.targets == std::set<Target>{{a, Address::Native(-i), 1}},
          "constraint at the last frame was dropped or negative address lost");
    trace.steps[0].inputValues.at(miss) = Bit(0);
    result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::Unknown &&
              result.reason.find("abstract endpoint") != std::string::npos,
          "malformed decoded endpoint should fail closed");
}

void RecomputedInitials() {
    Model m;
    Id a = m.State(m.array, m.zero), r = m.ReadAt(a, m.zero);
    Id b = m.State(m.array, -r), c = m.State(m.array, m.zero);
    Id x = m.State(m.bit, r);
    Id neq = m.Add(BTOR2_TAG_neq, m.bit, {c, b});
    Id eq = m.Add(BTOR2_TAG_eq, m.bit, {b, c});
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {x, -neq}));
    ArrayAbstraction abs(m.ir);
    auto build = abs.Build(WithoutSlots(abs));
    auto trace = Blank(build, 1);
    auto pair = abs.Comparisons().at(eq);
    Check(abs.Comparisons().at(neq) == pair &&
              build.Ports().pairs.at(pair).initial.kind == Initial::Kind::Defaults,
          "reversed comparisons did not share the default initializer");
    trace.steps[0].inputValues.at(build.Ports().reads.at(abs.OriginalReads().at(r)).miss) = Bit(1);
    Replay replay{abs, build, {}, {}, {}};
    ReadReplay reads(replay, trace);
    Check(!reads.ReplayConcrete() && reads.SimulateAbstract(), "bad replay of scalar initializer");
    Check(!reads.Repair(), "read correction did not affect the initial state");
    const auto &v = replay.v.at(0);
    Check(!v.equal.at(pair) && v.Scalar(eq).IsZero() && v.Scalar(neq).IsOne() && v.Scalar(x).IsZero() &&
              v.Array(m.ir, {b}).defaultValue->IsOne(),
          "stale scalar, uniform or comparison initializer");
    const auto result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::Refined && result.readCorrections == 1 && result.retained == 1,
          "initial read refinement failed: " + result.reason);
}

void FullComparison() {
    // The comparison is true in the concrete replay and false on pi_A.
    // Repair keeps its free bit. Only the full-domain constraint now fails.
    Model m;
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero), c = m.State(m.array, m.zero);
    Id r = m.ReadAt(a, m.zero);
    Id q = m.Add(BTOR2_TAG_eq, m.bit, {m.Write(b, m.zero, r), c});
    m.Bad(-q);
    ArrayAbstraction abs(m.ir);
    auto precision = WithoutSlots(abs);
    precision.full.insert(b);
    auto build = abs.Build(precision);
    auto trace = Blank(build, 1);
    trace.steps[0].inputValues.at(build.Ports().reads.at(abs.OriginalReads().at(r)).miss) = Bit(1);
    Replay replay{abs, build, {}, {}, {}};
    ReadReplay reads(replay, trace);
    Check(!reads.ReplayConcrete() && reads.SimulateAbstract(), "bad full comparison fixture");
    Check(!reads.Repair() && !replay.v.at(0).equal.at(abs.Comparisons().at(q)),
          "repair did not preserve the full comparison's free bit");
    auto result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::Refined && result.batch.lemmas.empty() &&
              result.batch.targets == std::set<Target>{{a, Address::Constant(Bit(0)), 0}},
          "full comparison inconsistency should refine the upstream read");
}

void ConditionalArrayUpdate() {
    Model m;
    Id a = m.State(m.array, m.zero);
    Id b = m.State(m.array, m.zero), c = m.State(m.array, m.one);
    Id i = m.Add(BTOR2_TAG_input, m.bit), phase = m.State(m.bit, m.zero);
    Id r = m.ReadAt(a, i);
    m.Next(a, a);
    m.Next(b, m.Add(BTOR2_TAG_ite, m.array, {r, c, b}));
    m.Next(c, b);
    m.Next(phase, m.one);
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {phase, m.ReadAt(b, i)}));
    ArrayAbstraction abs(m.ir);
    auto precision = abs.InitialPrecision();
    precision.full.insert(b);
    auto build = abs.Build(precision);
    auto trace = Blank(build, 2);
    const auto &ports = build.Ports();
    trace.steps[0].inputValues.at(ports.reads.at(abs.OriginalReads().at(r)).miss) = Bit(1);
    Replay replay{abs, build, {}, {}, {}};
    ReadReplay reads(replay, trace);
    Check(!reads.ReplayConcrete() && reads.SimulateAbstract(), "bad conditional update fixture");
    const std::set<ReadEvent> empty;
    Check(reads.Repair(&empty,
                       [&](size_t t, const WLSimulator::Frame &frame) {
                           if (!t) return;
                           for (const auto &point : ports.points.at(b)) {
                               Check(frame.Scalar(point.cells.at(b)).IsOne() &&
                                         frame.Scalar(point.cells.at(c)).IsZero(),
                                     "array swap did not use old values");
                           }
                       }),
          "unchanged control should preserve bad");
    Check(!reads.Repair() && replay.v.at(1).roots.at(b).defaultValue->IsZero(),
          "array selection was not recomputed after correcting its guard");
    auto result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::Refined &&
              result.batch.targets == std::set<Target>{{a, Address::Native(i), 1}},
          "conditional update did not refine the original read");
}

void SupportHitToMiss() {
    Model m;
    Id a = m.State(m.array, m.zero), b = m.State(m.array, m.zero);
    Id r = m.ReadAt(a, m.zero);
    m.Write(b, r, m.one); // legal address source, no original b[r] read
    m.Bad(m.one);
    ArrayAbstraction abs(m.ir);
    auto precision = WithoutSlots(abs);
    const auto support = abs.RootRead(b, abs.OriginalAddress(r));
    precision.reads.insert(support);
    precision.targets.push_back({b, Address::Constant(Bit(1)), 0});
    const auto build = abs.Build(precision);
    auto trace = Blank(build, 1);
    const auto &ports = build.Ports();
    const auto &port = ports.reads.at(support);
    Check(ports.points.at(b).front().fixed.IsOne(), "missing fixed support cell");
    trace.steps[0].inputValues.at(ports.reads.at(abs.OriginalReads().at(r)).miss) = Bit(1);
    trace.steps[0].inputValues.at(port.miss) = Bit(1);
    Replay replay{abs, build, {}, {}, {}};
    ReadReplay reads(replay, trace);
    Check(reads.SimulateAbstract(), "initial support address did not hit");
    std::set<ReadEvent> active{{0, abs.OriginalReads().at(r)}};
    Check(reads.Repair(&active,
                       [&](size_t, const WLSimulator::Frame &frame) {
                           Check(frame.Scalar(port.value).IsOne(),
                                 "a newly exposed miss lost its original input");
                       }),
          "support trial should preserve bad");
    Check(reads.Repair() && reads.CandidateCount() == 2, "auxiliary read was not repaired");
    RefinementBatch batch;
    Check(
        replay.RequestSlotOnMiss(batch, b, support.address, 0, replay.v.at(0).AddressValue(support.address)),
        "support address was incorrectly checked against pi_A");
    const auto next = abs.ExtendPrecision(build, batch);
    Check(next && next->targets.size() == 2, "support miss was discarded at commit");
}

void Projection() {
    Model m(2);
    Id a = m.State(m.array), b = m.State(m.array, m.zero), u = m.Add(BTOR2_TAG_input, m.array);
    Id i = m.Add(BTOR2_TAG_input, m.index), j = m.Add(BTOR2_TAG_input, m.index);
    m.ReadAt(a, i);
    m.ReadAt(a, j);
    auto lhs = m.Add(BTOR2_TAG_and, m.bit, {m.ReadAt(a, i), m.ReadAt(b, i)});
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {lhs, m.ReadAt(u, j)}));
    m.Add(BTOR2_TAG_constraint, 0, {m.Add(BTOR2_TAG_eq, m.bit, {i, j})});
    ArrayAbstraction abs(m.ir);
    auto precision = abs.InitialPrecision();
    precision.full.insert(u);
    precision.targets = {
        {a, abs.OriginalAddress(i), 0}, {a, abs.OriginalAddress(j), 0}, {b, abs.OriginalAddress(i), 0}};
    auto build = abs.Build(precision);
    auto trace = Blank(build, 3);
    const auto &points = build.Ports().points;
    for (const auto &point : points.at(a)) trace.steps[1].stateValues.at(point.cells.at(a)) = Bit(1);
    for (size_t t : {0, 1}) {
        trace.steps[t].stateValues.at(points.at(b)[0].cells.at(b)) = Bit(1);
        trace.steps[t].inputValues.at(points.at(u)[0].cells.at(u)) = Bit(1);
    }
    trace.steps[2].inputValues.at(j) = BitVector::FromUInt64(2, 2);
    auto result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::ConcreteCandidate && result.trace.steps.size() == 2,
          "earliest legal prefix was not retained: " + result.reason);
    const auto &s0 = result.trace.steps.at(0), &s1 = result.trace.steps.at(1);
    Check(!s0.arrayStateValues.count(b) && s1.arrayStateValues.at(b).entries[0].value.IsOne(),
          "no-next state's initializer or free successor changed");
    Check(s0.arrayStateValues.at(a).entries.size() == 1 && s1.arrayStateValues.at(a).entries.size() == 1 &&
              s1.arrayInputValues.at(u).entries.size() == 4,
          "free array projection has wrong coverage");
    Check(WLSimulator(m.ir).Verify(result.trace).kind == WLSimulator::VerificationKind::Confirmed,
          "projected concrete trace failed verification");
    auto duplicate = trace;
    const Id later = points.at(a)[1].cells.at(a);
    duplicate.steps[1].stateValues.at(later) = Bit(0);
    result = abs.AnalyzeCounterexample(build, duplicate);
    Check(result.kind == AnalysisResult::Kind::ConcreteCandidate && result.trace.steps.size() == 2 &&
              result.trace.steps[1].arrayStateValues.at(a).entries.at(0).value.IsOne() &&
              WLSimulator(m.ir).Verify(result.trace).kind == WLSimulator::VerificationKind::Confirmed,
          "duplicate free successor did not use the first physical slot");
    auto bad = duplicate;
    bad.steps[1].stateValues.erase(later);
    result = abs.AnalyzeCounterexample(build, bad);
    Check(result.kind == AnalysisResult::Kind::Unknown && result.reason.find("decoded port") != std::string::npos,
          "normalization hid a missing duplicate");
    bad = duplicate;
    bad.steps[1].stateValues.at(later) = BitVector::Zero(2);
    result = abs.AnalyzeCounterexample(build, bad);
    Check(result.kind == AnalysisResult::Kind::Unknown && result.reason.find("decoded port") != std::string::npos,
          "normalization hid a malformed duplicate");
    bad = duplicate;
    bad.steps[1].inputValues.emplace(later, Bit(0));
    result = abs.AnalyzeCounterexample(build, bad);
    Check(result.kind == AnalysisResult::Kind::Unknown && result.reason.find("unexpected port") != std::string::npos,
          "normalization hid an unexpected input");
    bad = trace;
    bad.steps[1].inputValues.erase(points.at(u)[3].cells.at(u));
    result = abs.AnalyzeCounterexample(build, bad);
    Check(result.kind == AnalysisResult::Kind::Unknown &&
              result.reason.find("decoded port") != std::string::npos,
          "missing free cell silently completed");
    bad = trace;
    bad.steps[0].inputValues.at(j) = BitVector::FromUInt64(2, 1);
    result = abs.AnalyzeCounterexample(build, bad);
    Check(result.kind == AnalysisResult::Kind::Unknown, "accepted a bad frame after an invalid prefix");
}

void WideProjection() {
    Model m(80);
    Id a = m.Add(BTOR2_TAG_input, m.array), i = m.Add(BTOR2_TAG_input, m.index);
    m.Bad(m.ReadAt(a, -i));
    ArrayAbstraction abs(m.ir);
    auto precision = abs.InitialPrecision();
    precision.targets.push_back({a, Address::Native(-i), 0});
    auto build = abs.Build(precision);
    const auto &point = build.Ports().points.at(a).front();
    auto trace = Blank(build, 1);
    auto address = BitVector::Zero(80), inverse = BitVector::Ones(80);
    address.SetBit(79, true);
    inverse.SetBit(79, false);
    trace.steps[0].stateValues.at(point.selector) = address;
    trace.steps[0].inputValues.at(i) = inverse;
    trace.steps[0].inputValues.at(point.cells.at(a)) = Bit(1);
    auto result = abs.AnalyzeCounterexample(build, trace);
    Check(result.kind == AnalysisResult::Kind::ConcreteCandidate &&
              result.trace.steps[0].arrayInputValues.at(a).entries[0].index == address &&
              WLSimulator(m.ir).Verify(result.trace).kind == WLSimulator::VerificationKind::Confirmed,
          "wide signed address was truncated during projection");
}

void DynamicCallback() {
    Model m;
    Id a = m.Add(BTOR2_TAG_const, m.array, {m.zero});
    Id b = m.Add(BTOR2_TAG_const, m.array, {m.one});
    Id r = m.ReadAt(a, m.zero);
    Id x = m.State(m.bit, -r);
    Id neq = m.Add(BTOR2_TAG_neq, m.bit, {a, b});
    Id scalar = m.Add(BTOR2_TAG_eq, m.bit, {x, m.one});
    m.Bad(m.Add(BTOR2_TAG_and, m.bit, {neq, scalar}));
    WLSimulator sim(m.ir);
    WLTrace trace;
    trace.steps.resize(1);
    WLSimulator::SimulationOptions options;
    size_t calls = 0;
    options.onArrayOp = [&](size_t t, const Btor2IRNode &node, const BitVector &exact,
                            const WLSimulator::Frame &frame) {
        ++calls;
        Check(t == 0 && (node.id == r || node.id == neq), "callback for a scalar comparison");
        Check(exact.IsOne() == (node.id == neq), "callback got wrong polarity");
        Check(frame.Scalar(m.one).IsOne(), "callback could not inspect a dependency");
        return Bit(node.id == r);
    };
    auto result = sim.Simulate(trace, {x, r, -r, neq}, WLSimulator::MissingChoices::Reject, options);
    const auto &frame = result.observations[0];
    Check(calls == 2 && frame.at(x).IsZero() && frame.at(-r).IsZero() && frame.at(r).IsOne() &&
              frame.at(neq).IsZero() && !result.bad[0],
          "dynamic callback was late or duplicated");
    for (bool cycle : {false, true}) {
        options.onArrayOp = [=](size_t, const Btor2IRNode &node, const BitVector &,
                                const WLSimulator::Frame &f) {
            return cycle ? f.Scalar(node.id) : BitVector::Zero(2);
        };
        bool rejected = false;
        try {
            sim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options);
        } catch (const std::exception &err) {
            rejected = std::string(err.what()).find(cycle ? "cyclic" : "width") != std::string::npos;
        }
        Check(rejected, "unsafe callback accepted");
        Check(sim.Verify(trace).kind == WLSimulator::VerificationKind::Confirmed,
              "Verify inherited simulation callbacks or stale cache");
    }
}

void DeepWrites() {
    Model m;
    Id source = m.Add(BTOR2_TAG_const, m.array, {-m.one});
    Id current = source;
    for (unsigned k = 0; k < 8193; ++k) {
        Id value = -m.ReadAt(current, m.zero);
        current = m.Write(current, m.zero, value);
        if (k % 8 == 0) current = m.Add(BTOR2_TAG_ite, m.array, {-m.zero, current, source});
    }
    Id state = m.State(m.array, m.zero);
    m.Next(state, current);
    m.Bad(m.ReadAt(state, m.zero));
    WLTrace trace;
    trace.steps.resize(2);
    WLSimulator sim(m.ir);
    Check(sim.Verify(trace).kind == WLSimulator::VerificationKind::Confirmed,
          "deep writes or synchronous array update failed");
    WLSimulator::SimulationOptions options;
    options.onFrame = [&](size_t, const WLSimulator::Frame &frame) {
        ReplayFrame snapshot;
        for (const auto &node : m.ir.Nodes())
            if (node.sortId == m.bit) snapshot.scalar.emplace(node.id, frame.Scalar(node.id));
        auto value = snapshot.Array(m.ir, {current});
        Check(value.defaultValue->IsZero() && value.entries.size() == 1 &&
                  value.entries.front().value.IsOne(),
              "deep diagnostic path lost outermost store");
        Check(snapshot.Read(m.ir, {current}, Bit(0)).IsOne() &&
                  snapshot.Read(m.ir, {current}, Bit(1)).IsZero(),
              "deep point read lost a store or the uniform default");
    };
    sim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options);
}

void WidePointReads() {
    Model m(80);
    Id index = m.Add(BTOR2_TAG_input, m.index), select = m.Add(BTOR2_TAG_input, m.bit);
    Id root = m.State(m.array), copy = m.State(m.array, root);
    m.Next(copy, root);
    Id uniform = m.Add(BTOR2_TAG_const, m.array, {-m.zero});
    Id inner = m.Write(copy, index, m.one);
    Id outer = m.Write(inner, index, m.zero);
    Id branch = m.Add(BTOR2_TAG_ite, m.array, {-select, outer, uniform});
    Id final = m.Write(branch, -index, -m.zero);
    m.Bad(m.ReadAt(final, index));

    const auto x = BitVector::FromHex(80, "80000000000000000001");
    const auto y = BitVector::FromHex(80, "7ffffffffffffffffffe");
    const auto z = BitVector::FromHex(80, "00000000000000000001");
    WLTrace trace;
    trace.steps.resize(3);
    for (size_t t = 0; t < trace.steps.size(); ++t) {
        auto &step = trace.steps[t];
        step.inputValues.emplace(index, x);
        step.inputValues.emplace(select, Bit(t == 1));
        step.arrayStateValues.emplace(root, ArrayValue{Bit(t != 0), {{z, Bit(t == 0)}}});
    }
    WLSimulator sim(m.ir);
    WLSimulator::SimulationOptions options;
    options.onFrame = [&](size_t, const WLSimulator::Frame &frame) {
        ReplayFrame v;
        for (Id scalar : {index, m.zero}) v.scalar.emplace(scalar, frame.Scalar(scalar));
        // The outermost hit must not inspect the unavailable inner branch.
        Check(v.Read(m.ir, {final}, y).IsOne(), "point read passed an outermost hit");
        for (Id scalar : {m.one, select}) v.scalar.emplace(scalar, frame.Scalar(scalar));
        for (Id id : {root, copy}) v.roots.emplace(id, frame.Array(id));
        for (const auto &address : {x, y, z}) {
            Check(v.Read(m.ir, {-m.zero, true}, address).IsOne(), "uniform term point read");
            for (Id id : {root, copy, uniform, inner, outer, branch, final}) {
                const auto value = v.Read(m.ir, {id}, address);
                Check(value == frame.ReadArray(id, address) && value == ReadAt(v.Array(m.ir, {id}), address),
                      "point read disagrees with simulation or materialized array");
            }
        }
    };
    sim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options);
}

void ExhaustiveTwoPass() {
    // Architecture §8.3. The oracle uses plain two-element arrays, independent
    // of the simulator's sparse representation, slot code and read callbacks.
    Model m;
    const Id a = m.State(m.array), b = m.State(m.array), x = m.State(m.bit);
    const Id u = m.Add(BTOR2_TAG_input, m.bit);
    const Id r1 = m.ReadAt(a, x), r2 = m.ReadAt(b, r1);
    m.Next(a, a);
    m.Next(b, m.Write(b, r1, m.Add(BTOR2_TAG_xor, m.bit, {r2, u})));
    m.Next(x, r2);
    m.Bad(m.one);
    ArrayAbstraction abs(m.ir);
    auto precision = abs.InitialPrecision();
    precision.targets = {{a, abs.OriginalAddress(x), 0}, {b, abs.OriginalAddress(r1), 0}};
    auto build = abs.Build(precision);
    const auto &ports = build.Ports();
    const auto &pa = ports.points.at(a).front(), &pb = ports.points.at(b).front();
    const Read &read1 = abs.OriginalReads().at(r1), &read2 = abs.OriginalReads().at(r2);
    const auto &first = ports.reads.at(read1), &second = ports.reads.at(read2);
    size_t runs = 0;
    for (unsigned inputs = 0; inputs < (1u << 11); ++inputs) {
        const auto bit = [&](unsigned i) { return (inputs >> i) & 1u; };
        const unsigned p = bit(0), q = bit(1);
        auto trace = Blank(build, 2);
        auto &state = trace.steps[0].stateValues;
        state.at(pa.selector) = Bit(p);
        state.at(pb.selector) = Bit(q);
        state.at(pa.cells.at(a)) = Bit(bit(2));
        state.at(pb.cells.at(b)) = Bit(bit(3));
        state.at(x) = Bit(bit(4));
        for (unsigned t = 0; t < 2; ++t) {
            auto &in = trace.steps[t].inputValues;
            in.at(u) = Bit(bit(5 + t));
            in.at(first.miss) = Bit(bit(7 + 2 * t));
            in.at(second.miss) = Bit(bit(8 + 2 * t));
        }
        Replay replay{abs, build, {}, {}, {}};
        ReadReplay reads(replay, trace);
        bool original = reads.SimulateAbstract();
        for (unsigned mask = 0; mask < 16; ++mask) {
            auto correct = [&](unsigned t, unsigned k) { return (mask >> (2 * t + k)) & 1u; };
            std::set<ReadEvent> active;
            for (unsigned t = 0; t < 2; ++t) {
                if (correct(t, 0)) active.emplace(t, read1);
                if (correct(t, 1)) active.emplace(t, read2);
            }
            unsigned A[2]{}, B[2]{}, X = bit(4);
            A[p] = bit(2);
            B[q] = bit(3);
            bool expected = false;
            unsigned frames = 0;
            const bool endpoint = reads.Repair(&active, [&](size_t t, const WLSimulator::Frame &f) {
                Check(t == frames++, "missing repaired frame");
                const unsigned Y = (correct(t, 0) || X == p) ? A[X] : bit(7 + 2 * t);
                const unsigned Z = (correct(t, 1) || Y == q) ? B[Y] : bit(8 + 2 * t);
                if (f.Scalar(x).IsOne() != X || f.Scalar(pa.cells.at(a)).IsOne() != A[p] ||
                    f.Scalar(pb.cells.at(b)).IsOne() != B[q] || f.Scalar(first.value).IsOne() != Y ||
                    f.Scalar(second.value).IsOne() != Z)
                    throw std::runtime_error("two-pass disagreement on inputs " + std::to_string(inputs) +
                                             " mask " + std::to_string(mask));
                expected = X == p && Y == q; // both delay-zero target addresses
                X = Z;
                B[Y] = Z ^ bit(5 + t);
            });
            Check(frames == 2 && endpoint == expected, "wrong repaired endpoint");
            Check(mask || endpoint == original, "empty repair changed original endpoint");
            ++runs;
        }
    }
    Check(runs == 32768, "two-pass enumeration incomplete");
}

} // namespace

int main() {
    try {
        BlockDeletion();
        for (auto mode : {CoverageMode::DC, CoverageMode::GC, CoverageMode::UC, CoverageMode::OC}) {
            ReadTargetValues(mode);
            ReadTargetSplit(mode);
        }
        NestedReads();
        RepairIsolation();
        FinalConstraint();
        RecomputedInitials();
        FullComparison();
        ConditionalArrayUpdate();
        SupportHitToMiss();
        Projection();
        WideProjection();
        DynamicCallback();
        DeepWrites();
        WidePointReads();
        ExhaustiveTwoPass();
        std::cout << "PASS read replay including 32768 two-pass assignments\n";
    } catch (const std::exception &error) {
        std::cerr << "FAIL " << error.what() << '\n';
        return 1;
    }
}
