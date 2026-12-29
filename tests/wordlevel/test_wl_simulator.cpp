#include "WLSimulator.h"

#include <algorithm>
#include <iostream>
#include <limits>
#include <stdexcept>

using namespace car;
using Kind = WLSimulator::VerificationKind;

namespace {
unsigned checks = 0;

void Check(bool condition, const std::string &reason) {
    ++checks;
    if (!condition) throw std::runtime_error(reason);
}

struct Model {
    Btor2IR ir;
    explicit Model(unsigned indexWidth = 2, unsigned dataWidth = 4) {
        ir.AddSort({1, BTOR2_TAG_SORT_bitvec, 1, 0, 0});
        ir.AddSort({2, BTOR2_TAG_SORT_bitvec, indexWidth, 0, 0});
        ir.AddSort({3, BTOR2_TAG_SORT_bitvec, dataWidth, 0, 0});
        ir.AddSort({4, BTOR2_TAG_SORT_array, 0, 2, 3});
    }
    int64_t Add(Btor2Tag tag, int64_t sort, std::initializer_list<int64_t> args = {}) {
        Btor2IRNode node;
        node.id = ir.FreshId();
        node.tag = tag;
        node.sortId = sort;
        node.nargs = args.size();
        std::copy(args.begin(), args.end(), node.args.begin());
        ir.AddNode(node);
        return node.id;
    }
    int64_t Eq(int64_t a, int64_t b) { return Add(BTOR2_TAG_eq, 1, {a, b}); }
    void Bad(int64_t condition) { Add(BTOR2_TAG_bad, 0, {condition}); }
};

BitVector BV(unsigned width, uint64_t value) {
    return BitVector::FromUInt64(width, value);
}

ArrayValue Array(unsigned width, uint64_t value) {
    ArrayValue result;
    result.defaultValue = BV(width, value);
    return result;
}

void Expect(WLSimulator &sim, const WLTrace &trace, Kind expected,
            const std::string &name, const std::string &diagnostic = {}) {
    const auto result = sim.Verify(trace);
    ++checks;
    if (result.kind != expected ||
        (!diagnostic.empty() && result.reason.find(diagnostic) == std::string::npos))
        throw std::runtime_error(name + ": unexpected verification result at frame " +
                                 std::to_string(result.time) + ": " + result.reason);
}

void Equality() {
    for (unsigned width : {1, 2, 32, 80}) {
        Model m(width);
        auto a = m.Add(BTOR2_TAG_input, 4);
        auto b = m.Add(BTOR2_TAG_input, 4);
        m.Bad(m.Eq(a, b));
        WLSimulator sim(m.ir);
        WLTrace trace;
        trace.steps.resize(1);
        auto &arrays = trace.steps[0].arrayInputValues;
        arrays[a] = Array(4, 3);
        arrays[b] = Array(4, 3);
        Expect(sim, trace, Kind::Confirmed, "equal total defaults");
        arrays[b] = Array(4, 4);
        Expect(sim, trace, Kind::Invalid, "unequal defaults", "bad is false");
        arrays[b] = arrays[a];
        BitVector address = BitVector::Zero(width);
        address.SetBit(width - 1, true);
        arrays[b].entries.push_back({address, BV(4, 5)});
        Expect(sim, trace, Kind::Invalid, "exception mismatch");
        arrays[a].entries = arrays[b].entries;
        Expect(sim, trace, Kind::Confirmed, "same exception");
        arrays[b].defaultValue.reset();
        Expect(sim, trace, Kind::Incomplete, "partial array", "not total");
        arrays[b] = arrays[a];
        arrays[b].entries.push_back({address, BV(4, 6)});
        Expect(sim, trace, Kind::Invalid, "conflicting entries", "duplicate");
        arrays[b] = arrays[a];
        arrays[b].entries.push_back({BV(width + 1, 0), BV(4, 6)});
        Expect(sim, trace, Kind::Invalid, "wrong address width", "width");
        arrays[b] = arrays[a];
        arrays[b].defaultValue = BV(5, 3);
        Expect(sim, trace, Kind::Invalid, "wrong default width", "width");
        arrays.erase(b);
        Expect(sim, trace, Kind::Incomplete, "missing array input", "missing");
        arrays[b] = arrays[a];
        arrays[999999] = arrays[a];
        Expect(sim, trace, Kind::Invalid, "unknown input ID", "unknown");
        arrays.erase(999999);
        Expect(sim, trace, Kind::Confirmed, "reusable simulator after failures");
    }
    Model m(1);
    auto a = m.Add(BTOR2_TAG_input, 4), b = m.Add(BTOR2_TAG_input, 4);
    m.Bad(m.Eq(a, b));
    WLSimulator sim(m.ir);
    WLTrace trace;
    trace.steps.resize(1);
    auto &arrays = trace.steps[0].arrayInputValues;
    arrays[a] = Array(4, 0);
    arrays[a].entries.push_back({BV(1, 0), BV(4, 1)});
    arrays[b] = Array(4, 1);
    arrays[b].entries.push_back({BV(1, 1), BV(4, 0)});
    Expect(sim, trace, Kind::Confirmed, "different defaults but full union coverage");
    arrays[b].defaultValue.reset();
    arrays[b].entries.push_back({BV(1, 0), BV(4, 1)});
    Expect(sim, trace, Kind::Confirmed, "full domain without default");
    arrays[b].entries[0].value = BV(4, 1);
    Expect(sim, trace, Kind::Invalid, "full domain differing cell");
}

void CopyAndWrite() {
    Model m(80);
    auto u = m.Add(BTOR2_TAG_input, 4);
    auto address = m.Add(BTOR2_TAG_input, 2);
    auto data = m.Add(BTOR2_TAG_input, 3);
    auto choose = m.Add(BTOR2_TAG_input, 1);
    auto a = m.Add(BTOR2_TAG_state, 4), b = m.Add(BTOR2_TAG_state, 4);
    auto zero = m.Add(BTOR2_TAG_zero, 3);
    m.Add(BTOR2_TAG_init, 4, {a, u});
    m.Add(BTOR2_TAG_init, 4, {b, zero});
    auto write = m.Add(BTOR2_TAG_write, 4, {a, address, data});
    auto select = m.Add(BTOR2_TAG_ite, 4, {choose, write, b});
    m.Add(BTOR2_TAG_next, 4, {a, select});
    m.Add(BTOR2_TAG_next, 4, {b, a});
    m.Add(BTOR2_TAG_constraint, 0, {choose});
    auto different = m.Add(BTOR2_TAG_neq, 1, {a, b});
    auto read = m.Add(BTOR2_TAG_read, 3, {a, address});
    m.Bad(m.Add(BTOR2_TAG_and, 1, {different, m.Eq(read, data)}));
    WLSimulator sim(m.ir);
    BitVector addr = BitVector::Zero(80);
    addr.SetBit(79, true);
    WLTrace trace;
    trace.steps.resize(2);
    for (auto &step : trace.steps) {
        step.arrayInputValues[u] = Array(4, 0);
        step.inputValues[address] = addr;
        step.inputValues[data] = BV(4, 9);
        step.inputValues[choose] = BV(1, 1);
    }
    // Copies refer to the previous frame's array input, not its new value.
    trace.steps[1].arrayInputValues[u] = Array(4, 2);
    Expect(sim, trace, Kind::Confirmed, "load, write, synchronous copy");
    auto good = trace;
    trace.steps[0].arrayStateValues[a] = Array(4, 8);
    Expect(sim, trace, Kind::Invalid, "invalid array init", "init");
    trace = good;
    trace.steps[1].arrayStateValues[a] = Array(4, 0);
    Expect(sim, trace, Kind::Invalid, "invalid array successor", "transition");
    trace = good;
    trace.steps[1].arrayStateValues[b] = Array(4, 2);
    Expect(sim, trace, Kind::Invalid, "copy must use old input", "transition");
    trace = good;
    trace.steps[1].inputValues[choose] = BV(1, 0);
    Expect(sim, trace, Kind::Invalid, "last frame constraint", "constraint");
    trace = good;
    trace.steps[0].inputValues[choose] = BV(1, 0);
    Expect(sim, trace, Kind::Invalid, "prefix constraint", "constraint");
    trace = good;
    trace.steps[0].inputValues.erase(data);
    Expect(sim, trace, Kind::Incomplete, "missing scalar input", "missing");
    trace = good;
    trace.steps[0].inputValues[data] = BV(8, 9);
    Expect(sim, trace, Kind::Invalid, "wrong scalar width", "width");
    trace = good;
    trace.steps[0].inputValues[u] = BV(4, 0);
    Expect(sim, trace, Kind::Invalid, "wrong port sort", "interface");
}

void SharedSuccessors() {
    Model m;
    auto a = m.Add(BTOR2_TAG_state, 4), b = m.Add(BTOR2_TAG_state, 4);
    auto snapshot = m.Add(BTOR2_TAG_state, 4), old = m.Add(BTOR2_TAG_state, 3);
    auto index = m.Add(BTOR2_TAG_input, 2), data = m.Add(BTOR2_TAG_input, 3);
    auto fork = m.Add(BTOR2_TAG_input, 1);
    auto zero = m.Add(BTOR2_TAG_zero, 3), one = m.Add(BTOR2_TAG_one, 3);
    m.Add(BTOR2_TAG_init, 4, {b, zero});
    m.Add(BTOR2_TAG_init, 4, {snapshot, zero});
    m.Add(BTOR2_TAG_init, 3, {old, zero});

    // During the fork the successors need two versions of a shared write
    // prefix and the untouched root. Other steps update a alone.
    auto prefix = m.Add(BTOR2_TAG_write, 4, {a, index, zero});
    auto update = m.Add(BTOR2_TAG_write, 4, {prefix, index, data});
    auto adjacent = m.Add(BTOR2_TAG_inc, 2, {index});
    auto branch = m.Add(BTOR2_TAG_write, 4, {prefix, adjacent, one});
    m.Add(BTOR2_TAG_next, 4, {a, update});
    m.Add(BTOR2_TAG_next, 4, {b, m.Add(BTOR2_TAG_ite, 4, {fork, branch, b})});
    m.Add(BTOR2_TAG_next, 4, {snapshot, m.Add(BTOR2_TAG_ite, 4, {fork, a, snapshot})});
    m.Add(BTOR2_TAG_next, 3, {old, m.Add(BTOR2_TAG_read, 3, {a, index})});
    m.Bad(m.Add(BTOR2_TAG_neq, 1, {a, b}));

    WLSimulator sim(m.ir);
    WLTrace trace;
    trace.steps.resize(5);
    auto &initial = trace.steps.front().arrayStateValues[a];
    initial = Array(4, 3);
    initial.entries.push_back({BV(2, 3), BV(4, 7)});
    for (unsigned t = 0; t < 5; ++t) {
        auto &step = trace.steps[t];
        step.inputValues[index] = BV(2, t % 4);
        step.inputValues[data] = BV(4, 8 + t);
        step.inputValues[fork] = BV(1, t == 1);
        if (t) step.stateValues[old] = BV(4, t == 4 ? 7 : 3);
    }
    auto &final = trace.steps.back().arrayStateValues;
    final[a] = Array(4, 3);
    for (unsigned i = 0; i < 4; ++i)
        final[a].entries.push_back({BV(2, i), BV(4, 8 + i)});
    final[b] = Array(4, 3);
    final[b].entries = {{BV(2, 0), BV(4, 8)}, {BV(2, 1), BV(4, 0)},
                        {BV(2, 2), BV(4, 1)}, {BV(2, 3), BV(4, 7)}};
    final[snapshot] = Array(4, 3);
    final[snapshot].entries = {{BV(2, 0), BV(4, 8)}, {BV(2, 3), BV(4, 7)}};
    Expect(sim, trace, Kind::Confirmed, "simultaneous reads, writes and retained sparse roots");

    WLSimulator::SimulationOptions options;
    options.onFrame = [&](size_t t, const WLSimulator::Frame &frame) {
        const auto address = BV(2, t % 4);
        const auto before = frame.ReadArray(a, address);
        Check(frame.FindArrayDifference(a, update) == address, "write changes just one cell");
        Check(frame.ReadArray(prefix, address).IsZero(), "cached write prefix remains intact");
        Check(frame.ReadArray(a, address) == before, "query does not consume a cached root");
    };
    sim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options);
    final[snapshot].entries.push_back({BV(2, 1), BV(4, 9)});
    Expect(sim, trace, Kind::Invalid, "retained snapshot rejects later write", "transition");
}

void FreeStatesAndInitialization() {
    Model m;
    auto zero = m.Add(BTOR2_TAG_zero, 3);
    auto a = m.Add(BTOR2_TAG_state, 4), z = m.Add(BTOR2_TAG_state, 4);
    m.Add(BTOR2_TAG_init, 4, {a, zero});
    m.Add(BTOR2_TAG_init, 4, {z, zero});
    m.Add(BTOR2_TAG_next, 4, {z, z});
    m.Bad(m.Add(BTOR2_TAG_neq, 1, {a, z}));
    WLSimulator sim(m.ir);
    WLTrace trace;
    trace.steps.resize(2);
    trace.steps[1].arrayStateValues[a] = Array(4, 1);
    Expect(sim, trace, Kind::Confirmed, "missing next is fresh, not hold");
    trace.steps[1].arrayStateValues.erase(a);
    Expect(sim, trace, Kind::Incomplete, "free successor needs choice", "missing");
    trace.steps.clear();
    Expect(sim, trace, Kind::Incomplete, "empty trace", "empty");

    Model dependent;
    auto x = dependent.Add(BTOR2_TAG_state, 4);
    auto y = dependent.Add(BTOR2_TAG_state, 4);
    auto one = dependent.Add(BTOR2_TAG_one, 3);
    dependent.Add(BTOR2_TAG_init, 4, {x, y});
    dependent.Add(BTOR2_TAG_init, 4, {y, one});
    dependent.Bad(dependent.Eq(x, y));
    WLSimulator initSim(dependent.ir);
    trace.steps.resize(1);
    Expect(initSim, trace, Kind::Confirmed, "dependent init is not declaration-order evaluation");
    // Even a supplied state satisfying bad must agree with initialization.
    trace.steps[0].arrayStateValues[x] = Array(4, 0);
    trace.steps[0].arrayStateValues[y] = Array(4, 0);
    Expect(initSim, trace, Kind::Invalid, "bad alone does not validate init", "init");

    Model cyclic;
    auto c = cyclic.Add(BTOR2_TAG_state, 4);
    cyclic.Add(BTOR2_TAG_init, 4, {c, c});
    cyclic.Bad(cyclic.Eq(c, c));
    WLSimulator cycleSim(cyclic.ir);
    trace = {};
    trace.steps.resize(1);
    Expect(cycleSim, trace, Kind::Incomplete, "cyclic initializer needs candidate", "cyclic");
    trace.steps[0].arrayStateValues[c] = Array(4, 5);
    Expect(cycleSim, trace, Kind::Confirmed, "check supplied cyclic init candidate");
}

void ScalarAndRelational() {
    Model m;
    auto state = m.Add(BTOR2_TAG_state, 3);
    auto free = m.Add(BTOR2_TAG_state, 3);
    auto zero = m.Add(BTOR2_TAG_zero, 3);
    auto one = m.Add(BTOR2_TAG_one, 3);
    m.Add(BTOR2_TAG_init, 3, {state, zero});
    m.Add(BTOR2_TAG_next, 3, {state, m.Add(BTOR2_TAG_add, 3, {state, one})});
    m.Bad(m.Eq(state, free));
    WLSimulator sim(m.ir);
    WLTrace trace;
    trace.steps.resize(2);
    trace.steps[0].stateValues[free] = BV(4, 0);
    trace.steps[1].stateValues[free] = BV(4, 1);
    Expect(sim, trace, Kind::Confirmed, "scalar recomputation");
    trace.steps[1].stateValues[state] = BV(4, 2);
    Expect(sim, trace, Kind::Invalid, "scalar next mismatch", "transition");
    trace.steps[1].stateValues.erase(state);
    trace.steps[0].stateValues[state] = BV(4, 2);
    Expect(sim, trace, Kind::Invalid, "scalar init mismatch", "init");
    trace.steps[0].stateValues.erase(state);
    trace.steps[1].stateValues[free] = BV(4, 2);
    Expect(sim, trace, Kind::Invalid, "earlier bad does not satisfy final bad", "final frame");

    Model relational;
    auto a = relational.Add(BTOR2_TAG_state, 4);
    auto u = relational.Add(BTOR2_TAG_input, 4);
    auto idx = relational.Add(BTOR2_TAG_zero, 2);
    auto val = relational.Add(BTOR2_TAG_one, 3);
    auto store = relational.Add(BTOR2_TAG_write, 4, {a, idx, val});
    auto eq = relational.Eq(u, store);
    relational.Add(BTOR2_TAG_constraint, 0, {eq});
    relational.Add(BTOR2_TAG_next, 4, {a, u});
    relational.Bad(relational.Eq(relational.Add(BTOR2_TAG_read, 3, {a, idx}), val));
    WLSimulator relSim(relational.ir);
    trace = {};
    trace.steps.resize(2);
    trace.steps[0].arrayStateValues[a] = Array(4, 0);
    for (auto &step : trace.steps) {
        step.arrayInputValues[u] = Array(4, 0);
        step.arrayInputValues[u].entries.push_back({BV(2, 0), BV(4, 1)});
    }
    Expect(relSim, trace, Kind::Confirmed, "relational array next");
    trace.steps[0].arrayInputValues[u].entries.clear();
    Expect(relSim, trace, Kind::Invalid, "check actual equality constraint", "constraint");
}

void UnsupportedAndReuse() {
    Model nested;
    nested.ir.AddSort({5, BTOR2_TAG_SORT_array, 0, 2, 4});
    nested.Add(BTOR2_TAG_input, 5);
    nested.Bad(nested.Add(BTOR2_TAG_one, 1));
    WLSimulator nestedSim(nested.ir);
    WLTrace trace;
    trace.steps.resize(1);
    Expect(nestedSim, trace, Kind::Unsupported, "nested arrays rejected", "non-flat");
    bool unsupported = false;
    try {
        nestedSim.Simulate(trace, {});
    } catch (const std::runtime_error &e) {
        const std::string reason(e.what());
        unsupported = reason.find("frame 0 node 0") != std::string::npos &&
                      reason.find("non-flat") != std::string::npos;
    }
    Check(unsupported, "Simulate wraps a cached static validation failure");
    Expect(nestedSim, trace, Kind::Unsupported, "Verify preserves error classification after Simulate");

    Model multiBad;
    auto one = multiBad.Add(BTOR2_TAG_one, 1);
    multiBad.Bad(one);
    multiBad.Bad(one);
    WLSimulator multiSim(multiBad.ir);
    Expect(multiSim, trace, Kind::Unsupported, "multiple bad rejected", "exactly one");

    Model malformed;
    malformed.Bad(9999);
    WLSimulator malformedSim(malformed.ir);
    Expect(malformedSim, trace, Kind::InternalError, "broken IR contract diagnosed internally");

    Model invalidInit;
    auto input = invalidInit.Add(BTOR2_TAG_input, 3);
    auto zero = invalidInit.Add(BTOR2_TAG_zero, 3);
    invalidInit.Add(BTOR2_TAG_init, 3, {input, zero});
    invalidInit.Bad(invalidInit.Add(BTOR2_TAG_one, 1));
    WLSimulator invalidSim(invalidInit.ir);
    Expect(invalidSim, trace, Kind::InternalError, "initializer of non-state is malformed", "state");

    for (bool uniform : {false, true}) {
        Model m;
        auto a = m.Add(BTOR2_TAG_state, 4);
        auto zero = m.Add(BTOR2_TAG_zero, 3);
        auto address = m.Add(BTOR2_TAG_zero, 2);
        if (uniform) m.Add(BTOR2_TAG_init, 4, {a, zero});
        m.Add(BTOR2_TAG_next, 4, {a, a});
        auto read = m.Add(BTOR2_TAG_read, 3, {a, address});
        m.Bad(m.Eq(read, zero));
        WLTrace candidate;
        candidate.steps.resize(1);
        candidate.steps[0].arrayStateValues[a].defaultValue = BV(4, 0);
        WLSimulator sim(m.ir);
        for (unsigned repeat = 0; repeat < 2; ++repeat) {
            Expect(sim, candidate, Kind::Confirmed, "concrete verifier reuse");
            auto invalid = candidate;
            invalid.steps[0].arrayStateValues[a].defaultValue = BV(4, 1);
            Expect(sim, invalid, Kind::Invalid, "failed verification cleanup");
        }
        Expect(sim, candidate, Kind::Confirmed, "reuse after failed verification");
    }
}

void PortCache() {
    Model m(80, 4);
    const auto x = m.Add(BTOR2_TAG_input, 3);
    const auto u = m.Add(BTOR2_TAG_input, 4);
    const auto a = m.Add(BTOR2_TAG_state, 4);
    const auto b = m.Add(BTOR2_TAG_state, 4);
    const auto zero = m.Add(BTOR2_TAG_zero, 3);
    const auto index = m.Add(BTOR2_TAG_ones, 2);
    const auto read = m.Add(BTOR2_TAG_read, 3, {a, index});
    m.Add(BTOR2_TAG_init, 4, {a, zero});
    m.Add(BTOR2_TAG_init, 4, {b, a});
    m.Add(BTOR2_TAG_next, 4, {b, a});
    m.Bad(m.Add(BTOR2_TAG_neq, 1, {a, b}));
    WLSimulator sim(m.ir);
    WLTrace trace;
    trace.steps.resize(3);
    for (auto &s : trace.steps) {
        s.inputValues[x] = BV(4, 0);
        s.arrayInputValues[u] = Array(4, 0);
    }
    trace.steps[1].arrayStateValues[a] = Array(4, 4);
    trace.steps[2].arrayStateValues[a] = Array(4, 5);
    trace.steps[2].arrayStateValues[b] = Array(4, 4);
    auto &entries = trace.steps[1].arrayStateValues[a].entries;
    entries = {{BitVector::Ones(80), BV(4, 4)}, {BitVector::Ones(80), BV(4, 4)}};
    Expect(sim, trace, Kind::Confirmed, "consistent duplicate sparse root entries");
    const auto run = sim.Simulate(trace, {read});
    for (unsigned t = 0; t < 3; ++t)
        Check(run.observations[t].at(read) == BV(4, t ? t + 3 : 0), "free values are frame-local");

    auto broken = trace;
    broken.steps[1].arrayInputValues.clear();
    Expect(sim, broken, Kind::Incomplete, "missing unused input is still rejected", "missing");
    broken = trace;
    broken.steps[1].inputValues[x] = {};
    Expect(sim, broken, Kind::Invalid, "empty bit vector is malformed", "width");
    broken = trace;
    broken.steps[1].arrayInputValues[u].defaultValue = BitVector{};
    Expect(sim, broken, Kind::Invalid, "empty array default is malformed", "width");
    broken = trace;
    broken.steps[1].arrayStateValues[a].entries[0].index = {};
    Expect(sim, broken, Kind::Invalid, "empty array index is malformed", "width");
    broken = trace;
    broken.steps[1].arrayStateValues[a].entries[0].value = {};
    Expect(sim, broken, Kind::Invalid, "empty array entry is malformed", "width");
    broken = trace;
    broken.steps[2].stateValues[std::numeric_limits<int64_t>::min()] = BV(4, 0);
    Expect(sim, broken, Kind::Invalid, "nonpositive interface IDs rejected before lookup", "interface");

    WLSimulator::SimulationOptions options;
    options.overrides.resize(2);
    options.overrides[1][x] = BV(4, 7);
    for (bool missing : {true, false}) {
        broken = trace;
        if (missing) broken.steps[1].inputValues.clear();
        else broken.steps[1].inputValues[x] = BV(3, 1);
        bool rejected = false;
        try {
            sim.Simulate(broken, {x}, WLSimulator::MissingChoices::Reject, options);
        } catch (const std::exception &e) {
            rejected = std::string(e.what()).find("frame 1") != std::string::npos;
        }
        Check(rejected, "overrides cannot bypass port validation");
        if (missing) {
            const auto filled = sim.Simulate(broken, {x}, WLSimulator::MissingChoices::Zero, options);
            Check(filled.observations[1].at(x) == BV(4, 7), "override follows zero completion");
        }
    }
    Expect(sim, trace, Kind::Confirmed, "reuse after malformed port or override");
    Check(sim.Simulate(trace, {read}).observations == run.observations,
          "fresh execution after exceptions and replacements");
}

void CompleteCoi() {
    Model source(80, 4);
    auto zero = source.Add(BTOR2_TAG_zero, 3);
    auto retained = source.Add(BTOR2_TAG_input, 3);
    auto dropped = source.Add(BTOR2_TAG_input, 4);
    auto free = source.Add(BTOR2_TAG_state, 4);
    auto onlyFirst = source.Add(BTOR2_TAG_state, 3);
    auto afterFirst = source.Add(BTOR2_TAG_state, 4);
    auto derived = source.Add(BTOR2_TAG_state, 3);
    source.Add(BTOR2_TAG_init, 4, {afterFirst, zero});
    source.Add(BTOR2_TAG_init, 3, {derived, zero});
    source.Add(BTOR2_TAG_next, 3, {derived, derived});
    source.Add(BTOR2_TAG_next, 3, {onlyFirst, onlyFirst});
    source.Bad(source.Eq(retained, zero));
    Model property(80, 4);
    property.ir.AddNode(source.ir.Node(retained));
    WLTrace trace;
    WLSimulator::CompleteCoiChoices(source.ir, property.ir, trace);
    Check(trace.steps.empty(), "COI preserves empty trace");
    trace.steps.resize(3);
    WLSimulator::CompleteCoiChoices(source.ir, property.ir, trace);
    for (size_t t = 0; t < trace.steps.size(); ++t) {
        auto &step = trace.steps[t];
        Check(step.inputValues.empty(), "COI leaves retained port untouched");
        Check(step.arrayInputValues.at(dropped).defaultValue->IsZero(), "COI restores array inputs");
        Check(step.arrayStateValues.count(free) && step.arrayStateValues.count(afterFirst) == bool(t),
              "COI restores only free choices of array states");
        Check(!step.stateValues.count(derived) && step.stateValues.count(onlyFirst) == !t,
              "COI restores only free choices of scalar states");
        step.inputValues[retained] = BV(4, 0);
    }
    WLSimulator simulator(source.ir);
    Expect(simulator, trace, Kind::Confirmed, "COI completion is a valid source trace");
}
void ExecutionAndObservations() {
    auto check=[](bool ok,const std::string &reason){++checks;if(!ok)throw std::runtime_error(reason);};
    Model m(80,4);
    auto input=m.Add(BTOR2_TAG_input,3), state=m.Add(BTOR2_TAG_state,3), free=m.Add(BTOR2_TAG_state,3);
    auto zero=m.Add(BTOR2_TAG_zero,3), one=m.Add(BTOR2_TAG_one,3);
    m.Add(BTOR2_TAG_init,3,{state,one});m.Add(BTOR2_TAG_next,3,{state,input});
    auto expression=m.Add(BTOR2_TAG_add,3,{state,free});
    m.Add(BTOR2_TAG_constraint,0,{m.Eq(input,zero)});m.Bad(m.Eq(expression,one));
    WLTrace choices;choices.steps.resize(3);
    choices.steps[0].inputValues[input]=BV(4,2);
    choices.steps[1].stateValues[free]=BV(4,3);
    WLSimulator sim(m.ir);
    auto execute=[&]{return sim.Simulate(choices,{state,expression,-expression},WLSimulator::MissingChoices::Zero);};
    auto run=execute();
    check(run.observations[0].at(state)==BV(4,1),"initialized state computed");
    check(run.observations[1].at(expression)==BV(4,5),"successor and per-frame free choice computed");
    check(run.observations[2].at(state).IsZero(),"zero policy fills only missing inputs");
    check(run.observations[1].at(-expression)==BV(4,10),"signed expression observation");
    check(run.observations[0].size()==3,"only requested expressions retained");
    check(!run.constraintsHold[0]&&run.constraintsHold[1]&&run.bad[0]&&!run.bad[1],"simulation reports properties without forcing bad");
    check(choices.steps[1].inputValues.empty(),"zero completion does not mutate caller choices");
    auto again=execute();check(again.observations[1]==run.observations[1],"repeat execution fixes choices and clears caches");
    bool rejected=false;try{sim.Simulate(choices,{state});}catch(const std::exception &){rejected=true;}
    check(rejected,"strict execution diagnoses missing choices");
    choices.steps[1].stateValues[state]=BV(4,9);
    rejected=false;try{execute();}catch(const std::exception &){rejected=true;}
    check(rejected,"reported derived state must agree with next");
    choices.steps[1].stateValues.erase(state);check(execute().bad==run.bad,"reusable after failed simulation");

    Model array(80,4);auto a=array.Add(BTOR2_TAG_input,4),idx=array.Add(BTOR2_TAG_input,2);
    auto read=array.Add(BTOR2_TAG_read,3,{a,idx});array.Bad(array.Eq(read,read));
    WLTrace sparse;sparse.steps.resize(2);
    auto address=BitVector::Ones(80);
    sparse.steps[0].inputValues[idx]=address;
    sparse.steps[0].arrayInputValues[a].entries.push_back({address,BV(4,7)});
    WLSimulator arrays(array.ir);
    auto values=arrays.Simulate(sparse,{read},WLSimulator::MissingChoices::Zero);
    check(values.observations[0].at(read)==BV(4,7),"sparse array entries preserved with zero background");
    check(values.observations[1].at(read).IsZero(),"missing next-frame array input is a fresh zero choice");
    check(!sparse.steps[0].arrayInputValues[a].defaultValue,"array completion policy is local to execution");
}

void ScalarOverrides() {
    Model m;
    const auto array = m.Add(BTOR2_TAG_input, 4);
    const auto address = m.Add(BTOR2_TAG_input, 2);
    const auto state = m.Add(BTOR2_TAG_state, 3);
    const auto zero = m.Add(BTOR2_TAG_zero, 3);
    const auto one = m.Add(BTOR2_TAG_one, 3);
    const auto read = m.Add(BTOR2_TAG_read, 3, {array, address});
    const auto successor = m.Add(BTOR2_TAG_add, 3, {read, one});
    const auto init = m.Add(BTOR2_TAG_init, 3, {state, zero});
    const auto next = m.Add(BTOR2_TAG_next, 3, {state, successor});
    const auto bad = m.Eq(state, one);
    m.Bad(bad);
    WLTrace trace;
    trace.steps.resize(2);
    for (auto &step : trace.steps) {
        step.arrayInputValues[array] = Array(4, 0);
        step.arrayInputValues[array].entries.push_back({BV(2, 1), BV(4, 2)});
        step.inputValues[address] = BV(2, 0);
    }
    WLSimulator sim(m.ir);
    Expect(sim, trace, Kind::Confirmed, "baseline before injected simulation");
    WLSimulator::SimulationOptions options;
    options.overrides.resize(1);
    options.overrides[0].emplace(read, BV(4, 3));
    unsigned frames = 0;
    options.onFrame = [&](size_t time, const WLSimulator::Frame &frame) {
        Check(time == frames++, "frame callback executes in time order");
        Check(frame.Scalar(state) == BV(4, time ? 4 : 0),
              "frame view sees state recomputed from replacement");
        Check(frame.Scalar(read) == BV(4, time ? 0 : 3),
              "scalar queries see frame-local replacement");
        Check(frame.Scalar(-read) == BV(4, time ? 15 : 12),
              "signed scalar query inverts replacement");
        Check(frame.ReadArray(array, BV(2, 0)).IsZero(),
              "read-result replacement does not modify actual array");
    };
    auto result = sim.Simulate(trace, {state, read, successor},
                              WLSimulator::MissingChoices::Reject, options);
    Check(frames == 2 && !result.bad.back(), "replacement propagates to next state and bad");
    Check(result.observations[0].at(successor) == BV(4, 4),
          "replacement recomputes dependent combinational expression");
    Expect(sim, trace, Kind::Confirmed, "Verify never inherits simulation replacements");
    Check(frames == 2, "Verify never calls simulation callbacks");

    options.onFrame = {};
    options.overrides[0].clear();
    options.overrides[0].emplace(address, BV(2, 1));
    result = sim.Simulate(trace, {state}, WLSimulator::MissingChoices::Reject, options);
    Check(result.observations[1].at(state) == BV(4, 3),
          "input replacement changes subsequent read address and state");
    Check(trace.steps[0].inputValues.at(address).IsZero(),
          "input replacement leaves caller choices unchanged");

    const auto rejects = [&](const WLSimulator::SimulationOptions &invalid,
                             const std::string &reason) {
        bool rejected = false;
        try { sim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, invalid); }
        catch (const std::exception &) { rejected = true; }
        Check(rejected, reason);
    };
    trace.steps[1].stateValues[state] = BV(4, 1);
    rejects(options, "supplied derived state is checked, not treated as a free choice");
    trace.steps[1].stateValues.erase(state);
    result = sim.Simulate(trace, {state}, WLSimulator::MissingChoices::Reject, options);
    Check(result.observations[1].at(state) == BV(4, 3),
          "caller can remove stale derived state before a correction trial");
    for (const auto id : {state, array, init, next, -read, int64_t{999999}}) {
        options.overrides[0].clear();
        options.overrides[0].emplace(id, BV(4, 0));
        rejects(options, "invalid replacement node rejected before execution");
    }
    options.overrides[0].clear();
    options.overrides[0].emplace(read, BV(5, 0));
    rejects(options, "replacement width checked");
    options.overrides.clear();
    options.overrides.resize(3);
    rejects(options, "replacement beyond trace endpoint rejected");
    options.overrides.clear();
    options.onFrame = [](size_t, const WLSimulator::Frame &) {
        throw std::runtime_error("callback failure");
    };
    rejects(options, "callback failure propagates instead of eliminating counterexample");
    Expect(sim, trace, Kind::Confirmed, "Verify stays clean after override/callback failure");

    options = {};
    options.overrides.resize(2);
    options.overrides[1].emplace(bad, BV(1, 0));
    Check(!sim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options).bad.back(),
          "boolean comparison replacement is supported");
    Expect(sim, trace, Kind::Confirmed, "comparison replacement also remains local to simulation");
}

void ArrayQueries() {
    // Exhaust all 4-cell Boolean arrays under either sparse default. This also
    // exercises different defaults whose explicit union covers the whole domain.
    Model small(2, 1);
    const auto a = small.Add(BTOR2_TAG_input, 4);
    const auto b = small.Add(BTOR2_TAG_input, 4);
    const auto equal = small.Eq(a, b);
    small.Bad(equal);
    WLSimulator sim(small.ir);
    for (unsigned lhs = 0; lhs < 16; ++lhs) {
        for (unsigned rhs = 0; rhs < 16; ++rhs) {
            for (unsigned defaults = 0; defaults < 4; ++defaults) {
                WLTrace trace;
                trace.steps.resize(1);
                auto &arrays = trace.steps[0].arrayInputValues;
                arrays[a] = Array(1, defaults & 1);
                arrays[b] = Array(1, (defaults >> 1) & 1);
                for (unsigned address = 0; address < 4; ++address) {
                    const unsigned lv = (lhs >> address) & 1;
                    const unsigned rv = (rhs >> address) & 1;
                    if (lv != (defaults & 1))
                        arrays[a].entries.push_back({BV(2, address), BV(1, lv)});
                    if (rv != ((defaults >> 1) & 1))
                        arrays[b].entries.push_back({BV(2, address), BV(1, rv)});
                }
                WLSimulator::SimulationOptions options;
                options.onFrame = [&](size_t, const WLSimulator::Frame &frame) {
                    auto witness = frame.FindArrayDifference(a, b);
                    Check(bool(witness) == (lhs != rhs), "difference query agrees with total array values");
                    Check(frame.Scalar(equal).IsOne() == (lhs == rhs),
                          "difference and equality use consistent array semantics");
                    if (witness) {
                        unsigned first = 0;
                        while (((lhs ^ rhs) & (1u << first)) == 0) ++first;
                        Check(*witness == BV(2, first), "difference query returns smallest address");
                        Check(frame.ReadArray(a, *witness) != frame.ReadArray(b, *witness),
                              "reported witness actually separates array values");
                    }
                };
                sim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options);
            }
        }
    }

    Model wide(80, 4);
    const auto x = wide.Add(BTOR2_TAG_input, 4), y = wide.Add(BTOR2_TAG_input, 4);
    const auto address = wide.Add(BTOR2_TAG_input, 2), data = wide.Add(BTOR2_TAG_one, 3);
    const auto write = wide.Add(BTOR2_TAG_write, 4, {x, address, data});
    wide.Bad(wide.Eq(x, y));
    WLSimulator wideSim(wide.ir);
    WLTrace trace;
    trace.steps.resize(1);
    auto &arrays = trace.steps[0].arrayInputValues;
    arrays[x] = Array(4, 0);
    arrays[y] = Array(4, 0);
    auto high = BV(80, 0);
    high.SetBit(79, true);
    trace.steps[0].inputValues[address] = high;
    WLSimulator::SimulationOptions options;
    options.onFrame = [&](size_t, const WLSimulator::Frame &frame) {
        Check(frame.FindArrayDifference(write, y) == high, "wide difference keeps high address bits");
        Check(frame.ReadArray(write, high) == BV(4, 1), "array queries evaluate derived writes");
        Check(frame.ReadArray(x, high).IsZero(), "derived write does not mutate source array");
    };
    wideSim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options);
    arrays[x].entries = {{BV(80, 0), BV(4, 1)}, {BV(80, 1), BV(4, 2)}};
    arrays[y] = Array(4, 1);
    arrays[y].entries = {{BV(80, 1), BV(4, 2)}, {high, BV(4, 0)}};
    options.onFrame = [&](size_t, const WLSimulator::Frame &frame) {
        Check(frame.FindArrayDifference(x, y) == BV(80, 2),
              "wide default mismatch finds smallest missing address without enumeration");
    };
    wideSim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options);
    for (unsigned query = 0; query < 3; ++query) {
        options.onFrame = [&](size_t, const WLSimulator::Frame &frame) {
            if (query == 0) frame.Scalar(x);
            else if (query == 1) frame.ReadArray(x, BV(79, 0));
            else frame.FindArrayDifference(x, data);
        };
        bool rejected = false;
        try { wideSim.Simulate(trace, {}, WLSimulator::MissingChoices::Reject, options); }
        catch (const std::exception &) { rejected = true; }
        Check(rejected, "frame queries reject incompatible sorts or widths");
    }
}
} // namespace

int main() {
    try {
        ExecutionAndObservations();
        ScalarOverrides();
        ArrayQueries();
        Equality();
        CopyAndWrite();
        SharedSuccessors();
        FreeStatesAndInitialization();
        ScalarAndRelational();
        UnsupportedAndReuse();
        PortCache();
        CompleteCoi();
        std::cout << "PASS " << checks << " concrete simulator checks (no SAT/SMT or btorsim executable)\n";
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
