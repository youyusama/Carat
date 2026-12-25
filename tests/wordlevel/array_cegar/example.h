#pragma once
#include "array_cegar/ReadReplay.h"
#include "array_cegar/Replay.h"

#include <algorithm>
#include <cstddef>
#include <initializer_list>
#include <set>
#include <stdexcept>
#include <string>

using namespace car;
using namespace car::arrays;

namespace {

void Check(bool holds, const std::string &message) {
    if (!holds) throw std::runtime_error(message);
}

BitVector BV(unsigned w, unsigned v) { return BitVector::FromUInt64(w, v); }
BitVector Bit(bool v) { return BV(1, v); }

// Assemble internal IR directly so front-end simplification cannot remove
// the array terms whose rewrites the tests exercise.
struct Model {
    Btor2IR ir;
    Id bit, index, array, zero, one;

    explicit Model(unsigned width) {
        bit = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 1});
        index = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, width});
        array = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_array, 0, index, bit});
        zero = Add(BTOR2_TAG_zero, bit);
        one = Add(BTOR2_TAG_one, bit);
    }
    Id Add(Btor2Tag tag, Id sort, std::initializer_list<Id> args = {}) {
        Btor2IRNode n;
        n.id = ir.FreshId();
        n.tag = tag;
        n.sortId = sort;
        n.nargs = args.size();
        std::copy(args.begin(), args.end(), n.args.begin());
        ir.AddNode(n);
        return n.id;
    }
    Id State(Id sort, Id init = 0) {
        Id x = Add(BTOR2_TAG_state, sort);
        if (init) Add(BTOR2_TAG_init, sort, {x, init});
        return x;
    }
    Id Input(Id sort) { return Add(BTOR2_TAG_input, sort); }
    Id Write(Id a, Id i, Id v) { return Add(BTOR2_TAG_write, array, {a, i, v}); }
    Id ReadBit(Id a, Id i) { return Add(BTOR2_TAG_read, bit, {a, i}); }
    Id Eq(Id a, Id b) { return Add(BTOR2_TAG_eq, bit, {a, b}); }
    void Next(Id a, Id rhs) { Add(BTOR2_TAG_next, ir.Node(a).sortId, {a, rhs}); }
    void Bad(Id b) { Add(BTOR2_TAG_bad, 0, {b}); }
};

using Build = ArrayAbstraction::BuildResult;

WLTrace Choices(const Build &build, size_t length) {
    WLTrace trace;
    trace.steps.resize(length);
    std::set<Id> initialized;
    for (const auto &node : build.IR().Nodes())
        if (node.tag == BTOR2_TAG_init) initialized.insert(node.args[0]);
    for (const auto &node : build.IR().Nodes()) {
        if (node.tag != BTOR2_TAG_state && node.tag != BTOR2_TAG_input) continue;
        const unsigned w = build.IR().Sort(node.sortId).width;
        if (node.tag == BTOR2_TAG_input)
            for (auto &step : trace.steps) step.inputValues[node.id] = BitVector::Zero(w);
        else if (!initialized.count(node.id))
            trace.steps[0].stateValues[node.id] = BitVector::Zero(w);
    }
    return trace;
}

// Later comparison choices are made via the previous frame's input.
void SetPair(WLTrace &trace, const PairBinding &p, size_t t, bool value, unsigned witness = 0) {
    if (t)
        trace.steps[t - 1].inputValues[p.nextInput] = Bit(value);
    else if (p.initial.kind == Initial::Kind::Free)
        trace.steps[0].stateValues[p.equal] = Bit(value);
    auto &inputs = trace.steps[t].inputValues;
    inputs.at(p.omega) = BV(inputs.at(p.omega).Width(), witness);
    inputs.at(p.left.miss) = Bit(!value);
    inputs.at(p.right.miss) = Bit(false);
}

Replay Diagnose(ArrayAbstraction &model, const Build &build, const WLTrace &trace) {
    Replay replay{model, build, {}, {}, {}};
    ReadReplay diagnostic(replay, trace);
    Check(!diagnostic.ReplayConcrete(), "expected spurious trace");
    Check(diagnostic.SimulateAbstract(), "invalid test abstraction");
    Check(diagnostic.Repair(), "read corrections invalidated the test endpoint");
    auto full = model.AnalyzeCounterexample(build, trace);
    Check(full.kind == AnalysisResult::Kind::Refined && full.comparisonCorrections && full.retained,
          "comparison refinement failed " + full.reason);
    return replay;
}

} // namespace
