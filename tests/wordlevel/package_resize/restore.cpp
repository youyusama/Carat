#include "Log.h"
#include "model/PackageResize.h"
#include "model/WLModel.h"
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
using namespace car;

static int checks = 0;
static void check(bool ok) {
    if (!ok) throw std::runtime_error("failed assertion " + std::to_string(checks + 1));
    ++checks;
}
static const Btor2IRNode &named(const Btor2IR &ir, std::string symbol) {
    for (const auto &n : ir.Nodes())
        if (n.symbol == symbol) return n;
    throw std::runtime_error("missing " + symbol);
}
static void restoreSplit(const Btor2IR &ir) {
    PackageResize pass(ir);
    auto p = named(ir, "p").id;
    auto hi = named(pass.IR(), "p.seg.4.7").id, lo = named(pass.IR(), "p.seg.0.3").id;
    std::set<std::string> seen;
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 2; b++) {
            WLTrace t;
            t.steps.resize(1);
            t.steps[0].stateValues[hi] = BitVector::FromUInt64(2, a);
            t.steps[0].stateValues[lo] = BitVector::FromUInt64(1, b);
            auto lifted = pass.RestoreTrace(t);
            check(lifted.steps[0].stateValues.size() == 1);
            auto value = lifted.steps[0].stateValues.at(p);
            check(value == BitVector::FromUInt64(8, ((a == 3 ? 15 : a) << 4) | (b ? 15 : 0)));
            check(seen.insert(value.ToBinary()).second);
        }
    WLTrace partial;
    partial.steps.resize(1);
    partial.steps[0].stateValues[hi] = BitVector::Zero(2);
    bool rejected = false;
    try {
        pass.RestoreTrace(partial);
    } catch (const std::runtime_error &) {
        rejected = true;
    }
    check(rejected);
}
static void restoreWords(const Btor2IR &ir, bool freeNext) {
    PackageResize pass(ir);
    auto symbol = freeNext ? "p" : "x";
    auto oldId = named(ir, symbol).id;
    auto id = named(pass.IR(), std::string(symbol) + ".seg.0.31").id;
    unsigned w = freeNext ? 2 : 3;
    unsigned n = 1u << w;
    WLTrace t;
    t.steps.resize(n);
    for (unsigned i = 0; i < n; i++)
        (freeNext ? t.steps[i].stateValues : t.steps[i].inputValues)[id] = BitVector::FromUInt64(w, i);
    auto restored = pass.RestoreTrace(t);
    std::set<std::string> seen;
    for (unsigned i = 0; i < n; i++) {
        auto &step = restored.steps.at(i);
        auto &values = freeNext ? step.stateValues : step.inputValues;
        check(values.size() == 1);
        auto v = values.at(oldId);
        check(v == (i + 1 == n ? BitVector::Ones(32) : BitVector::FromUInt64(32, i)));
        check(seen.insert(v.ToBinary()).second);
    }
}
// Internal IR only: an intentionally empty source cycle, unreachable
// through well-formed BTOR2 init order. The other ITE branch is constant.
static void unresolved() {
    Btor2IR ir;
    ir.AddSort({1, BTOR2_TAG_SORT_bitvec, 1});
    ir.AddSort({2, BTOR2_TAG_SORT_bitvec, 32});
    ir.AddNode({3, 0, BTOR2_TAG_zero, 2});
    ir.AddNode({4, 0, BTOR2_TAG_state, 2});
    ir.AddNode({5, 0, BTOR2_TAG_state, 2});
    ir.AddNode({6, 0, BTOR2_TAG_init, 2, 2, {4, 5}});
    ir.AddNode({7, 0, BTOR2_TAG_init, 2, 2, {5, 4}});
    ir.AddNode({8, 0, BTOR2_TAG_next, 2, 2, {4, 4}});
    ir.AddNode({9, 0, BTOR2_TAG_next, 2, 2, {5, 5}});
    ir.AddNode({10, 0, BTOR2_TAG_input, 1});
    ir.AddNode({11, 0, BTOR2_TAG_input, 2});
    ir.MutableNode(11).symbol = "x";
    ir.AddNode({12, 0, BTOR2_TAG_ite, 2, 3, {10, 4, 3}});
    ir.AddNode({13, 0, BTOR2_TAG_eq, 1, 2, {11, 12}});
    ir.AddNode({14, 0, BTOR2_TAG_bad, 0, 1, {13}});
    PackageResize pass(ir);
    auto &result = pass.IR();
    check(result.Sort(named(result, "x.seg.0.31").sortId).width == 3);
}
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    for (int i = 1; i < argc; i++) {
        Settings s;
        s.aigFilePath = argv[i];
        Log log(0, false);
        WLModel model(s, log);
        if (i == 1)
            restoreSplit(model.PropertyIR());
        else
            restoreWords(model.PropertyIR(), i == 2);
    }
    unresolved();
    std::cout << "PASS " << checks << " assertions for ports and unresolved feeder fallback\n";
}
