#include "model/WLBoundedUnroller.h"

#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <unordered_map>

using namespace car;

static unsigned checks = 0;
static void Check(bool condition, const char *message) {
    ++checks;
    if (!condition) throw std::runtime_error(message);
}

struct Model {
    Btor2IR ir;
    int64_t bit, array, zero, one;
    Model() {
        bit = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 1});
        array = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_array, 0, bit, bit});
        zero = Add(BTOR2_TAG_zero, bit);
        one = Add(BTOR2_TAG_one, bit);
    }
    int64_t Add(Btor2Tag tag, int64_t sort, std::initializer_list<int64_t> args = {}) {
        Btor2IRNode node;
        node.id = ir.FreshId(); node.tag = tag; node.sortId = sort;
        node.nargs = args.size();
        std::copy(args.begin(), args.end(), node.args.begin());
        ir.AddNode(node);
        return node.id;
    }
    void Reverse() {
        Btor2IR reversed;
        reversed.CopySortsFrom(ir);
        for (auto i = ir.Nodes().rbegin(); i != ir.Nodes().rend(); ++i)
            reversed.AddNode(*i);
        ir = std::move(reversed);
    }
};

// Independent, iterative evaluation of the acyclic one-bit test formulas.
// A two-cell concrete array gives a reference without invoking another recursive
// production pass when testing extremely deep unroller dependencies.
static bool Evaluate(const Btor2IR &ir,
                     const std::unordered_map<int64_t, bool> &inputs = {}) {
    std::unordered_map<int64_t, bool> bits;
    std::unordered_map<int64_t, std::array<bool, 2>> arrays;
    bool bad = false, constraints = true;
    auto value = [&](int64_t id) { return id < 0 ? !bits.at(-id) : bits.at(id); };
    for (const auto &node : ir.Nodes()) {
        if (node.tag == BTOR2_TAG_input) {
            if (ir.Sort(node.sortId).tag == BTOR2_TAG_SORT_array)
                arrays.emplace(node.id, std::array<bool, 2>{false, true});
            else bits.emplace(node.id, inputs.count(node.id) ? inputs.at(node.id) : true);
        } else if (node.tag == BTOR2_TAG_write) {
            auto array = arrays.at(node.args[0]);
            array[value(node.args[1])] = value(node.args[2]);
            arrays.emplace(node.id, array);
        } else if (node.tag == BTOR2_TAG_constraint) {
            constraints &= value(node.args[0]);
        } else if (node.tag == BTOR2_TAG_bad) {
            bad = value(node.args[0]);
        } else {
            bool v = false;
            switch (node.tag) {
            case BTOR2_TAG_zero: break;
            case BTOR2_TAG_one: v = true; break;
            case BTOR2_TAG_not: v = !value(node.args[0]); break;
            case BTOR2_TAG_and: v = value(node.args[0]) && value(node.args[1]); break;
            case BTOR2_TAG_or: v = value(node.args[0]) || value(node.args[1]); break;
            case BTOR2_TAG_eq: v = value(node.args[0]) == value(node.args[1]); break;
            case BTOR2_TAG_read: v = arrays.at(node.args[0])[value(node.args[1])]; break;
            default: throw std::runtime_error("unexpected reference operator");
            }
            bits.emplace(node.id, v);
        }
    }
    return constraints && bad;
}

static void DeepExpressions() {
    Model scalar;
    auto value = scalar.Add(BTOR2_TAG_input, scalar.bit);
    for (unsigned i = 0; i < 20001; ++i)
        value = scalar.Add(BTOR2_TAG_not, scalar.bit, {value});
    scalar.Add(BTOR2_TAG_bad, 0, {-value});
    scalar.Reverse();
    WLBoundedUnroller bitFormula(scalar.ir, 0);
    Check(Evaluate(bitFormula.IR()), "deep complemented scalar expression has correct value");

    Model mixed;
    auto array = mixed.Add(BTOR2_TAG_input, mixed.array);
    for (unsigned i = 0; i < 6001; ++i) {
        auto read = mixed.Add(BTOR2_TAG_read, mixed.bit, {array, mixed.zero});
        auto flipped = mixed.Add(BTOR2_TAG_not, mixed.bit, {read});
        array = mixed.Add(BTOR2_TAG_write, mixed.array, {array, mixed.zero, flipped});
    }
    mixed.Add(BTOR2_TAG_bad, 0, {mixed.Add(BTOR2_TAG_read, mixed.bit, {array, mixed.zero})});
    mixed.Reverse();
    WLBoundedUnroller arrayFormula(mixed.ir, 0);
    Check(Evaluate(arrayFormula.IR()), "deep mixed array/scalar dependencies preserve writes");
    Check(arrayFormula.IR().Nodes().size() <= mixed.ir.Nodes().size(),
          "shared dependencies are not cloned repeatedly");

    Model diamond;
    value = diamond.Add(BTOR2_TAG_input, diamond.bit);
    for (unsigned i = 0; i < 12000; ++i)
        value = diamond.Add(BTOR2_TAG_and, diamond.bit, {value, value});
    diamond.Add(BTOR2_TAG_bad, 0, {value});
    WLBoundedUnroller shared(diamond.ir, 0);
    Check(Evaluate(shared.IR()), "deep shared DAG preserves semantics");
    Check(shared.IR().Nodes().size() <= diamond.ir.Nodes().size(),
          "shared DAG expands linearly");
}

static void Initialization() {
    Model aliases;
    const auto root = aliases.Add(BTOR2_TAG_input, aliases.array);
    auto last = root;
    for (unsigned i = 0; i < 6000; ++i) {
        auto state = aliases.Add(BTOR2_TAG_state, aliases.array);
        aliases.Add(BTOR2_TAG_init, aliases.array, {state, last});
        last = state;
    }
    aliases.Add(BTOR2_TAG_bad, 0,
                {aliases.Add(BTOR2_TAG_read, aliases.bit, {last, aliases.one})});
    aliases.Reverse();
    WLBoundedUnroller expanded(aliases.ir, 0);
    Check(Evaluate(expanded.IR()), "deep array initialization aliases reach their root");
    unsigned arrayInputs = 0;
    for (const auto &node : expanded.IR().Nodes())
        if (node.tag == BTOR2_TAG_input && node.sortId == aliases.array) ++arrayInputs;
    Check(arrayInputs == 1, "initialized array aliases introduce no new choices");

    // A uniform array can appear in its own scalar initializer; it must be
    // declared before that initializer is visited, not rejected as an alias cycle.
    Model uniform;
    auto state = uniform.Add(BTOR2_TAG_state, uniform.array);
    auto read = uniform.Add(BTOR2_TAG_read, uniform.bit, {state, uniform.zero});
    uniform.Add(BTOR2_TAG_init, uniform.array, {state, read});
    uniform.Add(BTOR2_TAG_bad, 0, {read});
    WLBoundedUnroller self(uniform.ir, 0);
    int64_t declared = 0, readArray = 0, initialized = 0;
    for (const auto &node : self.IR().Nodes()) {
        if (node.tag == BTOR2_TAG_state) declared = node.id;
        if (node.tag == BTOR2_TAG_read) readArray = node.args[0];
        if (node.tag == BTOR2_TAG_init) initialized = node.args[0];
    }
    Check(declared && declared == readArray && declared == initialized,
          "uniform self-reference preserves a single declaration and its equation");

    Model cycle;
    auto a = cycle.Add(BTOR2_TAG_state, cycle.array);
    auto b = cycle.Add(BTOR2_TAG_state, cycle.array);
    cycle.Add(BTOR2_TAG_init, cycle.array, {a, b});
    cycle.Add(BTOR2_TAG_init, cycle.array, {b, a});
    cycle.Add(BTOR2_TAG_bad, 0, {cycle.zero});
    bool rejected = false;
    try { WLBoundedUnroller invalid(cycle.ir, 0); }
    catch (const std::runtime_error &e) {
        rejected = std::string(e.what()).find("cyclic") != std::string::npos;
    }
    Check(rejected, "cyclic array aliases remain diagnosed");
}

static void DecodeChoices() {
    Model m;
    auto scalar = m.Add(BTOR2_TAG_state, m.bit);
    auto array = m.Add(BTOR2_TAG_state, m.array);
    auto input = m.Add(BTOR2_TAG_input, m.array);
    auto saved = m.Add(BTOR2_TAG_state, m.array);
    m.Add(BTOR2_TAG_init, m.array, {saved, input});
    m.Add(BTOR2_TAG_next, m.array, {saved, input});
    m.Add(BTOR2_TAG_bad, 0, {m.one});
    WLBoundedUnroller unrolled(m.ir, 3);
    WLTraceStep flat;
    unsigned scalars = 0, arrays = 0;
    for (const auto &node : unrolled.IR().Nodes()) {
        Check(node.tag != BTOR2_TAG_next, "bounded IR has no transitions");
        if (node.tag != BTOR2_TAG_input) continue;
        if (node.sortId == m.array) {
            flat.arrayInputValues[node.id].defaultValue = BitVector::FromUInt64(1, arrays++ % 2);
        } else {
            flat.inputValues.emplace(node.id, BitVector::FromUInt64(1, scalars++ % 2));
        }
    }
    Check(scalars == 4 && arrays == 8, "no-next states and array inputs are independent per frame");
    const auto shortTrace = unrolled.DecodeTrace(flat, 1);
    Check(shortTrace.steps.size() == 2, "decoder truncates at the selected bad endpoint");
    bool rejected = false;
    try { unrolled.DecodeTrace(flat, 4); }
    catch (const std::invalid_argument &) { rejected = true; }
    Check(rejected, "decoder rejects endpoints outside the unrolled formula");
    const auto trace = unrolled.DecodeTrace(flat);
    Check(trace.steps.size() == 4, "decoder restores the whole prefix");
    for (unsigned t = 0; t < 4; ++t) {
        const auto &step = trace.steps[t];
        Check(step.stateValues.at(scalar).IsZero() == (t % 2 == 0),
              "scalar no-next choices restore to their original frame");
        Check(step.arrayStateValues.at(array).defaultValue->IsZero(),
              "array no-next choices restore to state ports");
        Check(step.arrayInputValues.at(input).defaultValue->IsOnes(),
              "array input choices restore to input ports");
        Check(!step.arrayStateValues.count(saved), "derived array states remain omitted");
    }
}

static void BadIntervals() {
    Model m;
    auto constraint = m.Add(BTOR2_TAG_input, m.bit);
    auto bad = m.Add(BTOR2_TAG_input, m.bit);
    m.Add(BTOR2_TAG_constraint, 0, {constraint});
    m.Add(BTOR2_TAG_bad, 0, {-bad});
    for (unsigned first = 0; first <= 2; ++first) {
        WLBoundedUnroller unrolled(m.ir, first, 2);
        for (unsigned assignment = 0; assignment < 64; ++assignment) {
            bool expected = false, prefix = true;
            for (unsigned t = 0; t <= 2; ++t) {
                prefix &= (assignment >> t) & 1;
                if (t >= first) expected |= prefix && !((assignment >> (t + 3)) & 1);
            }
            std::unordered_map<int64_t, bool> inputs;
            for (const auto &node : unrolled.IR().Nodes()) {
                if (node.tag != BTOR2_TAG_input) continue;
                for (unsigned t = 0; t <= 2; ++t) {
                    if (node.symbol == "wl.unroll." + std::to_string(constraint) + "." + std::to_string(t))
                        inputs.emplace(node.id, (assignment >> t) & 1);
                    if (node.symbol == "wl.unroll." + std::to_string(bad) + "." + std::to_string(t))
                        inputs.emplace(node.id, (assignment >> (t + 3)) & 1);
                }
            }
            Check(Evaluate(unrolled.IR(), inputs) == expected,
                  "interval formula matches legal finite prefixes for every assignment");
        }
    }
    bool rejected = false;
    try { WLBoundedUnroller invalid(m.ir, 2, 1); }
    catch (const std::invalid_argument &) { rejected = true; }
    Check(rejected, "empty bad interval is rejected");
}

int main() {
    try {
        DeepExpressions(); Initialization(); DecodeChoices(); BadIntervals();
        std::cout << "PASS " << checks << " bounded unroller checks\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
