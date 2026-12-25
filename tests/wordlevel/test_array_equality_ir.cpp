#include "model/Btor2IR.h"
#include "model/ArrayEqualityEncoder.h"
#include "model/WLBoundedUnroller.h"

#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <unordered_set>

using namespace car;

static void Check(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

static void CheckSortInterning() {
    Btor2IR ir;
    Check(ir.AddSort({1, BTOR2_TAG_SORT_bitvec, 8, 0, 0}) == 1, "first BV sort");
    Check(ir.AddSort({2, BTOR2_TAG_SORT_bitvec, 8, 0, 0}) == 1, "duplicate BV sort");
    Check(ir.AddSort({3, BTOR2_TAG_SORT_bitvec, 16, 0, 0}) == 3, "distinct BV sort");
    Check(ir.AddSort({4, BTOR2_TAG_SORT_array, 0, 1, 3}) == 4, "first array sort");
    Check(ir.AddSort({5, BTOR2_TAG_SORT_array, 0, 2, 3}) == 4, "array using BV alias");
    Check(ir.AddSort({6, BTOR2_TAG_SORT_array, 0, 3, 2}) == 6, "swapped dimensions distinct");
    Check(ir.Sort(2).id == 1 && ir.Sort(5).id == 4, "sort alias lookup");
    Check(ir.Sorts().size() == 4 && !ir.Sorts().count(5), "only canonical sorts enumerated");
    Btor2IRNode node;
    node.id = 7; node.line = 31; node.tag = BTOR2_TAG_input; node.sortId = 5;
    ir.AddNode(node);
    Check(ir.Node(7).id == 7 && ir.Node(7).line == 31 && ir.Node(7).sortId == 4,
          "AddNode must preserve provenance and canonicalize sort");
    bool rejected = false;
    try { node.id = 2; ir.AddNode(node); }
    catch (const std::runtime_error &) { rejected = true; }
    Check(rejected, "discarded sort alias must still reserve its ID");
    rejected = false;
    try { ir.AddSort({5, BTOR2_TAG_SORT_array, 0, 2, 3}); }
    catch (const std::runtime_error &) { rejected = true; }
    Check(rejected, "duplicate declaration ID rejected");
    Check(ir.AddSort({100, BTOR2_TAG_SORT_bitvec, 8, 0, 0}) == 1, "high alias ID");
    Check(ir.FreshId() > 100, "fresh IDs must skip deduplicated declarations");
    Btor2IR copied;
    copied.CopySortsFrom(ir);
    Check(copied.Nodes().empty() && copied.Sort(100).id == 1, "copy preserves type aliases only");
    Check(copied.FreshId() > 100, "copy preserves ID reservation");
    const auto generated = copied.FreshId();
    Check(copied.AddSort({generated, BTOR2_TAG_SORT_array, 0, 100, 3}) == 4,
          "generated sorts must also be interned");
    copied.ValidateSupportedArrays(); // Capability checks need no safety property.
    // Canonicalization itself supports recursive structural identity; the
    // backend language gate independently rejects nested arrays.
    const auto nested = copied.AddSort({copied.FreshId(), BTOR2_TAG_SORT_array, 0, 2, 5});
    const auto nestedAlias = copied.AddSort({copied.FreshId(), BTOR2_TAG_SORT_array, 0, 1, 4});
    Check(nested == nestedAlias, "nested component aliases canonicalized");
    rejected = false;
    try { copied.ValidateSupportedArrays(); }
    catch (const Btor2Unsupported &) { rejected = true; }
    Check(rejected, "representable nested sorts fail the explicit array capability check");
}

static void CheckArrayCapabilityDiagnostics(const Btor2IR &source, int64_t read, int64_t write) {
    // Mutated IRs bypass parsing, so passes must still check their own inputs.
    auto expectUnsupported = [](const Btor2IR &ir, const char *message) {
        bool rejected = false;
        try { ir.ValidateSupportedArrays(); }
        catch (const Btor2Unsupported &error) {
            rejected = std::string(error.what()).find(message) != std::string::npos;
        }
        Check(rejected, "unsupported IR reports the capability exception and diagnostic");
    };
    auto invalid = source;
    invalid.MutableNode(write).tag = BTOR2_TAG_add;
    invalid.MutableNode(write).line = 123;
    expectUnsupported(invalid, "BTOR2 line 123");
    bool rejected = false;
    try { ArrayEqualityEncoder encoded(invalid); }
    catch (const Btor2Unsupported &) { rejected = true; }
    Check(rejected, "array equality pass validates an internally constructed IR");

    invalid = source;
    invalid.MutableNode(read).tag = BTOR2_TAG_add;
    expectUnsupported(invalid, "unsupported array operand");

    invalid = source;
    const auto &arraySort = invalid.Sort(invalid.Node(write).sortId);
    const auto otherSort = invalid.AddSort({invalid.FreshId(), BTOR2_TAG_SORT_array, 0, 1, arraySort.elementSort});
    Btor2IRNode other;other.id=invalid.FreshId();other.tag=BTOR2_TAG_input;other.sortId=otherSort;
    invalid.AddNode(other);
    for (auto &node : invalid.MutableNodes())
        if (node.tag == BTOR2_TAG_init) { node.args[1] = other.id; break; }
    expectUnsupported(invalid, "array initialization sort mismatch");

    invalid = source;
    invalid.MutableNode(read).args[0] = invalid.FreshId(); // No such value node.
    bool internalError = false;
    try { invalid.ValidateSupportedArrays(); }
    catch (const Btor2Unsupported &) { }
    catch (const std::runtime_error &) { internalError = true; }
    Check(internalError, "dangling references remain internal IR errors, not unsupported features");
}

static void CheckOutputDependencies(const Btor2IR &source,
                                    const ArrayEqualityEncoder &pass) {
    auto work = pass.ModelTerms();
    for (const auto &node : source.Nodes()) {
        Check(pass.IR().Node(node.id).sortId == node.sortId, "source IDs and sorts survive pruning");
        work.push_back(node.id);
    }
    for (const auto &node : pass.IR().Nodes())
        if (node.tag == BTOR2_TAG_constraint) work.push_back(node.id);
    std::unordered_set<int64_t> live;
    while (!work.empty()) {
        const auto id = std::abs(work.back());
        work.pop_back();
        if (!live.insert(id).second) continue;
        // Lookup also checks that no dangling reference survives cleanup.
        const auto &node = pass.IR().Node(id);
        for (unsigned i = 0; i < node.nargs; ++i) work.push_back(node.args[i]);
    }
    Check(live.size() == pass.IR().Nodes().size(), "unused generated nodes survived pruning");
}

// This executable deliberately links neither EMM, Boolector, nor a SAT solver.
// It exercises the public pass boundary and its output invariants directly.
int main() {
    CheckSortInterning();
    Btor2IR source;
    source.AddSort({1, BTOR2_TAG_SORT_bitvec, 1, 0, 0});
    source.AddSort({2, BTOR2_TAG_SORT_bitvec, 2, 0, 0});
    source.AddSort({3, BTOR2_TAG_SORT_array, 0, 2, 2});
    source.AddSort({4, BTOR2_TAG_SORT_bitvec, 2, 0, 0});
    source.AddSort({5, BTOR2_TAG_SORT_array, 0, 4, 2});
    auto add = [&](Btor2Tag tag, int64_t sort, std::initializer_list<int64_t> args) {
        Btor2IRNode node;
        node.id = source.FreshId();
        node.tag = tag;
        node.sortId = sort;
        node.nargs = args.size();
        std::copy(args.begin(), args.end(), node.args.begin());
        source.AddNode(node);
        return node.id;
    };
    auto zero = add(BTOR2_TAG_zero, 2, {});
    auto input = add(BTOR2_TAG_input, 5, {});
    auto array = add(BTOR2_TAG_state, 3, {});
    auto index = add(BTOR2_TAG_input, 2, {});
    add(BTOR2_TAG_init, 3, {array, zero});
    auto eq = add(BTOR2_TAG_eq, 1, {array, input});
    auto read = add(BTOR2_TAG_read, 2, {array, index});
    // Immediate zero slice bounds are not node references.
    auto slice = add(BTOR2_TAG_slice, 1, {read});
    source.MutableNode(slice).args[1] = 0;
    source.MutableNode(slice).args[2] = 0;
    auto address = add(BTOR2_TAG_ite, 2, {-eq, index, zero});
    auto write = add(BTOR2_TAG_write, 3, {input, address, read});
    add(BTOR2_TAG_next, 3, {array, write});
    add(BTOR2_TAG_constraint, 0, {add(BTOR2_TAG_or, 1, {eq, slice})});
    add(BTOR2_TAG_bad, 0, {add(BTOR2_TAG_neq, 1, {array, input})});
    source.ValidateSupportedArrays();
    CheckArrayCapabilityDiagnostics(source, read, write);
    const auto originalSize = source.Nodes().size();
    WLBoundedUnroller bounded(source, 2);
    bounded.IR().ValidateSupportedArrays();
    Check(ArrayEqualityEncoder::HasArrayComparisons(bounded.IR()), "missing comparisons before pass");
    ArrayEqualityEncoder eliminated(bounded.IR());
    eliminated.IR().ValidateSupportedArrays();
    CheckOutputDependencies(bounded.IR(), eliminated);
    Check(source.Node(input).sortId == source.Node(array).sortId, "source canonical sorts");
    Check(bounded.IR().Sorts().size() == 3 && eliminated.IR().Sorts().size() == 3,
          "IR transformations must preserve canonical types");
    Check(source.Nodes().size() == originalSize && source.Node(eq).tag == BTOR2_TAG_eq,
          "pass modified its source");
    Check(!ArrayEqualityEncoder::HasArrayComparisons(eliminated.IR()), "array equality survived pass");
    size_t inputs = 0, slices = 0, reads = 0;
    for (const auto &node : eliminated.IR().Nodes()) {
        Check(node.tag != BTOR2_TAG_next, "transition survived bounded unrolling");
        if (node.tag == BTOR2_TAG_input && eliminated.IR().Sort(node.sortId).tag == BTOR2_TAG_SORT_array)
            ++inputs;
        if (node.tag == BTOR2_TAG_slice) {
            ++slices;
            Check(node.nargs == 1 && !node.args[1] && !node.args[2], "slice immediates were remapped");
        }
        if (node.tag == BTOR2_TAG_read) ++reads;
    }
    Check(inputs == 3, "whole-array inputs were not distinguished by time");
    Check(slices == 3, "per-frame constraints were not unrolled");
    Check(reads >= 2 * eliminated.Stats().comparisons, "missing ordinary witness reads");
    for (int64_t term : eliminated.ModelTerms())
        Check(eliminated.IR().Sort(eliminated.IR().Node(term).sortId).tag == BTOR2_TAG_SORT_bitvec,
              "non-scalar model observation");
    std::cout << "PASS sort interning, standalone equality-free IR and bounded unrolling\n";
}
