#pragma once

#include "ArrayAbstraction.h"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace car::arrays {

BitVector ReadAt(const ArrayValue &array, const BitVector &address);

// Owned observations of Repair(ALL), valid across greedy trials.
struct ReplayFrame {
    std::map<Id, BitVector> scalar; // positive original scalar value IDs
    std::map<Id, ArrayValue> roots;
    std::map<Pair, bool> equal;
    std::map<Pair, BitVector> omega;
    BitVector Scalar(Id signedId) const;
    BitVector AddressValue(const Address &address) const;
    BitVector Read(const Btor2IR &ir, Term term, const BitVector &address) const;
    ArrayValue Array(const Btor2IR &ir, Term term) const;
};

using History = std::vector<ReplayFrame>;

struct Replay {
    ArrayAbstraction &abstraction;
    const ArrayAbstraction::BuildResult &build;
    WLTrace concrete;
    History v;
    std::map<Id, std::set<std::string>> frozen;
    size_t simulations{0};

    bool Miss(Id group, const BitVector &address) const;
    // The caller evaluates address on pi_A for ordinary reads, v otherwise.
    bool RequestSlotOnMiss(RefinementBatch &batch, Id group, const Address &address, size_t time,
                           const BitVector &value) const;
};

// A null output permits early exit. Otherwise a mismatch returns the least
// explicit difference, or the first uncovered address if only defaults differ.
bool SameValues(const ArrayValue &lhs, const ArrayValue &rhs, uint32_t width, BitVector *difference);
std::optional<BitVector> Difference(const ArrayValue &lhs, const ArrayValue &rhs, uint32_t width);
bool EqualAt(const Replay &replay, const Pair &pair, size_t time, BitVector *difference = nullptr);

} // namespace car::arrays
