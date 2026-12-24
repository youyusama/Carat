#include "Replay.h"
#include "ArrayDomain.h"

#include <btorsim/btorsimbv.h>

#include <algorithm>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <utility>

namespace car::arrays {

BitVector ReadAt(const ArrayValue &array, const BitVector &address) {
    for (const auto &cell : array.entries)
        if (cell.index == address) return cell.value;
    return array.defaultValue.value();
}

BitVector ReplayFrame::Scalar(Id signedId) const {
    if (signedId == std::numeric_limits<Id>::min())
        throw std::runtime_error("invalid signed scalar reference");
    return signedId < 0 ? scalar.at(-signedId).Apply(btorsim_bv_not) : scalar.at(signedId);
}

BitVector ReplayFrame::AddressValue(const Address &address) const {
    if (address.kind == Address::Kind::Witness) return omega.at(address.pair);
    if (address.kind == Address::Kind::Constant) return address.ConstantValue();
    return Scalar(address.id);
}

BitVector ReplayFrame::Read(const Btor2IR &ir, Term term, const BitVector &address) const {
    if (term.uniform) return Scalar(term.id);
    for (size_t depth = 0; depth < ir.Nodes().size(); ++depth) {
        const auto &n = ir.Node(term.id);
        const auto &[a, b, c] = n.args;
        switch (n.tag) {
        case BTOR2_TAG_ite: term.id = Scalar(a).IsOne() ? b : c; break;
        case BTOR2_TAG_write:
            if (Scalar(b) == address) return Scalar(c);
            term.id = a;
            break;
        case BTOR2_TAG_const: return Scalar(a);
        default: return ReadAt(roots.at(n.id), address);
        }
    }
    throw std::runtime_error("cyclic array term in diagnostic replay");
}

ArrayValue ReplayFrame::Array(const Btor2IR &ir, Term term) const {
    if (term.uniform) return {Scalar(term.id), {}};
    // Walk the active path from the outside in. Only the outermost store
    // survives at each concrete address, including explicit default writes.
    std::map<std::string, ArrayEntry> stores;
    for (size_t depth = 0; depth < ir.Nodes().size(); ++depth) {
        const auto &n = ir.Node(term.id);
        if (n.tag == BTOR2_TAG_ite) {
            term.id = n.args[Scalar(n.args[0]).IsOne() ? 1 : 2];
        } else if (n.tag == BTOR2_TAG_write) {
            auto index = Scalar(n.args[1]);
            auto [it, added] = stores.try_emplace(index.ToBinary());
            if (added) it->second = {std::move(index), Scalar(n.args[2])};
            term.id = n.args[0];
        } else {
            ArrayValue value;
            if (n.tag == BTOR2_TAG_const) {
                value.defaultValue = Scalar(n.args[0]);
            } else {
                const auto &root = roots.at(n.id);
                if (stores.empty()) return root;
                value.defaultValue = root.defaultValue;
                for (const auto &cell : root.entries) stores.try_emplace(cell.index.ToBinary(), cell);
            }
            value.entries.reserve(stores.size());
            for (auto &cell : stores) value.entries.push_back(std::move(cell.second));
            return value;
        }
    }
    throw std::runtime_error("cyclic array term in diagnostic replay");
}

// Replay entries are unsorted. Only a direct slot request needs an address,
// and it prefers the least explicit difference over every default-only gap.
bool SameValues(const ArrayValue &a, const ArrayValue &b, uint32_t width, BitVector *difference) {
    if (&a == &b) return true;
    std::unordered_map<std::string, std::pair<const BitVector *, const BitVector *>> entries;
    if (!a.entries.empty() || !b.entries.empty())
        entries.reserve(std::max(a.entries.size(), b.entries.size()));
    for (const auto &cell : a.entries) entries[cell.index.ToBinary()].first = &cell.value;
    for (const auto &cell : b.entries) entries[cell.index.ToBinary()].second = &cell.value;

    const std::string *first = nullptr;
    for (const auto &[bits, values] : entries) {
        const auto &x = values.first ? *values.first : a.defaultValue.value();
        const auto &y = values.second ? *values.second : b.defaultValue.value();
        if (x == y) continue;
        if (!difference) return false;
        if (!first || bits < *first) first = &bits;
    }
    if (first) {
        *difference = BitVector::FromBinary(width, *first);
        return false;
    }
    if (AtCapacity(entries.size(), width) || a.defaultValue.value() == b.defaultValue.value())
        return true;
    if (difference) {
        std::string gap(width, '0');
        while (entries.count(gap))
            if (!NextAddress(gap)) throw std::logic_error("array domain exhausted finding a difference");
        *difference = BitVector::FromBinary(width, gap);
    }
    return false;
}

std::optional<BitVector> Difference(const ArrayValue &a, const ArrayValue &b, uint32_t width) {
    BitVector difference;
    if (SameValues(a, b, width, &difference)) return std::nullopt;
    return difference;
}

bool EqualAt(const Replay &r, const Pair &q, size_t t, BitVector *difference) {
    const auto &frame = r.v.at(t);
    auto value = [&](Term term, ArrayValue &storage) -> const ArrayValue & {
        if (!term.uniform) {
            auto root = frame.roots.find(term.id);
            if (root != frame.roots.end()) return root->second;
        }
        storage = frame.Array(r.abstraction.IR(), term);
        return storage;
    };
    ArrayValue lhs, rhs;
    return SameValues(value(q.lhs, lhs), value(q.rhs, rhs), r.abstraction.IndexWidth(q.group), difference);
}

bool Replay::Miss(Id group, const BitVector &address) const {
    if (build.Snapshot().full.count(group)) return false;
    const auto &points = frozen.at(group);
    return points.empty() || !points.count(address.ToBinary());
}

bool Replay::RequestSlotOnMiss(RefinementBatch &batch, Id group, const Address &address, size_t time,
                               const BitVector &value) const {
    if (time >= concrete.steps.size() || value.Width() != abstraction.IndexWidth(group))
        throw std::runtime_error("invalid time or width for array slot request");
    if (!Miss(group, value)) return false;
    const auto delay = address.kind == Address::Kind::Constant
                           ? 0u
                           : static_cast<unsigned>(concrete.steps.size() - 1 - time);
    batch.targets.insert({group, address, delay});
    return true;
}

} // namespace car::arrays
