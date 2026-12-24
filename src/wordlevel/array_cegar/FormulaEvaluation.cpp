#include "FormulaEvaluation.h"
#include "Formula.h"
#include "Replay.h"

#include <btorsim/btorsimbv.h>

#include <utility>

namespace car::arrays {

namespace {
BitVector Boolean(bool value) { return BitVector::FromUInt64(1, value); }

template <class Scalar, class ReadValue, class Relation>
const BitVector &EvaluateFormula(const Replay &r, size_t t, Expr root, FormulaValues &values,
                                 Scalar scalar, ReadValue read, const Relation &relation) {
    if (auto it = values.find(root); it != values.end()) return it->second;
    for (Expr id : FormulaNodes(r.abstraction, {root}, &values)) {
        BitVector value;
        const auto &f = r.abstraction.Expression(id);
        auto arg = [&](size_t i) -> const BitVector & { return values.at(f.args.at(i)); };
        switch (f.op) {
        case Op::Scalar: value = scalar(f.scalar); break;
        case Op::Read: value = read(f.read); break;
        case Op::Pair: value = Boolean(relation(f.pair)); break;
        case Op::Witness: value = r.v[t].omega.at(f.pair); break;
        case Op::First: value = Boolean(!t); break;
        case Op::Constant: value = BitVector::FromBinary(f.width, f.bits); break;
        case Op::Not: value = arg(0).Apply(btorsim_bv_not); break;
        case Op::Equal: value = Boolean(arg(0) == arg(1)); break;
        case Op::Ite: value = arg(arg(0).IsOne() ? 1 : 2); break;
        case Op::And:
        case Op::Or: {
            const bool conjunction = f.op == Op::And;
            bool result = conjunction;
            for (Expr child : f.args)
                if (values.at(child).IsOne() != conjunction) {
                    result = !conjunction;
                    break;
                }
            value = Boolean(result);
            break;
        }
        }
        values.emplace(id, std::move(value));
    }
    return values.at(root);
}
} // namespace

const BitVector &Evaluate(const Replay &r, size_t t, Expr root, FormulaValues &values) {
    const auto &v = r.v.at(t);
    return EvaluateFormula(
        r, t, root, values, [&](Id id) { return v.Scalar(id); },
        [&](const Read &read) {
            return v.Read(r.abstraction.IR(), {read.array}, v.AddressValue(read.address));
        },
        [&](const Pair &q) { return v.equal.at(q); });
}

BitVector Evaluate(const Replay &r, size_t t, Expr root) {
    FormulaValues values;
    Evaluate(r, t, root, values);
    return std::move(values.at(root));
}

bool EvaluatePremise(const Replay &r, size_t t, Expr root, FormulaValues &values,
                     const WLSimulator::Frame &frame, const std::function<bool(const Pair &)> &relation) {
    auto read = [&](const Read &read) {
        const auto &a = read.address;
        auto address = a.kind == Address::Kind::Native ? frame.Scalar(a.id) : r.v[t].AddressValue(a);
        return frame.ReadArray(read.array, address);
    };
    return EvaluateFormula(r, t, root, values, [&](Id id) { return frame.Scalar(id); }, read, relation)
        .IsOne();
}

} // namespace car::arrays
