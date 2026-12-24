#pragma once

#include "Types.h"
#include "WLSimulator.h"

#include <cstddef>
#include <functional>

namespace car::arrays {

struct Replay;

// Share values only within one replay frame or one trial frame.
BitVector Evaluate(const Replay &r, size_t time, Expr root);
const BitVector &Evaluate(const Replay &r, size_t time, Expr root, FormulaValues &values);
bool EvaluatePremise(const Replay &r, size_t time, Expr root, FormulaValues &values,
                     const WLSimulator::Frame &frame, const std::function<bool(const Pair &)> &relation);

} // namespace car::arrays
