#pragma once

#include "Types.h"

namespace car::arrays {

struct Replay;

void RefineEqualityConflict(const Replay &replay, const Conflict &conflict, AnalysisResult &result);

} // namespace car::arrays
