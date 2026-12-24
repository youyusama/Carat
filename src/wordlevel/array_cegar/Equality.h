#pragma once

#include "Types.h"

#include <vector>

namespace car::arrays {

struct Replay;

std::vector<Conflict> SelectEqualityConflicts(const Replay &replay, AnalysisResult &result);
void RefineEquality(const Replay &replay, AnalysisResult &result);

} // namespace car::arrays
