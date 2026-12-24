#pragma once

#include "BaseAlg.h"
#include "Settings.h"
#include "WLTrace.h"
#include "array_cegar/ArrayAbstraction.h"

#include <memory>
#include <utility>
#include <vector>

namespace car {

class Log;
class Model;
class WLModel;

// CEGAR engine for selected-slot word-level memory abstraction.  It drives an
// ordinary bit-level checker and unified greedy array refinement. WLChecker
// owns this engine when the input contains word-level arrays.
class WLCEGAR {
  public:
    WLCEGAR(const Settings &settings, Log &log, WLModel &model);
    ~WLCEGAR();

    // An incomplete check or a refinement without progress yields Unknown.
    CheckResult Run();
    const WLTrace &GetTrace() const { return m_trace; }

  private:
    unsigned MaxDelay() const;
    CheckResult FinishSafe(unsigned prefixLength);
    bool ReloadModel(const ArrayAbstraction::RefinementBatch &batch);

    const Settings &m_settings;
    Log &m_log;
    WLModel &m_model;
    struct AbstractionContext;
    std::unique_ptr<AbstractionContext> BuildAbstractionContext(ArrayAbstraction::Precision precision);
    WLTrace RecoverChoices(const std::vector<std::pair<Cube, Cube>> &trace) const;
    ArrayAbstraction m_abstraction;
    std::unique_ptr<AbstractionContext> m_abstractionContext;
    WLTrace m_trace;
};

} // namespace car
