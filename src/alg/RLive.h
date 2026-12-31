#pragma once

#include "IncrAlg.h"
#include "Log.h"
#include "Model.h"
#include "SATSolver.h"
#include "Settings.h"
#include <memory>
#include <unordered_set>
#include <vector>

namespace car {

class RLive : public BaseAlg {
  public:
    RLive(Settings settings,
          Model &model,
          Log &log);
    CheckResult Run() override;
    std::vector<std::pair<Cube, Cube>> GetCexTrace() override;

  private:
    std::unique_ptr<IncrAlg> MakeSafeChecker();
    bool CheckReachable(const Cube &s);
    bool PruneDead(const Cube &s);
    void BuildCexTrace(const std::vector<std::pair<Cube, Cube>> &closingTrace);

    Settings m_settings;
    Model &m_model;
    Log &m_log;

    std::vector<FrameList> m_globalShoals;
    // Dead states and, after refinement, violations of fixed latch values.
    std::vector<Cube> m_globalDead;
    std::vector<FrameList> m_globalWalls;
    std::vector<Cube> m_badStack;
    std::vector<std::vector<std::pair<Cube, Cube>>> m_traceStack;
    std::vector<std::pair<Cube, Cube>> m_cexTrace;

    std::unique_ptr<IncrAlg> m_safeChecker;
    std::shared_ptr<SATSolver> m_pdSolver;

    Cube GetUnsatAssumption(std::shared_ptr<SATSolver> solver, const Cube &assumptions);
};

} // namespace car
