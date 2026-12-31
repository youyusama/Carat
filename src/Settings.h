#pragma once

#include <string>

namespace car {

enum class MCAlgorithm { FCAR,
                         BCAR,
                         BMC,
                         WLBMC,
                         KIND,
                         IC3,
                         L2S,
                         KLIVE,
                         FAIR,
                         KFAIR,
                         RLIVE };

enum class MCAlgorithmProperty { Safety,
                                 Liveness };

inline MCAlgorithmProperty GetMCAlgorithmProperty(MCAlgorithm alg) {
    switch (alg) {
    case MCAlgorithm::L2S:
    case MCAlgorithm::KLIVE:
    case MCAlgorithm::FAIR:
    case MCAlgorithm::KFAIR:
    case MCAlgorithm::RLIVE:
        return MCAlgorithmProperty::Liveness;
    default:
        return MCAlgorithmProperty::Safety;
    }
}

enum class MCSATSolver { minisat,
                         cadical,
                         minicore,
                         kissat };

enum class CoverageMode { DC, GC, UC, OC };
enum class EqualitySelection { Earliest, Greedy };

struct Settings {
    int verbosity = 0;
    std::string aigFilePath;
    std::string witnessOutputDir = "";
    bool wlDisableCoi = false;
    bool wlDisableArraySimplify = false;
    bool wlDisablePackageResize = false;
    bool wlValidateAigTrace = false;
    CoverageMode wlCoverage = CoverageMode::GC;
    EqualitySelection wlEqualitySelection = EqualitySelection::Greedy;
    bool wlNoArrayLemmas = false;
    bool wlNoEarlyExpand = false;
    bool wlNoInitialConstantSlots = false;
    std::string wlBitblastOutputPath = "";

    MCSATSolver solver = MCSATSolver::minicore;
    MCAlgorithm alg = MCAlgorithm::IC3;
    MCAlgorithm safetyBaseAlg = MCAlgorithm::IC3;
    int shoalUnroll = 1;
    bool rlivePruneDead = false;
    int stabilize = 16;
    int bmcK = -1;
    bool bmcCnf = false;
    std::string bmcCnfDir = "";
    int bmcCnfK = -1;
    bool dt = true;
    int branching = 1;
    int randomSeed = 0;
    bool referSkipping = false;
    bool internalSignals = false;
    bool restart = false;
    int restartThreshold = 128;
    float restartGrowthRate = 1.5;
    bool restartLuby = false;
    bool solveInProperty = false;
    int ctgMaxRecursionDepth = 0;
    int ctgMaxCTG = 3;
    int ctgMaxBlocks = 1;
    int genMaxFail = 0;
    bool usePhaseHints = true;
    bool activeLemmaLearning = false;
    int allThreshold = 8;
    int allMaxStates = 32;
    bool satSolveInDomain = true;
    bool cadicalSimp = false;
    int mlqp = 0;
    double maxObligationAct = 10.0;
    int bmcStep = 1;
    int eq = 2;
    int eqTimeout = 600;
    bool searchFromBadPred = false;
    bool abstrConstr = false;
    bool abstrTrans = false;
    bool shrinkInvariant = false;
    bool detailedTimers = false;
};

bool ParseSettings(int argc, char **argv, Settings &settings);

} // namespace car
