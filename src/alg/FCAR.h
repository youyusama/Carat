#pragma once

#include "IncrAlg.h"
#include "IncrCheckerHelpers.h"
#include "LocalAbstr.h"
#include "Log.h"
#include "SATSolver.h"
#include <memory>
#include <random>
#include <unordered_map>
#include <unordered_set>

namespace car {

class FCAR : public IncrAlg {
  public:
    FCAR(Settings settings,
         Model &model,
         Log &log);
    CheckResult Run() override;
    bool SupportsWitness() const override { return true; }
    void RefineWitnessPropertyLit(WitnessBuilder &builder) const override;

    void SetInit(const Cube &c) override { m_customInit = c; }
    void SetSearchFromInitSucc(bool b) override { m_searchFromInitSucc = b; }
    void SetLoopRefuting(bool b) override {
        m_loopRefuting = b;
        if (b) m_settings.satSolveInDomain = false;
    }
    void SetDead(const std::vector<Cube> &dead) override { m_dead = dead; }
    void SetShoals(const std::vector<FrameList> &shoals) override { m_shoals = shoals; }
    void SetWalls(const std::vector<FrameList> &walls) override { m_walls = walls; }

    std::vector<std::pair<Cube, Cube>> GetCexTrace() override;
    FrameList GetInv() override;
    void KLiveIncr() override;

  private:
    bool Check();

    void Init();

    void Reset();

    bool ImmediateSatisfiable();

    void CreateTransSolver(int k);

    bool IsInitStateImplyBad();

    void InitializeStartSolver();

    void InitializeBadLiftSolver();

    const Cube &LiftConstraints() const;

    bool CheckAbstractCex(const State &start);

    bool AddUnsatisfiableCore(const Cube &uc, int frameLevel, bool fromCTR = false);

    enum class ALLProveStatus {
        Proved,
        Reachable,
        Bailout,
        Invalidated,
    };

    void ActiveLemmaLearning(OverSequenceSet::RefId newRef);

    std::vector<OverSequenceSet::RefId> FindHotSpots(const std::vector<OverSequenceSet::RefId> &ancestorChain);

    ALLProveStatus ActiveProve(OverSequenceSet::RefId targetRef);

    bool IsInvariant(int frameLevel);

    struct LitOrder {
        std::shared_ptr<Branching> branching;

        LitOrder() {}

        bool operator()(Lit l1, Lit l2) const {
            return (branching->PriorityOf(l1) > branching->PriorityOf(l2));
        }
    } m_litOrder;

    struct InnOrder {
        Model &m;

        explicit InnOrder(Model &model) : m(model) {}

        bool operator()(Lit inn1, Lit inn2) const {
            return (m.GetInnardLevel(inn1) > m.GetInnardLevel(inn2));
        }
    } m_innOrder;

    void OrderAssumption(Cube &c) {
        [[maybe_unused]] auto scoped = m_log.Section("DS_OrdAsm");
        if (m_settings.randomSeed > 0) {
            std::shuffle(c.begin(), c.end(), std::default_random_engine(m_settings.randomSeed));
            return;
        }
        if (m_settings.branching == 0) return;
        std::stable_sort(c.begin(), c.end(), m_litOrder);
        if (!m_model.GetInnards().empty()) {
            std::stable_sort(c.begin(), c.end(), m_innOrder);
        }
    }

    inline void GetPrimed(Cube &p) {
        for (auto &x : p) {
            x = m_model.LookupPrime(x);
        }
    }

    int GetNewLevel(const Cube &states, int start = 0);

    void GeneralizePredecessor(std::pair<Cube, Cube> &s, const std::shared_ptr<State> &t);

    void Generalize(Cube &uc, int frameLvl, int recLvl = 0);

    bool Down(Cube &uc, int frameLvl, int recLvl, std::vector<Cube> &failedCtses);

    bool ExCTGBlock(std::shared_ptr<State> cts, int frameLvl, int recLvl, std::vector<Cube> &failedCtses, int blockLimit);

    bool DownHasFailed(const Cube &s, const std::vector<Cube> &failedCtses);

    bool Propagate(const Cube &c, int lvl);

    int PropagateUp(const Cube &c, int lvl);

    bool IsReachable(int lvl, const Cube &assumption, const std::string &label);

    std::shared_ptr<State> EnumerateStartState();
    bool CheckInit(std::shared_ptr<State> s);

    void AddConstraintOr(const Frame &f);

    Lit AddConstraintAnd(const Frame &f);

    std::pair<Cube, Cube> GetInputAndState(int lvl);

    Cube GetAndValidateCore(int lvl, const Cube &state);

    Cube GetUnsatAssumption(std::shared_ptr<SATSolver> solver, const Cube &assumptions);

    void BuildCEXTrace();

    CheckResult m_checkResult;
    int m_minUpdateLevel;
    int m_k;
    std::shared_ptr<OverSequenceSet> m_overSequence;
    UnderSequence m_underSequence;
    Settings m_settings;
    Log &m_log;
    Model &m_model;
    std::shared_ptr<State> m_initialState;
    std::vector<std::shared_ptr<SATSolver>> m_transSolvers;
    std::shared_ptr<SATSolver> m_liftSolver;
    std::shared_ptr<SATSolver> m_badLiftSolver;
    std::unique_ptr<LocalAbstr> m_abstr;
    std::shared_ptr<SATSolver> m_invSolver;
    std::shared_ptr<SATSolver> m_startSolver;
    std::shared_ptr<Branching> m_branching;
    std::shared_ptr<State> m_lastState;
    std::shared_ptr<Restart> m_restart;

    // liveness
    bool m_initialized{false};
    Cube m_customInit;
    bool m_searchFromInitSucc{false};
    bool m_loopRefuting{false};
    std::vector<Cube> m_dead;
    std::vector<FrameList> m_shoals;
    std::vector<FrameList> m_walls;
    bool m_initStateImplyBad{false};
    std::vector<std::pair<Cube, Cube>> m_cexTrace;
    Cube m_shoalsLabels;
    Cube m_wallsLabels;
};


} // namespace car
