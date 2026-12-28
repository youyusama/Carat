#pragma once

#include "CarTypes.h"
#include <memory>
#include <random>
#include <string>
#include <utility>
#include <vector>

namespace car {

class Log;
class Model;
class SATSolver;
struct Settings;
struct State;

// One refinement history per checker. Model always exposes the concrete system.
class LocalAbstr {
  public:
    LocalAbstr(Model &model, const Settings &settings, Log &log);
    ~LocalAbstr();

    const Cube &GetConstraints() const;
    void FilterNext(Clause &targets) const;
    bool FullyConcrete() const { return m_pending.empty(); }

    // A SAT result supplies a complete trace. UNSAT restores at least one selector.
    bool CheckAndRefine(const Cube &initial, const State &start,
                        std::vector<std::pair<Cube, Cube>> &trace);

  private:
    void UpdateConstraints();
    Lit At(Lit lit, int t) const;
    Lit Enable(int t) const;
    void Unroll(const Cube &initial, int depth);
    void Refine(int depth);

    Model &m_model;
    Log &m_log;
    const std::string m_name;
    const bool m_abstrConstr, m_abstrTrans;
    const Var m_stride, m_constraintOffset;
    std::default_random_engine m_rng;
    std::vector<char> m_omitted;
    Cube m_pending, m_constraints;
    std::unique_ptr<SATSolver> m_bmc;
    int m_bound = -1;
};

} // namespace car
