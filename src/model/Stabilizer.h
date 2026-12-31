#pragma once

#include "IncrCheckerHelpers.h"
#include "MinicoreSolver.h"
#include <algorithm>
#include <chrono>

namespace car {

struct StabilizingConstraints {
    Cube stable; // x <-> x' for each latch x
    Cube fixed;  // necessary literals on accepting cycles

    bool empty() const { return stable.empty() && fixed.empty(); }
    bool HasUnit(Lit l) const { return std::find(fixed.begin(), fixed.end(), l) != fixed.end(); }
};

// Learns necessary conditions on accepting cycles of one model. No initial
// state is assumed. A refinement may strengthen, but never relax, its context.
class Stabilizer {
  public:
    Stabilizer(Model &model, const Settings &settings, Log &log);
    Stabilizer(const Stabilizer &) = delete;
    Stabilizer &operator=(const Stabilizer &) = delete;

    // Run once on the original latches, then optionally refine once with
    // gate candidates, exclusions and increasingly long windows.
    void LearnOneStep();
    void Refine(const std::vector<FrameList> &shoals = {}, const std::vector<Cube> &dead = {});
    const StabilizingConstraints &Constraints() const { return m_constraints; }
    void AppendLatchConstraints(std::vector<FrameList> &walls, std::vector<Cube> &excluded) const;

  private:
    struct Signal {
        Lit x, here, next;
        bool stable = false, pinned = false;
        bool rose = false, fell = false;
    };

    Lit At(Lit lit, int t) const;
    void DefineGates(int t);
    void Exclude(int t, const std::vector<FrameList> &shoals, const std::vector<Cube> &dead);
    void AddEquality(Lit x, int t);
    void LearnWindow();
    bool Unsat(const Cube &assumptions);

    Model &m_model;
    Log &m_log;
    MinicoreSolver m_solver;
    const int m_limit;
    StabilizingConstraints m_constraints;
    std::vector<Signal> m_signals;
    std::vector<Cube> m_frames;
    int m_depth = 0;
    bool m_stop = false;
    bool m_slow = false;
    std::chrono::nanoseconds m_remaining{std::chrono::seconds(1)};
    std::chrono::nanoseconds m_deadline{};
};

} // namespace car
