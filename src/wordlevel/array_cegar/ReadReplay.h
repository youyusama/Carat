#pragma once

#include "Types.h"
#include "WLSimulator.h"

#include <cstddef>
#include <functional>
#include <set>
#include <utility>

namespace car::arrays {

struct Replay;
using ReadEvent = std::pair<size_t, Read>;

// Workspace for one decoded counterexample. Tests can also inspect each
// repaired frame before the subsequent pass discards its gate values.
class ReadReplay {
  public:
    using Observer = std::function<void(size_t, const WLSimulator::Frame &)>;

    ReadReplay(Replay &replay, WLTrace choices);
    bool ReplayConcrete();
    bool SimulateAbstract();
    // Only ALL (active == nullptr) can save history for comparison refinement.
    // Explicit trials leave that history untouched.
    bool Repair(const std::set<ReadEvent> *active = nullptr, const Observer &observe = {},
                bool saveHistory = true);
    size_t CandidateCount() const { return m_candidates.size(); }
    void RefineReads(AnalysisResult &result);

  private:
    struct Corrections;
    void SimulateWithReadCorrections(Corrections &trial);
    bool ReplayPatchedAbstraction(Corrections &trial, const Observer &observe);
    void ProjectChoices();
    Id AddressExpression(const Address &address) const;
    BitVector OriginalValue(const Address &address, size_t time) const;

    Replay &m_replay;
    WLTrace m_choices;
    WLSimulator m_shadow, m_abstract;
    WLSimulator::Execution m_pi;
    std::set<ReadEvent> m_candidates;
};

} // namespace car::arrays
