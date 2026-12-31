#include "RLive.h"

#include "FCAR.h"
#include "IC3.h"
#include "Stabilizer.h"
#include <algorithm>

namespace car {

RLive::RLive(Settings settings,
             Model &model,
             Log &log) : m_settings(settings),
                         m_model(model),
                         m_log(log) {

    m_pdSolver = std::make_shared<SATSolver>(m_model, m_settings.solver);
    m_pdSolver->AddTrans();
    m_pdSolver->AddConstraints();
}

CheckResult RLive::Run() {
    signal(SIGINT, SignalHandler);
    m_cexTrace.clear();
    m_traceStack.clear();

    if (m_model.GetPropKind() != Model::PropKind::Liveness) {
        LOG_L(m_log, 0, "rlive only supports liveness properties.");
        return CheckResult::Unknown;
    }
    std::unique_ptr<Stabilizer> learner;
    if (m_settings.stabilize > 0) {
        learner = std::make_unique<Stabilizer>(m_model, m_settings, m_log);
        learner->LearnOneStep();
        if (learner->Constraints().HasUnit(~m_model.GetBad())) return CheckResult::Safe;
    }

    size_t backtracks = 0;
    while (CheckReachable(Cube())) {
        auto trace = m_safeChecker->GetCexTrace();
        // With one possible state the accepting edge already closes a loop.
        if (m_model.GetNumLatches() == 0) {
            m_cexTrace = std::move(trace);
            return CheckResult::Unsafe;
        }
        Cube t = trace.back().second;
        m_badStack.emplace_back(t);
        m_traceStack.emplace_back(std::move(trace));

        while (!m_badStack.empty()) {
            // Let short counterexamples finish before strengthening the target.
            if (learner && (backtracks >= 4 || m_badStack.size() >= 128)) {
                learner->Refine(m_globalShoals, m_globalDead);
                if (learner->Constraints().HasUnit(~m_model.GetBad())) return CheckResult::Safe;
                // Restrict accepting edges only. Keep the new successor
                // exclusions out of the ordinary dead-state solver.
                learner->AppendLatchConstraints(m_globalWalls, m_globalDead);
                learner.reset();
                if (!m_globalWalls.empty()) {
                    // Keep the global exclusions, but do not splice traces
                    // obtained under different target constraints.
                    m_badStack.clear();
                    m_traceStack.clear();
                    break;
                }
            }
            Cube s = m_badStack.back();

            if (PruneDead(s)) {
                ++backtracks;
                m_badStack.pop_back();
                if (!m_traceStack.empty()) m_traceStack.pop_back();
                continue;
            }

            if (CheckReachable(s)) {
                auto new_trace = m_safeChecker->GetCexTrace();
                Cube new_t = new_trace.back().second;
                LOG_L(m_log, 2, "get new bad state ", CubeToStr(new_t));
                bool looped = false;
                for (const auto &b : m_badStack) {
                    if (b == new_t) {
                        looped = true;
                        break;
                    }
                }
                if (looped) {
                    BuildCexTrace(new_trace);
                    return CheckResult::Unsafe;
                }

                m_badStack.emplace_back(new_t);
                m_traceStack.emplace_back(std::move(new_trace));
            } else {
                FrameList new_shoal = m_safeChecker->GetInv();
                ++backtracks;
                if (!new_shoal.empty()) {
                    m_globalShoals.emplace_back(new_shoal);
                    m_pdSolver->AddInvAsClauseK(new_shoal, true, 1);
                }

                m_badStack.pop_back();
                if (!m_traceStack.empty()) m_traceStack.pop_back();
            }
        }
    }

    return CheckResult::Safe;
}

std::vector<std::pair<Cube, Cube>> RLive::GetCexTrace() {
    return m_cexTrace;
}

void RLive::BuildCexTrace(const std::vector<std::pair<Cube, Cube>> &closingTrace) {
    m_cexTrace.clear();
    for (auto segment : m_traceStack) {
        if (!segment.empty()) segment.pop_back();
        m_cexTrace.insert(m_cexTrace.end(), segment.begin(), segment.end());
    }
    auto closing_segment = closingTrace;
    if (!closing_segment.empty()) closing_segment.pop_back();
    m_cexTrace.insert(m_cexTrace.end(), closing_segment.begin(), closing_segment.end());
}

std::unique_ptr<IncrAlg> RLive::MakeSafeChecker() {
    Settings sub_settings = m_settings;
    sub_settings.alg = m_settings.safetyBaseAlg;
    switch (m_settings.safetyBaseAlg) {
    case MCAlgorithm::FCAR:
        return std::make_unique<FCAR>(sub_settings, m_model, m_log);
    case MCAlgorithm::IC3:
        return std::make_unique<IC3>(sub_settings, m_model, m_log);
    default:
        return std::make_unique<FCAR>(sub_settings, m_model, m_log);
    }
}

bool RLive::CheckReachable(const Cube &s) {
    m_safeChecker = MakeSafeChecker();
    LOG_L(m_log, 1, "===== RLIVE SEARCH BAD =====", " at lvl: ", m_badStack.size());
    if (m_badStack.empty()) {
        LOG_L(m_log, 2, "start from initial state");
    } else {
        LOG_L(m_log, 2, "start from bad state ", CubeToStr(s));
        if (m_settings.verbosity > 2) {
            for (const auto &r : m_badStack) {
                LOG_L(m_log, 3, CubeToStr(r));
            }
        }
    }

    m_safeChecker->SetInit(s);
    if (!s.empty()) {
        m_safeChecker->SetSearchFromInitSucc(true);
    }
    m_safeChecker->SetShoals(m_globalShoals);
    m_safeChecker->SetDead(m_globalDead);
    m_safeChecker->SetWalls(m_globalWalls);

    // m_log.SetVerbosity(1);
    CheckResult res = m_safeChecker->Run();
    m_log.SetVerbosity(m_settings.verbosity);

    return res == CheckResult::Unsafe;
}


bool RLive::PruneDead(const Cube &s) {
    LOG_L(m_log, 3, "bad state ", CubeToStr(s));

    // s & T & !C' & !q
    m_pdSolver->AddTempClause({m_model.GetBad()});
    bool sat = m_pdSolver->Solve(s);
    while (sat) {
        auto p = m_pdSolver->GetAssignment(true);
        m_pdSolver->ReleaseTempClause();

        // p & T & !C'
        auto assumption = p.second;

        LOG_L(m_log, 2, "get succ", CubeToStr(assumption));
        bool is_not_dead = m_pdSolver->Solve(assumption);
        if (is_not_dead) {
            LOG_L(m_log, 2, "not dead");
            return false;
        } else {
            auto new_dead = GetUnsatAssumption(m_pdSolver, assumption);

            // generalize dead
            if (new_dead.size() > 2) {
                std::unordered_set<int> required;

                for (int i = 0; i < static_cast<int>(new_dead.size()); ++i) {
                    if (required.find(i) != required.end()) continue;

                    Cube tmp;
                    tmp.reserve(new_dead.size() - 1);
                    for (int j = 0; j < static_cast<int>(new_dead.size()); ++j) {
                        if (j != i) tmp.emplace_back(new_dead[j]);
                    }

                    bool is_not_dead = m_pdSolver->Solve(tmp);
                    if (is_not_dead) {
                        required.emplace(i);
                    } else {
                        new_dead.swap(tmp);
                        required.clear();
                        i = -1;
                    }
                }
            }
            LOG_L(m_log, 2, "get new dead", CubeToStr(new_dead));
            m_pdSolver->AddCubeAsClauseK(new_dead, true, 1);
            m_globalDead.emplace_back(new_dead);
        }
        m_pdSolver->AddTempClause({m_model.GetBad()});
        sat = m_pdSolver->Solve(s);
    }
    m_pdSolver->ReleaseTempClause();

    LOG_L(m_log, 1, "===== RLIVE PRUNE DEAD =====");
    LOG_L(m_log, 2, "global dead size: ", m_globalDead.size());
    for (const auto &d : m_globalDead) {
        LOG_L(m_log, 3, CubeToStr(d));
    }
    return true;
}


Cube RLive::GetUnsatAssumption(std::shared_ptr<SATSolver> solver, const Cube &assumptions) {
    Cube res;
    for (auto a : assumptions) {
        if (solver->Failed(a))
            res.emplace_back(a);
    }
    return res;
}

} // namespace car
