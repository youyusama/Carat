#include "FCAR.h"
#include "WitnessBuilder.h"
#include <iterator>
#include <stack>
#include <string>

namespace car {
FCAR::FCAR(Settings settings,
           Model &model,
           Log &log) : m_innOrder(model),
                       m_settings(settings),
                       m_log(log),
                       m_model(model) {
    State::num_inputs = model.GetNumInputs();
    State::num_latches = model.GetNumLatches();
    m_lastState = nullptr;
    m_checkResult = CheckResult::Unknown;

    m_settings.satSolveInDomain = m_settings.satSolveInDomain &&
                                  m_settings.solver == MCSATSolver::minicore &&
                                  m_model.GetInnards().empty();
}

CheckResult FCAR::Run() {
    signal(SIGINT, SignalHandler);

    if (Check())
        m_checkResult = CheckResult::Safe;
    else
        m_checkResult = CheckResult::Unsafe;

    m_log.PrintCustomStatistics();
    return m_checkResult;
}

void FCAR::RefineWitnessPropertyLit(WitnessBuilder &builder) const {
    std::vector<unsigned> frame_terms;
    if (m_overSequence) {
        int lvl = m_overSequence->GetInvariantLevel();
        if (lvl >= 0) {
            frame_terms.reserve(static_cast<size_t>(lvl) + 1);
            for (int i = 0; i <= lvl; ++i) {
                Frame frame = m_overSequence->FrameToFrame(i);
                std::vector<unsigned> blocked_terms;
                blocked_terms.reserve(frame.size());
                for (const Cube &cube : frame) {
                    blocked_terms.push_back(builder.Negate(builder.BuildCube(cube)));
                }
                frame_terms.push_back(builder.BuildAnd(blocked_terms));
            }
        }
    }
    unsigned invariant_lit = frame_terms.empty() ? builder.TrueLit() : builder.BuildOr(frame_terms);
    builder.SetPropertyLit(builder.BuildAnd({builder.GetPropertyLit(), invariant_lit}));
}

bool FCAR::Check() {
    [[maybe_unused]] auto check_scope = m_log.Section("FC_Check");

    if (!m_initialized) {
        Init();
        LOG_L(m_log, 2, "Initialized");
    } else {
        Reset();
        LOG_L(m_log, 2, "Reset");
    }

    // check if initial state is bad
    if (ImmediateSatisfiable()) return false;

    // main stage
    std::stack<Task> working_stack;
    while (true) {
        [[maybe_unused]] auto frame_scope = m_log.Section("FC_Frame");
        m_minUpdateLevel = m_k;
        if (m_settings.dt) { // Dynamic Traversal
            auto dtseq = m_underSequence.GetSeqDT();
            for (auto state : dtseq) {
                working_stack.emplace(state, m_k - 1, false);
            }
        } else { // from the shallow and the start
            for (int i = m_underSequence.Size() - 1; i >= 0; i--) {
                for (int j = m_underSequence[i].size() - 1; j >= 0; j--) {
                    working_stack.emplace(m_underSequence[i][j], m_k - 1, false);
                }
            }
        }
        LOG_L(m_log, 2, "Start Frame: ", m_k);
        LOG_L(m_log, 2, "Working Stack Size: ", working_stack.size());

        std::shared_ptr<State> start_state = EnumerateStartState();
        // T & c & P & T' & c' & bad' is unsat
        if (m_k > 0 && start_state == nullptr && m_overSequence->IsEmpty(m_k)) {
            m_overSequence->SetInvariantLevel(-1);
            return true;
        }

        CreateTransSolver(m_k);

        while (start_state != nullptr) {
            LOG_L(m_log, 2, "State from StartSolver: ", CubeToStrShort(start_state->latches));
            LOG_L(m_log, 3, "State Detail: ", CubeToStr(start_state->latches));
            // A lifted bad cube can already meet I. Predecessors get the
            // same level -1 check through GetNewLevel below.
            int level = m_k - 1;
            if (m_abstr && !m_overSequence->IsBlockedByFrame(start_state->latches, 0)) level = -1;
            working_stack.emplace(start_state, level, true);

            while (!working_stack.empty()) {
                [[maybe_unused]] auto task_scope = m_log.Section("FC_Task");
                Task &task = working_stack.top();

                if (m_settings.restart && m_restart->RestartCheck()) {
                    LOG_L(m_log, 1, "Restarting...");
                    m_underSequence = UnderSequence();
                    while (working_stack.size() > 1) working_stack.pop();
                    m_restart->UpdateThreshold();
                    m_restart->ResetUcCounts();
                    continue;
                }

                if (!task.isLocated) {
                    task.frameLevel = GetNewLevel(task.state->latches, task.frameLevel + 1);
                    LOG_L(m_log, 3, "State get new Level ", task.frameLevel);
                }

                if (task.frameLevel >= m_k) {
                    working_stack.pop();
                    continue;
                }

                task.isLocated = false;

                if (task.frameLevel == (m_searchFromInitSucc ? 0 : -1)) {
                    if (m_abstr) {
                        if (CheckAbstractCex(*task.state)) return false;
                        // Keep concrete UCs and retry this frontier with new paths.
                        working_stack = {};
                        m_underSequence.Clear();
                        break;
                    }
                    // An innard can contradict the initial latches without a literal conflict.
                    if (!m_searchFromInitSucc && m_model.GetInnards().empty()) {
                        m_lastState = task.state;
                        return false;
                    } else if (CheckInit(task.state)) {
                        return false;
                    } else
                        continue;
                }
                LOG_L(m_log, 2, "SAT Check on Frame: ", task.frameLevel);
                LOG_L(m_log, 2, "From State: ", CubeToStrShort(task.state->latches));
                LOG_L(m_log, 3, "State Detail: ", CubeToStr(task.state->latches));
                Cube assumption(task.state->latches);
                OrderAssumption(assumption);
                GetPrimed(assumption);
                m_transSolvers[task.frameLevel]->SetTempDomainCOI(assumption);
                bool result = IsReachable(task.frameLevel, assumption, "SAT_R_Main");
                if (result) {
                    // Solver return SAT, get a new State, then continue
                    LOG_L(m_log, 2, "Result >>> SAT <<<");
                    auto p = GetInputAndState(task.frameLevel);
                    LOG_L(m_log, 3, "Input Detail: ", CubeToStr(p.first));
                    LOG_L(m_log, 3, "State Detail: ", CubeToStr(p.second));
                    GeneralizePredecessor(p, task.state);
                    std::shared_ptr<State> new_state =
                        std::make_shared<State>(task.state, p.first, p.second, task.state->depth + 1);
                    m_underSequence.Push(new_state);
                    if (m_settings.dt) task.state->HasSucc();
                    LOG_L(m_log, 3, "Get State: ", CubeToStrShort(new_state->latches));
                    LOG_L(m_log, 3, "State Detail: ", CubeToStr(new_state->latches));
                    int new_frame_level = GetNewLevel(new_state->latches);
                    working_stack.emplace(new_state, new_frame_level, true);
                } else {
                    // Solver return UNSAT, get uc, then continue
                    LOG_L(m_log, 2, "Result >>> UNSAT <<<");
                    auto uc = GetAndValidateCore(task.frameLevel, task.state->latches);
                    LOG_L(m_log, 3, "Get UC: ", CubeToStr(uc));
                    Generalize(uc, task.frameLevel);
                    LOG_L(m_log, 2, "Get Generalized UC: ", CubeToStr(uc));
                    AddUnsatisfiableCore(uc, task.frameLevel + 1, true);
                    if (m_settings.dt) task.state->HasUC();
                    task.frameLevel = PropagateUp(uc, task.frameLevel + 1);
                    LOG_L(m_log, 3, m_overSequence->FramesInfo());
                }
            } // end while (!workingStack.empty())
            start_state = EnumerateStartState();
        }

        // inv
        m_invSolver = std::make_shared<SATSolver>(m_model, MCSATSolver::cadical);
        if (!m_model.GetInnards().empty()) m_invSolver->AddTrans();
        if (!m_searchFromInitSucc) IsInvariant(0);
        for (int i = 0; i < m_k; ++i) {
            // propagation
            if (i >= m_minUpdateLevel) {
                auto lemma_ids = m_overSequence->FrameIds(i);
                for (auto lemma_id : lemma_ids) {
                    if (m_overSequence->Contains(lemma_id, i + 1)) continue; // propagated
                    // Propagate can grow the lemma vector. Only the ID stays valid.
                    if (Propagate(m_overSequence->CubeOf(lemma_id), i))
                        m_branching->Update(m_overSequence->CubeOf(lemma_id));
                }
            }

            // invariant check
            if (IsInvariant(i + 1)) {
                LOG_L(m_log, 1, "Proof at Frame ", i + 1);
                LOG_L(m_log, 1, m_overSequence->FramesInfo());
                m_overSequence->SetInvariantLevel(i);
                return true;
            }
        }

        LOG_L(m_log, 1, m_overSequence->FramesInfo());
        LOG_L(m_log, 3, m_overSequence->FramesDetail());
        InitializeStartSolver();

        m_k++;
        m_restart->ResetUcCounts();
        LOG_L(m_log, 2, "\nNew Frame Added");
    }
}


void FCAR::Init() {
    [[maybe_unused]] auto init_scope = m_log.Section("FC_Init");

    // start solver search state in frame k
    m_k = 1;

    if (m_searchFromInitSucc) {
        m_initStateImplyBad = IsInitStateImplyBad();
        if (!m_initStateImplyBad)
            LOG_L(m_log, 1, "Initial state does not imply bad");
    }

    // initial states
    Cube init_latches;
    if (m_customInit.empty())
        init_latches = m_model.GetInitialState();
    else
        init_latches = m_customInit;
    m_initialState = std::make_shared<State>(nullptr, Cube{}, init_latches, 0);

    m_overSequence = std::make_shared<OverSequenceSet>();
    m_underSequence = UnderSequence();
    m_branching = std::make_shared<Branching>(m_settings.branching);
    m_litOrder.branching = m_branching;
    m_transSolvers.clear();
    m_lastState = nullptr;

    CreateTransSolver(0);

    if ((m_settings.abstrTrans || (m_settings.abstrConstr && !m_model.GetConstraints().empty())) &&
        m_model.GetPropKind() == Model::PropKind::Safety) {
        m_abstr = std::make_unique<LocalAbstr>(m_model, m_settings, m_log);
        if (m_abstr->FullyConcrete()) m_abstr.reset();
    }

    // lift
    m_liftSolver = std::make_shared<SATSolver>(m_model, m_settings.solver);
    if (m_settings.satSolveInDomain) m_liftSolver->SetSolveInDomain();
    m_liftSolver->AddTrans();
    m_liftSolver->SetDomainCOI(LiftConstraints());

    InitializeStartSolver();
    InitializeBadLiftSolver();

    m_restart.reset(new Restart(m_settings));

    // initialize frame 0
    for (Lit l : m_initialState->latches) {
        Cube uc{~l};
        m_transSolvers[0]->AddUC(uc);
        m_overSequence->Insert(uc, 0);

        if (m_searchFromInitSucc && !m_initStateImplyBad)
            m_transSolvers[0]->AddBad();
    }

    m_initialized = true;
}


void FCAR::CreateTransSolver(int k) {
    while (m_transSolvers.size() <= k) {
        // O_i & T & c & s'
        m_transSolvers.emplace_back(std::make_shared<SATSolver>(m_model, m_settings.solver));
        if (m_settings.satSolveInDomain) m_transSolvers.back()->SetSolveInDomain();
        m_transSolvers.back()->AddTrans();
        m_transSolvers.back()->AddConstraints();
        if (m_settings.solveInProperty && k > 0) m_transSolvers.back()->AddProperty();
        // liveness loop refutation: T = T & ( W <-> W' )
        if (m_loopRefuting)
            m_transSolvers.back()->AddWallConstraints(m_walls);
    }
}


void FCAR::Reset() {
    m_underSequence.Clear();
    m_lastState = nullptr;
    m_cexTrace.clear();

    InitializeStartSolver();
    InitializeBadLiftSolver();
    // add exist lemma
    auto frame_i = m_overSequence->FrameToFrame(m_k);
    for (auto l : frame_i) m_startSolver->AddUC(l);
}


void FCAR::InitializeStartSolver() {
    if (m_settings.searchFromBadPred) {
        // s & T & c & P & T' & c' & bad'
        m_startSolver = std::make_shared<SATSolver>(m_model, MCSATSolver::cadical);
        m_startSolver->AddTrans();
        m_startSolver->AddConstraints();
        m_startSolver->AddTransK(1);
        m_startSolver->AddBadk(1);
        m_startSolver->AddProperty();
        m_startSolver->AddConstraintsK(1);
    } else {
        // s & c & bad
        m_startSolver = std::make_shared<SATSolver>(m_model, m_settings.solver);
        if (m_settings.satSolveInDomain &&
            m_shoals.empty() && m_dead.empty() && m_walls.empty()) {
            m_startSolver->SetSolveInDomain();
        }
        m_startSolver->AddTrans();
        m_startSolver->AddConstraints();
        if (m_loopRefuting) {
            for (auto lit : m_initialState->latches) m_startSolver->AddClause({lit});
        } else {
            m_startSolver->AddBad();
        }
        m_startSolver->SetDomainCOI(m_model.GetConstraints());
        m_startSolver->SetDomainCOI({m_model.GetBad()});
        // liveness: T = T & !C'
        //           T = T & ( W <-> W' )
        m_startSolver->AddShoalConstraints(m_shoals, m_dead);
        m_startSolver->AddWallConstraints(m_walls);
    }
}


const Cube &FCAR::LiftConstraints() const {
    return m_abstr ? m_abstr->GetConstraints() : m_model.GetConstraints();
}

bool FCAR::CheckAbstractCex(const State &start) {
    const size_t previous = LiftConstraints().size();
    if (m_abstr->CheckAndRefine(m_initialState->latches, start, m_cexTrace)) return true;
    if (m_abstr->FullyConcrete()) m_abstr.reset();
    if (LiftConstraints().size() != previous) {
        m_liftSolver->SetDomainCOI(LiftConstraints());
        m_badLiftSolver->SetDomainCOI(LiftConstraints());
    }
    return false;
}

void FCAR::InitializeBadLiftSolver() {
    if (m_settings.searchFromBadPred) {
        // bad predecessor lift
        m_badLiftSolver = std::make_shared<SATSolver>(m_model, MCSATSolver::cadical);
        m_badLiftSolver->AddTrans();
        m_badLiftSolver->AddTransK(1);
        m_shoalsLabels.clear();
        m_wallsLabels.clear();
        return;
    }

    // bad lift
    m_badLiftSolver = std::make_shared<SATSolver>(m_model, m_settings.solver);
    if (m_settings.satSolveInDomain &&
        m_shoals.empty() && m_dead.empty() && m_walls.empty()) {
        m_badLiftSolver->SetSolveInDomain();
    }
    m_badLiftSolver->AddTrans();
    m_badLiftSolver->SetDomainCOI(LiftConstraints());
    m_badLiftSolver->SetDomainCOI({m_model.GetBad()});
    m_shoalsLabels = m_badLiftSolver->AddShoalConstraintsAsLabels(m_shoals, m_dead);
    m_wallsLabels = m_badLiftSolver->AddWallConstraintsAsLabels(m_walls);
}


bool FCAR::AddUnsatisfiableCore(const Cube &uc, int frameLevel, bool fromCTR) {
    [[maybe_unused]] auto scoped = m_log.Section("DS_AddUC");
    m_restart->UcCountsPlus1();
    auto insert_res = m_overSequence->Insert(uc, frameLevel);
    if (!insert_res.inserted) return false;

    m_transSolvers[frameLevel]->AddUC(insert_res.cube);

    if (frameLevel == m_k) {
        m_startSolver->AddUC(insert_res.cube);
    }
    if (frameLevel < m_minUpdateLevel) {
        m_minUpdateLevel = frameLevel;
    }

    if (fromCTR && m_settings.activeLemmaLearning) {
        ActiveLemmaLearning(insert_res.refId);
    }

    return true;
}


void FCAR::ActiveLemmaLearning(OverSequenceSet::RefId newRef) {
    auto ancestor_chain = m_overSequence->GetAncestorRefs(newRef);
    if (ancestor_chain.empty()) return;

    auto hot_spots = FindHotSpots(ancestor_chain);
    for (auto ref : hot_spots) {
        if (!m_overSequence->Alive(ref) ||
            m_overSequence->Reachable(ref)) {
            continue;
        }

        m_overSequence->ResetRefineCountSinceALL(ref);
        auto status = ActiveProve(ref);

        if (status == ALLProveStatus::Reachable) {
            m_overSequence->MarkReachableChain(ref);
            continue;
        }
        if (status != ALLProveStatus::Proved) {
            continue;
        }
        if (!m_overSequence->Alive(ref)) continue;

        Cube cube = m_overSequence->CubeOfRef(ref);
        int level = m_overSequence->LevelOfRef(ref);
        PropagateUp(cube, level);
    }
}


std::vector<OverSequenceSet::RefId> FCAR::FindHotSpots(const std::vector<OverSequenceSet::RefId> &ancestorChain) {
    std::vector<OverSequenceSet::RefId> hot_spots;
    for (auto ref : ancestorChain) {
        if (m_overSequence->Reachable(ref)) break;
        if (m_overSequence->RefineCountSinceALL(ref) >= m_settings.allThreshold) {
            hot_spots.emplace_back(ref);
        }
    }
    std::reverse(hot_spots.begin(), hot_spots.end());
    return hot_spots;
}


FCAR::ALLProveStatus FCAR::ActiveProve(OverSequenceSet::RefId targetRef) {
    int attempts_left = m_settings.allMaxStates;

    while (true) {
        if (!m_overSequence->Alive(targetRef)) return ALLProveStatus::Invalidated;

        int goal_level = m_overSequence->LevelOfRef(targetRef);
        if (goal_level < 1 || goal_level >= static_cast<int>(m_transSolvers.size())) {
            return ALLProveStatus::Invalidated;
        }

        Cube goal_cube = m_overSequence->CubeOfRef(targetRef);

        if (!m_overSequence->HasCTPPreds(targetRef)) {
            Cube assumption(goal_cube);
            OrderAssumption(assumption);
            GetPrimed(assumption);
            m_transSolvers[goal_level]->SetTempDomainCOI(assumption);

            if (!IsReachable(goal_level, assumption, "SAT_FC_ALL_Target")) {
                return ALLProveStatus::Proved;
            }
            if (attempts_left <= 0) return ALLProveStatus::Bailout;

            auto pred = GetInputAndState(goal_level);
            auto succ_state = std::make_shared<State>(nullptr, Cube{}, goal_cube, 0);
            GeneralizePredecessor(pred, succ_state);
            m_overSequence->PushCTPPred(targetRef, pred.second, goal_level);
        }

        if (attempts_left <= 0) return ALLProveStatus::Bailout;

        Cube ctp_cube;
        int ctp_level = -1;
        if (!m_overSequence->PopCTPPred(targetRef, ctp_cube, ctp_level)) {
            continue;
        }
        attempts_left--;

        if (ctp_level < 1 || ctp_level >= static_cast<int>(m_transSolvers.size())) {
            return ALLProveStatus::Invalidated;
        }
        if (m_overSequence->IsBlockedByFrame(ctp_cube, ctp_level)) {
            continue;
        }

        Cube assumption(ctp_cube);
        OrderAssumption(assumption);
        GetPrimed(assumption);
        m_transSolvers[ctp_level - 1]->SetTempDomainCOI(assumption);

        if (!IsReachable(ctp_level - 1, assumption, "SAT_FC_ALL_CTP")) {
            auto core = GetAndValidateCore(ctp_level - 1, ctp_cube);
            Generalize(core, ctp_level - 1, 0);
            AddUnsatisfiableCore(core, ctp_level);
            PropagateUp(core, ctp_level);
            continue;
        }

        if (ctp_level == 1) return ALLProveStatus::Reachable;

        m_overSequence->PushCTPPred(targetRef, ctp_cube, ctp_level);

        auto pred = GetInputAndState(ctp_level - 1);
        auto succ_state = std::make_shared<State>(nullptr, Cube{}, ctp_cube, 0);
        GeneralizePredecessor(pred, succ_state);
        m_overSequence->PushCTPPred(targetRef, pred.second, ctp_level - 1);
    }
}


std::shared_ptr<State> FCAR::EnumerateStartState() {
    [[maybe_unused]] auto scoped = m_log.Section("FC_StartEnum");
    bool sat = false;
    {
        [[maybe_unused]] auto sat_scope = m_log.Section("SAT_Start");
        sat = m_startSolver->Solve();
    }
    if (sat) {
        if (m_loopRefuting) {
            std::shared_ptr<State> bad_state(new State(nullptr, {}, m_customInit, 0));
            return bad_state;
        }

        auto p = m_startSolver->GetAssignment(false);

        if (m_settings.searchFromBadPred) {
            // start state is the predecessor of a bad state
            Cube inputs_prime;
            for (int i : m_model.GetPropertyCOIInputs()) {
                Lit i_p = m_model.EnsurePrimeK(MkLit(i), 1);
                if (m_startSolver->GetModel(VarOf(i_p)) == T_TRUE)
                    inputs_prime.push_back(i_p);
                else if (m_startSolver->GetModel(VarOf(i_p)) == T_FALSE)
                    inputs_prime.push_back(~i_p);
            }

            // (p) & input & T & input' & T' -> (bad' & c' & c)
            // (p) & input & T & input' & T' & (!bad' | !c' | !c) is unsat
            Cube partial_latch = p.second;

            // (!bad' | !c' | !c)
            Clause cls;
            cls.push_back(~m_model.EnsurePrimeK(m_model.GetBad(), 1));
            for (auto cons : LiftConstraints())
                cls.push_back(~m_model.EnsurePrimeK(cons, 1));
            for (auto cons : LiftConstraints())
                cls.push_back(~cons);
            m_badLiftSolver->AddTempClause(cls);

            int gen_tried = 0;

            while (true) {
                Cube assumption;
                std::copy(partial_latch.begin(), partial_latch.end(), std::back_inserter(assumption));
                OrderAssumption(assumption);

                if (gen_tried == 1) std::reverse(assumption.begin(), assumption.end());
                if (gen_tried > 1) std::random_shuffle(assumption.begin(), assumption.end());
                gen_tried++;

                std::copy(p.first.begin(), p.first.end(), std::back_inserter(assumption));
                std::copy(inputs_prime.begin(), inputs_prime.end(), std::back_inserter(assumption));

                bool res;
                {
                    [[maybe_unused]] auto sat_bad_pred = m_log.Section("SAT_BadLift");
                    res = m_badLiftSolver->Solve(assumption);
                }
                assert(!res);
                Cube temp_p = GetUnsatAssumption(m_badLiftSolver, partial_latch);
                if (temp_p.size() >= partial_latch.size())
                    break;
                else {
                    partial_latch.swap(temp_p);
                }
            }
            m_badLiftSolver->ReleaseTempClause();
            p.second = partial_latch;

            Cube inputs_bad;
            for (int i : m_model.GetPropertyCOIInputs()) {
                Lit i_p = m_model.EnsurePrimeK(MkLit(i), 1);
                if (m_startSolver->GetModel(VarOf(i_p)) == T_TRUE)
                    inputs_bad.push_back(MkLit(i));
                else if (m_startSolver->GetModel(VarOf(i_p)) == T_FALSE)
                    inputs_bad.push_back(~MkLit(i));
            }
            std::shared_ptr<State> bad_state(new State(nullptr, inputs_bad, Cube(), 0));
            std::shared_ptr<State> bad_pred_state(new State(bad_state, p.first, p.second, 0));
            return bad_pred_state;
        } else {
            // start state is a bad state
            // (p) -> (bad & c)
            // (p) & (!bad | !c) is unsat
            Cube partial_latch = p.second;
            LOG_L(m_log, 3, "Bad State Latches Before Lifting: ", CubeToStr(partial_latch));

            // (!bad | !c)
            Clause cls;
            cls.push_back(~m_model.GetBad());
            for (auto cons : LiftConstraints())
                cls.push_back(~cons);
            for (auto l : m_shoalsLabels) cls.push_back(~l);
            for (auto l : m_wallsLabels) cls.push_back(~l);
            m_badLiftSolver->AddTempClause(cls);
            LOG_L(m_log, 3, "lift assume: ", CubeToStr(cls));

            int gen_tried = 0;

            while (true) {
                Cube assumption;
                std::copy(partial_latch.begin(), partial_latch.end(), std::back_inserter(assumption));
                OrderAssumption(assumption);

                if (gen_tried == 1) std::reverse(assumption.begin(), assumption.end());
                if (gen_tried > 1) std::random_shuffle(assumption.begin(), assumption.end());
                gen_tried++;

                std::copy(p.first.begin(), p.first.end(), std::back_inserter(assumption));

                bool res;
                {
                    [[maybe_unused]] auto sat_bad_pred = m_log.Section("SAT_BadLift");
                    res = m_badLiftSolver->Solve(assumption);
                }
                assert(!res);
                Cube temp_p = GetUnsatAssumption(m_badLiftSolver, partial_latch);
                if (temp_p.size() >= partial_latch.size())
                    break;
                else {
                    partial_latch.swap(temp_p);
                }
            }
            m_badLiftSolver->ReleaseTempClause();
            p.second = partial_latch;

            std::shared_ptr<State> bad_state(new State(nullptr, p.first, p.second, 0));
            return bad_state;
        }
    } else {
        return nullptr;
    }
}


int FCAR::GetNewLevel(const Cube &states, int start) {
    [[maybe_unused]] auto scoped = m_log.Section("FC_GetNewLevel");
    if (m_searchFromInitSucc) start = (start == 0) ? 1 : start;

    for (int i = start; i <= m_k; i++) {
        if (!m_overSequence->IsBlockedByFrame(states, i)) {
            return i - 1;
        }
    }

    return m_k;
}


bool FCAR::IsInvariant(int frameLevel) {
    [[maybe_unused]] auto scoped = m_log.Section("FC_Invariant");
    Frame frame_i = m_overSequence->FrameToFrame(frameLevel);

    if (frameLevel < m_minUpdateLevel) {
        AddConstraintOr(frame_i);
        return false;
    }

    Lit and_constraint = AddConstraintAnd(frame_i);
    bool result;
    {
        [[maybe_unused]] auto sat_inv = m_log.Section("SAT_Inv");
        result = !m_invSolver->Solve(Cube{and_constraint});
    }
    m_invSolver->AddClause(Cube{~and_constraint});
    AddConstraintOr(frame_i);

    return result;
}


// ================================================================================
// @brief: add constraint | O_i
// @input:
// @output:
// ================================================================================
void FCAR::AddConstraintOr(const Frame &f) {
    Cube cls;
    for (const Cube &frame_cube : f) {
        Var flag = m_invSolver->GetNewVar();
        Lit flag_lit = MkLit(flag);
        cls.push_back(flag_lit);
        for (size_t i = 0; i < frame_cube.size(); i++) {
            m_invSolver->AddClause(Cube{~flag_lit, frame_cube[i]});
        }
    }
    m_invSolver->AddClause(cls);
}


// ================================================================================
// @brief: add constraint & !O_i
// @input:
// @output:
// ================================================================================
Lit FCAR::AddConstraintAnd(const Frame &f) {
    Var flag = m_invSolver->GetNewVar();
    Lit flag_lit = MkLit(flag);
    for (const Cube &frame_cube : f) {
        Cube cls;
        for (size_t i = 0; i < frame_cube.size(); i++) {
            cls.push_back(~frame_cube[i]);
        }
        cls.push_back(~flag_lit);
        m_invSolver->AddClause(cls);
    }
    return flag_lit;
}


// ================================================================================
// @brief: s & input & T -> (t' & c)  =>  (s) & input & T & (!t' | !c) is unsat
// @input: pair<input, latch>
// @output: pair<input, partial latch>
// ================================================================================
void FCAR::GeneralizePredecessor(std::pair<Cube, Cube> &s, const std::shared_ptr<State> &t) {
    [[maybe_unused]] auto scoped = m_log.Section("FC_GenPred");
    Cube &partial_latch = s.second;

    // (!t' | !c)
    Clause cls;
    cls.reserve(t->latches.size());
    for (auto l : t->latches) {
        cls.emplace_back(~m_model.LookupPrime(l));
    }
    if (m_abstr) m_abstr->FilterNext(cls);
    for (auto cons : LiftConstraints()) cls.push_back(~cons);
    if (cls.empty()) {
        partial_latch.clear();
        return;
    }
    m_liftSolver->AddTempClause(cls);
    m_liftSolver->SetTempDomainCOI(cls);
    int gen_tried = 0;

    while (true) {
        Cube assumption;
        std::copy(partial_latch.begin(), partial_latch.end(), std::back_inserter(assumption));
        OrderAssumption(assumption);

        if (gen_tried == 1) std::reverse(assumption.begin(), assumption.end());
        if (gen_tried > 1) std::random_shuffle(assumption.begin(), assumption.end());
        gen_tried++;

        std::copy(s.first.begin(), s.first.end(), std::back_inserter(assumption));

        bool res;
        {
            [[maybe_unused]] auto sat_lift = m_log.Section("SAT_Lift");
            res = m_liftSolver->Solve(assumption);
        }
        assert(!res);
        Cube temp_p = GetUnsatAssumption(m_liftSolver, partial_latch);
        if (temp_p.empty()) {
            if (m_abstr) partial_latch.clear();
            break;
        }
        if (temp_p.size() >= partial_latch.size())
            break;
        else {
            partial_latch.swap(temp_p);
        }
    }
    m_liftSolver->ReleaseTempClause();
}


// ================================================================================
// @brief: counter-example to generalization
// @input:
// @output:
// ================================================================================
void FCAR::Generalize(Cube &uc, int frameLvl, int recLvl) {
    [[maybe_unused]] auto setup_scope = m_log.Section("FC_Gen_Set");
    std::unordered_set<Lit, LitHash> required_lits;

    Cube uc_parent;
    m_overSequence->GetParentCube(uc, frameLvl, uc_parent);

    if (m_settings.referSkipping)
        for (auto b : uc_parent) required_lits.emplace(b);
    std::vector<Cube> failed_ctses;
    bool limited_attempts = m_settings.genMaxFail > 0;
    int attempts = m_settings.genMaxFail;
    OrderAssumption(uc);
    setup_scope = m_log.Section("FC_Gen_Loop");
    for (int i = uc.size() - 1; i >= 0; i--) {
        if (uc.size() < 2) break;
        if (required_lits.find(uc.at(i)) != required_lits.end()) continue;
        [[maybe_unused]] auto iter_scope = m_log.Section("FC_Gen_Try");
        Cube temp_uc;
        temp_uc.reserve(uc.size());
        for (auto ll : uc)
            if (ll != uc.at(i)) temp_uc.emplace_back(ll);
        if (Down(temp_uc, frameLvl, recLvl, failed_ctses)) {
            uc.swap(temp_uc);
            i = uc.size();
            if (limited_attempts) attempts = m_settings.genMaxFail;
        } else {
            if (limited_attempts && --attempts == 0) break;
            required_lits.emplace(uc.at(i));
        }
    }
    setup_scope = m_log.Section("FC_Gen_Post");

    std::sort(uc.begin(), uc.end());
    if (uc.size() <= uc_parent.size() || frameLvl == 0) {
        m_branching->Update(uc);
    }
}


bool FCAR::Down(Cube &uc, int frameLvl, int recLvl, std::vector<Cube> &failedCtses) {
    [[maybe_unused]] auto down_setup = m_log.Section("FC_Dn_Set");
    int ctgs = 0;
    LOG_L(m_log, 3, "Down:", CubeToStr(uc));
    Cube assumption(uc);
    GetPrimed(assumption);
    std::shared_ptr<State> p_ucs(new State(nullptr, Cube(), uc, 0));
    down_setup = m_log.Section("FC_Dn_Loop");
    while (true) {
        m_transSolvers[frameLvl]->SetTempDomainCOI(assumption);
        // F_i & T & temp_uc'
        if (!IsReachable(frameLvl, assumption, "SAT_R_Down")) {
            uc = GetAndValidateCore(frameLvl, uc);
            return true;
        }

        if (recLvl >= m_settings.ctgMaxRecursionDepth ||
            ctgs >= m_settings.ctgMaxCTG ||
            frameLvl < 1) {
            return false;
        }

        [[maybe_unused]] auto ctg_scope = m_log.Section("FC_Dn_CTG");
        auto p = GetInputAndState(frameLvl);
        GeneralizePredecessor(p, p_ucs);
        std::shared_ptr<State> ctg_state(new State(nullptr, p.first, p.second, 0));

        if (DownHasFailed(ctg_state->latches, failedCtses)) return false;

        int block_limit = m_settings.ctgMaxBlocks;
        if (ExCTGBlock(ctg_state, frameLvl - 1, recLvl + 1, failedCtses, block_limit)) {
            ctgs++;
        } else {
            failedCtses.emplace_back(ctg_state->latches);
            return false;
        }
    }
}


bool FCAR::ExCTGBlock(std::shared_ptr<State> cts, int frameLvl, int recLvl, std::vector<Cube> &failedCtses, int blockLimit) {
    // F_i & T & cts'
    LOG_L(m_log, 3, "Try cts:", CubeToStr(cts->latches));
    Cube cts_ass(cts->latches);
    OrderAssumption(cts_ass);
    GetPrimed(cts_ass);

    while (true) {
        m_transSolvers[frameLvl]->SetTempDomainCOI(cts_ass);
        if (!IsReachable(frameLvl, cts_ass, "SAT_R_CTS_B")) {
            auto uc_cts = GetAndValidateCore(frameLvl, cts->latches);
            LOG_L(m_log, 3, "CTG Get UC:", CubeToStr(uc_cts));
            Generalize(uc_cts, frameLvl, recLvl + 1);
            LOG_L(m_log, 3, "CTG Get Generalized UC:", CubeToStr(uc_cts));
            AddUnsatisfiableCore(uc_cts, frameLvl + 1);
            PropagateUp(uc_cts, frameLvl + 1);
            return true;
        }

        if (frameLvl <= 0 || blockLimit <= 1) return false;

        auto p = GetInputAndState(frameLvl);
        GeneralizePredecessor(p, cts);
        std::shared_ptr<State> pre_cts(new State(nullptr, p.first, p.second, 0));
        if (DownHasFailed(pre_cts->latches, failedCtses)) return false;

        if (!ExCTGBlock(pre_cts, frameLvl - 1, recLvl, failedCtses, blockLimit - 1)) {
            failedCtses.emplace_back(cts->latches);
            return false;
        }
    }
}


bool FCAR::DownHasFailed(const Cube &s, const std::vector<Cube> &failedCtses) {
    LitSet s_set;
    s_set.NewSet(s);
    for (const auto &f : failedCtses) {
        // if f->s , return true
        if (SubsumeSet(f, s_set)) return true;
    }
    return false;
}


bool FCAR::ImmediateSatisfiable() {
    [[maybe_unused]] auto scoped = m_log.Section("FC_InitSat");
    // skip when searching from init successor
    if (m_searchFromInitSucc) return false;

    auto slv = std::make_unique<SATSolver>(m_model, MCSATSolver::cadical);
    slv->AddTrans();
    slv->AddConstraints();
    slv->AddShoalConstraints(m_shoals, m_dead);
    slv->AddWallConstraints(m_walls);
    for (auto i : m_model.GetInitialState()) {
        slv->AddClause(Cube{i});
    }
    Cube assumptions = Cube{m_model.GetBad()};
    bool sat = slv->Solve(assumptions);
    if (sat) {
        auto p = slv->GetAssignment(false);
        m_lastState = std::make_shared<State>(nullptr, p.first, p.second, 0);
        return true;
    } else if (m_settings.searchFromBadPred) {
        slv->AddTransK(1);
        slv->AddConstraintsK(1);
        slv->AddBadk(1);
        sat = slv->Solve(Cube{});
        if (sat) {
            Cube inputs_bad;
            for (int i : m_model.GetPropertyCOIInputs()) {
                Lit i_p = m_model.EnsurePrimeK(MkLit(i), 1);
                if (slv->GetModel(VarOf(i_p)) == T_TRUE)
                    inputs_bad.push_back(MkLit(i));
                else if (slv->GetModel(VarOf(i_p)) == T_FALSE)
                    inputs_bad.push_back(~MkLit(i));
            }
            std::shared_ptr<State> bad_state(new State(nullptr, inputs_bad, Cube(), 0));
            auto p = slv->GetAssignment(false);
            m_lastState = std::make_shared<State>(bad_state, p.first, p.second, 0);
            return true;
        }
    }
    return false;
}


bool FCAR::CheckInit(std::shared_ptr<State> s) {
    [[maybe_unused]] auto scoped = m_log.Section("FC_InitChk");

    LOG_L(m_log, 2, "SAT Check Init ");
    LOG_L(m_log, 2, "From State: ", CubeToStrShort(s->latches));
    LOG_L(m_log, 3, "State Detail: ", CubeToStr(s->latches));
    Cube assumption(s->latches);
    OrderAssumption(assumption);
    if (m_searchFromInitSucc) GetPrimed(assumption);
    m_transSolvers[0]->SetTempDomainCOI(assumption);
    bool result = IsReachable(0, assumption, "SAT_R_Init");
    if (result) {
        // Solver return SAT
        LOG_L(m_log, 2, "Result >>> SAT <<<");
        if (m_searchFromInitSucc) {
            auto p = m_transSolvers[0]->GetAssignment(false);
            m_initialState->inputs = p.first;
            m_initialState->latches = p.second;
            m_initialState->preState = s;
            m_lastState = m_initialState;
        } else {
            m_lastState = s;
        }
        return true;
    } else {
        // Solver return UNSAT, get uc, refine frame 0
        LOG_L(m_log, 2, "Result >>> UNSAT <<<");
        Cube uc;
        if (m_searchFromInitSucc)
            uc = GetAndValidateCore(0, s->latches);
        else
            uc = GetUnsatAssumption(m_transSolvers[0], assumption);
        OrderAssumption(uc);

        // Generalization
        std::unordered_set<Lit, LitHash> required_lits;
        for (int i = uc.size() - 1; i >= 0; i--) {
            if (uc.size() < 3) break;
            if (required_lits.find(uc.at(i)) != required_lits.end()) continue;
            assumption.clear();
            for (auto ll : uc)
                if (ll != uc.at(i)) assumption.emplace_back(ll);
            if (m_searchFromInitSucc) {
                GetPrimed(assumption);
            }
            bool result = IsReachable(0, assumption, "SAT_R_Init");
            if (!result) {
                Cube new_uc;
                if (m_searchFromInitSucc)
                    new_uc = GetAndValidateCore(0, uc);
                else
                    new_uc = GetUnsatAssumption(m_transSolvers[0], assumption);
                uc.swap(new_uc);
                i = uc.size();
            } else {
                required_lits.emplace(uc.at(i));
            }
        }
        std::sort(uc.begin(), uc.end());
        LOG_L(m_log, 2, "Get UC: ", CubeToStr(uc));
        if (m_searchFromInitSucc) {
            AddUnsatisfiableCore(uc, 1);
            PropagateUp(uc, 1);
        } else {
            AddUnsatisfiableCore(uc, 0);
            PropagateUp(uc, 0);
        }
        LOG_L(m_log, 3, "Frames: ", m_overSequence->FramesInfo());
        return false;
    }
}


bool FCAR::Propagate(const Cube &c, int lvl) {
    [[maybe_unused]] auto scoped = m_log.Section("FC_Prop");
    bool result;
    Cube assumption(c);
    GetPrimed(assumption);
    m_transSolvers[lvl]->SetTempDomainCOI(assumption);
    if (!IsReachable(lvl, assumption, "SAT_R_Prop")) {
        auto uc = GetAndValidateCore(lvl, c);
        AddUnsatisfiableCore(uc, lvl + 1);
        result = true;
    } else {
        result = false;
    }
    return result;
}


int FCAR::PropagateUp(const Cube &c, int lvl) {
    [[maybe_unused]] auto scoped = m_log.Section("FC_PropUp");
    while (lvl < m_k) {
        if (Propagate(c, lvl))
            m_branching->Update(c);
        else
            break;
        lvl++;
    }
    return lvl;
}


bool FCAR::IsReachable(int lvl, const Cube &assumption, const std::string &label) {
    [[maybe_unused]] auto scoped = m_log.Section(label);
    return m_transSolvers[lvl]->Solve(assumption);
}


std::pair<Cube, Cube> FCAR::GetInputAndState(int lvl) {
    return m_transSolvers[lvl]->GetAssignment(false);
}


Cube FCAR::GetAndValidateCore(int lvl, const Cube &state) {
    [[maybe_unused]] auto scoped = m_log.Section("DS_UCore");
    Cube res;
    for (auto l : state) {
        Lit p = m_model.LookupPrime(l);
        if (m_transSolvers[lvl]->Failed(p))
            res.emplace_back(l);
    }
    if (res.size() == 0)
        res = state;
    return res;
}


Cube FCAR::GetUnsatAssumption(std::shared_ptr<SATSolver> solver, const Cube &assumptions) {
    [[maybe_unused]] auto scoped = m_log.Section("DS_UAssump");
    Cube res;
    for (auto a : assumptions) {
        if (solver->Failed(a))
            res.emplace_back(a);
    }
    return res;
}


void FCAR::BuildCEXTrace() {
    assert(m_checkResult == CheckResult::Unsafe);
    assert(m_lastState != nullptr);
    m_cexTrace.clear();

    auto state = m_lastState;
    while (state->preState != nullptr) {
        m_cexTrace.emplace_back(std::pair<Cube, Cube>(state->inputs, state->latches));
        state = state->preState;
    }
    m_cexTrace.emplace_back(std::pair<Cube, Cube>(state->inputs, state->latches));

    // Preserve choices for uninitialized latches and add fixed reset values.
    if (!m_cexTrace.empty()) {
        LitSet firstState;
        firstState.NewSet(m_cexTrace.front().second);
        for (Lit literal : m_initialState->latches) {
            assert(!firstState.Has(~literal));
            if (!firstState.Has(literal)) {
                m_cexTrace.front().second.push_back(literal);
                firstState.Insert(literal);
            }
        }
    }

    LOG_L(m_log, 3, "Build CEX Trace:");
    // simulate the concrete execution
    auto slv = std::make_shared<SATSolver>(m_model, MCSATSolver::minicore);
    slv->AddTrans();
    slv->AddConstraints();
    for (size_t i = 0; i + 1 < m_cexTrace.size(); ++i) {
        LOG_L(m_log, 3, "Inputs: ", CubeToStr(m_cexTrace[i].first));
        LOG_L(m_log, 3, "Latches: ", CubeToStr(m_cexTrace[i].second));
        Cube assumption = m_cexTrace[i].first;
        assumption.insert(assumption.end(),
                          m_cexTrace[i].second.begin(), m_cexTrace[i].second.end());
        bool sat = slv->Solve(assumption);
        assert(sat);
        // The first cube may omit free initial latches through generalization.
        if (i == 0) m_cexTrace.front().second = slv->GetAssignment(false).second;
        auto p = slv->GetAssignment(true);
#ifndef NDEBUG
        // Newly appended latches can follow innards in ID order but precede them here.
        LitSet actual;
        actual.NewSet(p.second);
        assert(SubsumeSet(m_cexTrace[i + 1].second, actual));
#endif
        // Retain the input completion used to compute these successor latches.
        m_cexTrace[i].first = std::move(p.first);
        m_cexTrace[i + 1].second = std::move(p.second);
    }
    LOG_L(m_log, 3, "Inputs: ", CubeToStr(m_cexTrace.back().first));
    LOG_L(m_log, 3, "Latches: ", CubeToStr(m_cexTrace.back().second));
}


std::vector<std::pair<Cube, Cube>> FCAR::GetCexTrace() {
    assert(m_checkResult == CheckResult::Unsafe);
    if (m_cexTrace.empty()) BuildCEXTrace();

    return m_cexTrace;
}


FrameList FCAR::GetInv() {
    FrameList inv;
    if (!m_overSequence) return inv;
    int lvl = m_overSequence->GetInvariantLevel();
    if (lvl < 0) return inv;
    for (int i = m_searchFromInitSucc ? 1 : 0; i <= lvl; ++i) {
        inv.emplace_back(m_overSequence->FrameToFrame(i));
    }
    LOG_L(m_log, 3, "Get Invariant:\n", m_overSequence->FramesDetail());
    return inv;
}


void FCAR::KLiveIncr() {
    Lit k_signal = ExtendKLive(m_model, m_transSolvers, m_liftSolver);

    // add init
    if (m_initialState) m_initialState->latches.emplace_back(~k_signal);
    Cube init_uc{k_signal};
    m_transSolvers[0]->AddUC(init_uc);
    if (m_overSequence) m_overSequence->Insert(init_uc, 0);

    // start solver will be reset
}


bool FCAR::IsInitStateImplyBad() {
    // init -> bad
    if (m_customInit.empty()) return false;
    auto slv = std::make_shared<SATSolver>(m_model, m_settings.solver);
    slv->AddTrans();
    slv->AddConstraints();
    Cube assumptions = m_customInit;
    assumptions.push_back(~m_model.GetBad());
    bool sat = slv->Solve(assumptions);
    return !sat;
}


} // namespace car
