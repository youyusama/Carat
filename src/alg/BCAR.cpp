#include "BCAR.h"
#include "WitnessBuilder.h"
#include <stack>
#include <string>

namespace car {
BCAR::BCAR(Settings settings,
           Model &model,
           Log &log) : m_settings(settings),
                       m_model(model),
                       m_log(log),
                       m_innOrder(model) {
    State::num_inputs = model.GetNumInputs();
    State::num_latches = model.GetNumLatches();
    m_lastState = nullptr;
}

CheckResult BCAR::Run() {
    signal(SIGINT, SignalHandler);

    if (Check())
        m_checkResult = CheckResult::Safe;
    else
        m_checkResult = CheckResult::Unsafe;

    m_log.PrintCustomStatistics();

    return m_checkResult;
}

void BCAR::RefineWitnessPropertyLit(WitnessBuilder &builder) const {
    std::vector<unsigned> frame_terms;
    if (m_overSequence) {
        int lvl = m_overSequence->GetInvariantLevel();
        if (lvl >= 0) {
            frame_terms.reserve(static_cast<size_t>(lvl) + 1);
            for (int i = 0; i <= lvl; ++i) {
                Frame frame = m_overSequence->FrameToFrame(i);
                std::vector<unsigned> cube_terms;
                cube_terms.reserve(frame.size());
                for (const Cube &cube : frame) {
                    cube_terms.push_back(builder.BuildCube(cube));
                }
                frame_terms.push_back(builder.BuildOr(cube_terms));
            }
        }
    }
    unsigned invariant_lit = frame_terms.empty() ? builder.TrueLit() : builder.BuildAnd(frame_terms);
    builder.SetPropertyLit(builder.BuildAnd({builder.GetPropertyLit(), invariant_lit}));
}


std::vector<std::pair<Cube, Cube>> BCAR::GetCexTrace() {
    assert(m_checkResult == CheckResult::Unsafe);
    if (m_cexTrace.empty()) BuildCEXTrace();

    return m_cexTrace;
}


void BCAR::BuildCEXTrace() {
    assert(m_checkResult == CheckResult::Unsafe);
    assert(m_lastState != nullptr);
    m_cexTrace.clear();

    std::vector<std::shared_ptr<State>> trace;
    std::shared_ptr<State> state = m_lastState;
    while (state != nullptr) {
        trace.push_back(state);
        state = state->preState;
    }
    std::reverse(trace.begin(), trace.end());
    for (int i = 0; i < trace.size() - 1; ++i) {
        m_cexTrace.emplace_back(std::pair<Cube, Cube>(trace[i + 1]->inputs, trace[i]->latches));
    }
}


void BCAR::InitializeBadSolver() {
    // bad & T & c
    m_badSolver = std::make_shared<SATSolver>(m_model, m_settings.solver);
    m_badSolver->AddTrans();
    m_badSolver->AddConstraints();
    m_badSolver->AddBad();
}


bool BCAR::Check() {
    [[maybe_unused]] auto check_scope = m_log.Section("FC_Check");

    Init();
    LOG_L(m_log, 2, "Initialized");

    if (!CheckBad(std::make_shared<State>(nullptr, Cube{}, Cube{}, 0))) {
        LOG_L(m_log, 1, "Bad State not reachable");
        m_overSequence->SetInvariantLevel(-1);
        return true;
    }

    if (ImmediateSatisfiable()) {
        LOG_L(m_log, 1, "Immediate Satisfiable");
        return false;
    }

    // main stage
    std::stack<Task> working_stack;
    while (true) {
        [[maybe_unused]] auto frame_scope = m_log.Section("FC_Frame");
        m_minUpdateLevel = m_k + 1;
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
        // The very first query is exactly I & T & constraints, before
        // learning any blocking clause. ImmediateSatisfiable already ruled
        // out a bad initial state. The empty frame denotes the false invariant.
        if (m_k == 0 && !start_state) {
            LOG_L(m_log, 1, "No legal initial transition");
            m_overSequence->SetInvariantLevel(0);
            return true;
        }

        while (start_state != nullptr) {
            LOG_L(m_log, 2, "State from StartSolver: ", CubeToStrShort(start_state->latches));
            LOG_L(m_log, 3, "State Detail: ", CubeToStr(start_state->latches));
            working_stack.emplace(start_state, m_k - 1, true);

            while (!working_stack.empty()) {
                [[maybe_unused]] auto task_scope = m_log.Section("FC_Task");
                Task &task = working_stack.top();

                if (m_settings.restart && m_restart->RestartCheck()) {
                    LOG_L(m_log, 1, "Restarting...");
                    m_underSequence = UnderSequence();
                    while (!working_stack.empty()) working_stack.pop();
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

                if (task.frameLevel == -1) {
                    if (CheckBad(task.state))
                        return false;
                    else
                        continue;
                }

                Cube assumption(task.state->latches);
                OrderAssumption(assumption);
                LOG_L(m_log, 2, "SAT Check on frame: ", task.frameLevel);
                LOG_L(m_log, 3, "From state: ", CubeToStr(task.state->latches));
                bool result = IsReachable(task.frameLevel, assumption, "SAT_BC_Main");
                if (result) {
                    // Solver return SAT, get a new State, then continue
                    LOG_L(m_log, 2, "Result >>> SAT <<<");
                    auto p = m_transSolvers[task.frameLevel]->GetAssignment(true);
                    auto new_state =
                        std::make_shared<State>(task.state, p.first, p.second, task.state->depth + 1);
                    LOG_L(m_log, 3, "Get state: ", CubeToStr(new_state->latches));
                    m_underSequence.Push(new_state);
                    if (m_settings.dt) task.state->HasSucc();
                    int new_frame_level = GetNewLevel(new_state->latches);
                    working_stack.emplace(new_state, new_frame_level, true);
                } else {
                    // Solver return UNSAT, get uc, then continue
                    LOG_L(m_log, 2, "Result >>> UNSAT <<<");
                    auto uc = GetUnsatAssumption(m_transSolvers[task.frameLevel], task.state->latches);
                    LOG_L(m_log, 3, "Get UC:", CubeToStr(uc));
                    Generalize(uc, task.frameLevel);
                    LOG_L(m_log, 2, "Get Generalized UC:", CubeToStr(uc));
                    AddUnsatisfiableCore(uc, task.frameLevel + 1, true);
                    if (m_settings.dt) task.state->HasUC();
                    task.frameLevel = PropagateUp(uc, task.frameLevel + 1);
                    LOG_L(m_log, 3, m_overSequence->FramesInfo());
                }
            }
            start_state = EnumerateStartState();
        }

        // inv
        m_invSolver = std::make_shared<SATSolver>(m_model, MCSATSolver::cadical);
        IsInvariant(0);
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
                LOG_L(m_log, 1, "Proof at frame ", i + 1);
                LOG_L(m_log, 1, m_overSequence->FramesInfo());
                m_overSequence->SetInvariantLevel(i);
                OverSequenceRefine(i);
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


void BCAR::Init() {
    [[maybe_unused]] auto init_scope = m_log.Section("FC_Init");

    m_k = 0;

    m_overSequence = std::make_shared<OverSequenceSet>();
    m_underSequence = UnderSequence();
    m_branching = std::make_shared<Branching>(m_settings.branching);
    m_litOrder.branching = m_branching;
    m_transSolvers.clear();
    m_lastState = nullptr;
    m_cexTrace.clear();

    // s & T & c & O_i'
    m_transSolvers.emplace_back(std::make_shared<SATSolver>(m_model, m_settings.solver));
    m_transSolvers[0]->AddTrans();
    m_transSolvers[0]->AddConstraints();
    InitializeStartSolver();
    InitializeBadSolver();

    m_restart.reset(new Restart(m_settings));
}


void BCAR::InitializeStartSolver() {
    // I & T & c
    m_startSolver = std::make_shared<SATSolver>(m_model, m_settings.solver);
    m_startSolver->AddTrans();
    m_startSolver->AddConstraints();
    for (auto l : m_model.GetInitialState()) {
        m_startSolver->AddClause({l});
    }
}


bool BCAR::AddUnsatisfiableCore(const Cube &uc, int frameLevel, bool fromCTR) {
    [[maybe_unused]] auto scoped = m_log.Section("DS_AddUC");
    m_restart->UcCountsPlus1();

    auto insert_res = m_overSequence->Insert(uc, frameLevel);
    if (!insert_res.inserted) return false;

    Cube puc(insert_res.cube);
    GetPrimed(puc);

    if (frameLevel >= m_transSolvers.size()) {
        m_transSolvers.emplace_back(std::make_shared<SATSolver>(m_model, m_settings.solver));
        m_transSolvers.back()->AddTrans();
        m_transSolvers.back()->AddConstraints();
        if (m_settings.solveInProperty) m_transSolvers.back()->AddProperty();
    }
    m_transSolvers[frameLevel]->AddUC(puc);

    if (frameLevel >= m_k) {
        m_startSolver->AddUC(puc);
    }
    if (frameLevel < m_minUpdateLevel) {
        m_minUpdateLevel = frameLevel;
    }

    if (fromCTR && m_settings.activeLemmaLearning) {
        ActiveLemmaLearning(insert_res.refId);
    }

    return true;
}


void BCAR::ActiveLemmaLearning(OverSequenceSet::RefId newRef) {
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


std::vector<OverSequenceSet::RefId> BCAR::FindHotSpots(const std::vector<OverSequenceSet::RefId> &ancestorChain) {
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


BCAR::ALLProveStatus BCAR::ActiveProve(OverSequenceSet::RefId targetRef) {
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

            if (!IsReachable(goal_level, assumption, "SAT_BC_ALL_Target")) {
                return ALLProveStatus::Proved;
            }
            if (attempts_left <= 0) return ALLProveStatus::Bailout;

            auto succ = m_transSolvers[goal_level]->GetAssignment(true);
            m_overSequence->PushCTPPred(targetRef, succ.second, goal_level);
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

        if (!IsReachable(ctp_level - 1, assumption, "SAT_BC_ALL_CTP")) {
            auto core = GetUnsatAssumption(m_transSolvers[ctp_level - 1], ctp_cube);
            Generalize(core, ctp_level - 1, 0);
            AddUnsatisfiableCore(core, ctp_level);
            PropagateUp(core, ctp_level);
            continue;
        }

        if (ctp_level == 1) return ALLProveStatus::Reachable;

        m_overSequence->PushCTPPred(targetRef, ctp_cube, ctp_level);

        auto succ = m_transSolvers[ctp_level - 1]->GetAssignment(true);
        m_overSequence->PushCTPPred(targetRef, succ.second, ctp_level - 1);
    }
}


bool BCAR::ImmediateSatisfiable() {
    [[maybe_unused]] auto imm_scope = m_log.Section("FC_ImmSAT");
    Cube assumptions;
    assumptions.push_back(m_model.GetBad());
    bool result = false;
    {
        [[maybe_unused]] auto sat_scope = m_log.Section("SAT_BC_Imm");
        result = m_startSolver->Solve(assumptions);
    }
    if (result) {
        // initial state
        auto init = m_startSolver->GetAssignment(false);
        auto init_state = std::make_shared<State>(nullptr, Cube{}, init.second, 0);
        // start state is a successor of initial state
        auto p = m_startSolver->GetAssignment(true);
        auto start_state = std::make_shared<State>(init_state, p.first, p.second, 1);
        m_lastState = start_state;
    }
    return result;
}


std::shared_ptr<State> BCAR::EnumerateStartState() {
    [[maybe_unused]] auto scoped = m_log.Section("FC_StartEnum");
    {
        [[maybe_unused]] auto sat_scope = m_log.Section("SAT_BC_Start");
        // The earlier immediate check assumed bad. Enumerate *all* starts.
        if (!m_startSolver->Solve(Cube{})) return nullptr;
    }

    // initial state
    auto init = m_startSolver->GetAssignment(false);
    auto init_state = std::make_shared<State>(nullptr, Cube{}, init.second, 0);
    // start state is a successor of initial state
    auto p = m_startSolver->GetAssignment(true);
    auto start_state = std::make_shared<State>(init_state, p.first, p.second, 1);
    return start_state;
}


void BCAR::OverSequenceRefine(int lvl) {
    [[maybe_unused]] auto refine_scope = m_log.Section("FC_Refine");
    // sometimes we have I & T & c & (O_0 | O_1 | ... | O_i+1)' is UNSAT,
    // but to output a correct witness,
    // we need I & c & (O_0 | O_1 | ... | O_i) is UNSAT.
    //         I & c & !P   is UNSAT.
    // get model s of I & c & (O_0 | O_1 | ... | O_i),
    // assert( s & T & c & (O_0 | O_1 | ... | O_i+1)' is UNSAT)
    // add uc to O_0 ... O_i

    // solver: I & c & (O_0 | O_1 | ... | O_i)
    std::shared_ptr<SATSolver> refine_solver = std::make_shared<SATSolver>(m_model, m_settings.solver);
    refine_solver->AddConstraints();
    for (auto l : m_model.GetInitialState()) refine_solver->AddClause({l});
    FrameList inv;
    for (int i = 0; i <= lvl; ++i) {
        inv.emplace_back(m_overSequence->FrameToFrame(i));
    }
    refine_solver->AddInvAsClauseK(inv, false, 0);

    // if I & c & (O_0 | O_1 | ... | O_i) is SAT, get model s
    while (true) {
        bool refine_sat = false;
        {
            [[maybe_unused]] auto sat_scope = m_log.Section("SAT_BC_Refine");
            refine_sat = refine_solver->Solve();
        }
        if (!refine_sat) break;
        LOG_L(m_log, 1, "Refine OverSequence");
        auto s = refine_solver->GetAssignment(false);

        bool sat = IsReachable(lvl + 1, s.second, "SAT_BC_RefineReach");
        assert(!sat);
        auto uc = GetUnsatAssumption(m_transSolvers[lvl + 1], s.second);
        for (int i = 0; i <= lvl; i++)
            AddUnsatisfiableCore(uc, i);
        Clause cls;
        for (auto ci : uc) cls.emplace_back(~ci);
        refine_solver->AddClause(cls);
    }
}


int BCAR::GetNewLevel(const Cube &states, int start) {
    [[maybe_unused]] auto scoped = m_log.Section("FC_GetNewLevel");

    for (int i = start; i <= m_k; i++) {
        if (!m_overSequence->IsBlockedByFrame(states, i)) {
            return i - 1;
        }
    }

    return m_k;
}


bool BCAR::IsInvariant(int frameLevel) {
    [[maybe_unused]] auto inv_scope = m_log.Section("FC_Invariant");
    Frame frame_i = m_overSequence->FrameToFrame(frameLevel);

    if (frameLevel < m_minUpdateLevel) {
        AddConstraintOr(frame_i);
        return false;
    }

    Lit and_constraint = AddConstraintAnd(frame_i);
    bool result = false;
    {
        [[maybe_unused]] auto sat_scope = m_log.Section("SAT_BC_Inv");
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
void BCAR::AddConstraintOr(const Frame &f) {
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
Lit BCAR::AddConstraintAnd(const Frame &f) {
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
// @brief: counter-example to generalization
// @input:
// @output:
// ================================================================================
void BCAR::Generalize(Cube &uc, int frameLvl, int recLvl) {
    [[maybe_unused]] auto gen_scope = m_log.Section("FC_Gen");
    std::unordered_set<Lit, LitHash> required_lits;

    Cube uc_parent;
    m_overSequence->GetParentCube(uc, frameLvl, uc_parent);

    if (m_settings.referSkipping)
        for (auto b : uc_parent) required_lits.emplace(b);
    std::vector<Cube> failed_ctses;
    bool limited_attempts = m_settings.genMaxFail > 0;
    int attempts = m_settings.genMaxFail;
    OrderAssumption(uc);
    for (int i = uc.size() - 1; i > 0; i--) {
        if (required_lits.find(uc[i]) != required_lits.end()) continue;
        Cube temp_uc;
        temp_uc.reserve(uc.size());
        for (auto ll : uc)
            if (ll != uc[i]) temp_uc.emplace_back(ll);
        if (Down(temp_uc, frameLvl, recLvl, failed_ctses)) {
            uc.swap(temp_uc);
            i = uc.size();
            if (limited_attempts) attempts = m_settings.genMaxFail;
        } else {
            if (limited_attempts && --attempts == 0) break;
            required_lits.emplace(uc[i]);
        }
    }

    std::sort(uc.begin(), uc.end());
    if (uc.size() <= uc_parent.size() || frameLvl == 0) {
        m_branching->Update(uc);
    }
}


bool BCAR::Down(Cube &uc, int frameLvl, int recLvl, std::vector<Cube> &failedCtses) {
    [[maybe_unused]] auto down_scope = m_log.Section("FC_Dn");
    int ctgs = 0;
    Cube assumption(uc);
    while (true) {
        // F_i & T & temp_uc'
        bool reachable = IsReachable(frameLvl, assumption, "SAT_BC_Down");
        if (!reachable) {
            uc = GetUnsatAssumption(m_transSolvers[frameLvl], uc);
            return true;
        }

        if (recLvl >= m_settings.ctgMaxRecursionDepth ||
            ctgs >= m_settings.ctgMaxCTG ||
            frameLvl < 1) {
            return false;
        }

        auto p = m_transSolvers[frameLvl]->GetAssignment(true);
        std::shared_ptr<State> cts(new State(nullptr, p.first, p.second, 0));
        if (DownHasFailed(cts->latches, failedCtses)) return false;

        int block_limit = m_settings.ctgMaxBlocks;
        if (ExCTGBlock(cts, frameLvl - 1, recLvl + 1, failedCtses, block_limit)) {
            ctgs++;
        } else {
            failedCtses.emplace_back(cts->latches);
            return false;
        }
    }
}


bool BCAR::ExCTGBlock(std::shared_ptr<State> cts, int frameLvl, int recLvl, std::vector<Cube> &failedCtses, int blockLimit) {
    LOG_L(m_log, 3, "Try cts:", CubeToStr(cts->latches), "on frame: ", frameLvl);
    Cube cts_ass(cts->latches);
    OrderAssumption(cts_ass);

    while (true) {
        if (!IsReachable(frameLvl, cts_ass, "SAT_R_CTS_B")) {
            auto uc_cts = GetUnsatAssumption(m_transSolvers[frameLvl], cts->latches);
            LOG_L(m_log, 3, "CTG Get UC:", CubeToStr(uc_cts));
            Generalize(uc_cts, frameLvl, recLvl + 1);
            LOG_L(m_log, 3, "CTG Get Generalized UC:", CubeToStr(uc_cts));
            AddUnsatisfiableCore(uc_cts, frameLvl + 1);
            PropagateUp(uc_cts, frameLvl + 1);
            return true;
        }

        if (frameLvl <= 0 || blockLimit <= 1) return false;

        auto p = m_transSolvers[frameLvl]->GetAssignment(true);
        std::shared_ptr<State> post_cts(new State(nullptr, p.first, p.second, 0));
        if (DownHasFailed(post_cts->latches, failedCtses)) return false;

        if (!ExCTGBlock(post_cts, frameLvl - 1, recLvl, failedCtses, blockLimit - 1)) {
            failedCtses.emplace_back(cts->latches);
            return false;
        }
    }
}


bool BCAR::DownHasFailed(const Cube &s, const std::vector<Cube> &failedCtses) {
    LitSet s_set;
    s_set.NewSet(s);
    for (const auto &f : failedCtses) {
        // if f->s , return true
        if (SubsumeSet(f, s_set)) return true;
    }
    return false;
}


bool BCAR::CheckBad(std::shared_ptr<State> s) {
    [[maybe_unused]] auto check_scope = m_log.Section("FC_CheckBad");

    LOG_L(m_log, 2, "\nSAT CHECK on bad");
    LOG_L(m_log, 3, "From state: ", CubeToStr(s->latches));
    Cube assumption(s->latches);
    OrderAssumption(assumption);
    bool result = false;
    {
        [[maybe_unused]] auto sat_scope = m_log.Section("SAT_BC_Bad");
        result = m_badSolver->Solve(assumption);
    }
    if (result) {
        LOG_L(m_log, 2, "Result >>> SAT <<<");
        auto p = m_badSolver->GetAssignment(false);
        LOG_L(m_log, 3, "Get Assignment:", CubeToStr(p.second));
        std::shared_ptr<State> new_state(new State(s, p.first, p.second, s->depth + 1));
        m_lastState = new_state;
        LOG_L(m_log, 3, m_overSequence->FramesInfo());
        return true;
    } else {
        LOG_L(m_log, 2, "Result >>> UNSAT <<<");
        auto uc = GetUnsatAssumption(m_badSolver, assumption);
        // Generalization
        std::unordered_set<Lit, LitHash> required_lits;
        for (int i = uc.size() - 1; i >= 0; i--) {
            if (uc.size() < 3) break;
            if (required_lits.find(uc[i]) != required_lits.end()) continue;
            Cube temp_uc;
            temp_uc.reserve(uc.size());
            for (auto ll : uc)
                if (ll != uc[i]) temp_uc.emplace_back(ll);

            bool result = false;
            {
                [[maybe_unused]] auto sat_gen_scope = m_log.Section("SAT_BC_BadGen");
                result = m_badSolver->Solve(temp_uc);
            }
            if (!result) {
                auto new_uc = GetUnsatAssumption(m_badSolver, temp_uc);
                uc.swap(new_uc);
                i = uc.size();
            } else {
                required_lits.emplace(uc[i]);
            }
        }
        std::sort(uc.begin(), uc.end());
        LOG_L(m_log, 2, "Get UC:", CubeToStr(uc));
        m_branching->Update(uc);
        AddUnsatisfiableCore(uc, 0);
        PropagateUp(uc, 0);
        return false;
    }
}


bool BCAR::IsReachable(int lvl, const Cube &assumption, const std::string &label) {
    [[maybe_unused]] auto scoped = m_log.Section(label);
    return m_transSolvers[lvl]->Solve(assumption);
}


Cube BCAR::GetUnsatAssumption(std::shared_ptr<SATSolver> solver, const Cube &assumptions) {
    Cube res;

    for (auto a : assumptions) {
        if (solver->Failed(a))
            res.emplace_back(a);
    }

    std::sort(res.begin(), res.end());
    return res;
}


bool BCAR::Propagate(const Cube &c, int lvl) {
    [[maybe_unused]] auto prop_scope = m_log.Section("FC_Prop");
    bool result = !IsReachable(lvl, c, "SAT_BC_Prop");
    if (result) {
        auto uc = GetUnsatAssumption(m_transSolvers[lvl], c);
        AddUnsatisfiableCore(uc, lvl + 1);
    }
    return result;
}


int BCAR::PropagateUp(const Cube &c, int lvl) {
    while (lvl < m_k) {
        if (Propagate(c, lvl))
            m_branching->Update(c);
        else
            break;
        lvl++;
    }
    return lvl;
}


} // namespace car
