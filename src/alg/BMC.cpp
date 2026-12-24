#include "BMC.h"

#include <climits>
#include <cstdlib>
#include <filesystem>

namespace car {

namespace fs = std::filesystem;

BMC::BMC(Settings settings,
         Model &model,
         Log &log) : m_settings(settings),
                     m_model(model),
                     m_log(log) {
    State::num_inputs = model.GetNumInputs();
    State::num_latches = model.GetNumLatches();
    m_k = 0;
    m_maxK = m_settings.bmcK < 0 ? INT_MAX : m_settings.bmcK;
    m_checkResult = CheckResult::Unknown;
    m_step = m_settings.bmcStep;
    m_clauses.clear();
}


CheckResult BMC::Run() {
    signal(SIGINT, SignalHandler);
    if (m_settings.bmcCnf) {
        if (!CNFGen()) return CheckResult::Unknown;
        m_log.PrintCustomStatistics();
        std::exit(EXIT_SUCCESS);
    }

    if (m_settings.solver == MCSATSolver::kissat) {
        if (CheckNonIncremental()) {
            m_checkResult = CheckResult::Unsafe;
        }
    } else {
        if (Check())
            m_checkResult = CheckResult::Unsafe;
    }

    m_log.PrintCustomStatistics();

    return m_checkResult;
}

std::vector<std::pair<Cube, Cube>> BMC::GetCexTrace() {
    assert(m_checkResult == CheckResult::Unsafe);
    // A free input can receive its first ID during trace recovery.
    const auto read = [this](Var id) {
        if (m_settings.solver == MCSATSolver::minicore && id > m_maxVar) return T_UNDEF;
        return m_solver->GetModel(id);
    };
    std::vector<std::pair<Cube, Cube>> trace;

    trace.reserve(static_cast<size_t>(m_k) + 1);
    for (int k = 0;; ++k) {
        // Unrolling may return a complemented literal; preserve its polarity.
        Cube inputs;
        for (auto i : m_model.GetModelInputs()) {
            Lit ip = m_model.EnsurePrimeK(MkLit(i), k);
            const auto value = read(VarOf(ip));
            inputs.emplace_back(MkLit(i, (value != T_TRUE) != Sign(ip)));
        }
        Cube latches;
        for (auto l : m_model.GetModelLatches()) {
            Lit lp = m_model.EnsurePrimeK(MkLit(l), k);
            const auto value = read(VarOf(lp));
            latches.emplace_back(MkLit(l, (value != T_TRUE) != Sign(lp)));
        }
        trace.emplace_back(std::pair<Cube, Cube>(inputs, latches));
        if (k == m_k) break;
    }

    return trace;
}


bool BMC::CNFGen() {
    [[maybe_unused]] auto cnf_scope = m_log.Section("BMC_CNFGen");
    const int target_k = m_settings.bmcCnfK;
    LOG_L(m_log, 1, "Generate BMC CNF at bound: ", target_k);

    std::vector<Clause> clauses;

    for (Lit lit : m_model.GetInitialState()) {
        clauses.push_back(Clause{lit});
    }

    for (int i = 0; i <= target_k; ++i) {
        GetClausesK(i, clauses);
    }

    for (int i = 0; i <= target_k; ++i) {
        for (Lit constraint : GetConstraintsK(i)) {
            clauses.push_back(Clause{constraint});
        }
    }

    clauses.push_back(Clause{GetBadK(target_k)});

    const std::string cnf_path = GetCNFPath(target_k);
    fs::path out_dir = fs::path(cnf_path).parent_path();
    if (!out_dir.empty()) {
        std::error_code error;
        fs::create_directories(out_dir, error);
        if (error) {
            LOG_L(m_log, 0, "Cannot create CNF directory ", out_dir, ": ", error.message());
            return false;
        }
    }

    if (!WriteDimacs(clauses, cnf_path)) {
        LOG_L(m_log, 0, "Cannot write BMC CNF to ", cnf_path);
        return false;
    }
    LOG_L(m_log, 0, "BMC CNF written to ", cnf_path);
    return true;
}


bool BMC::Check() {
    [[maybe_unused]] auto check_scope = m_log.Section("BMC_Check");
    Init();

    while (true) {
        LOG_L(m_log, 1, "BMC Bound: ", m_k);

        std::vector<Clause> clauses;
        GetClausesK(m_k, clauses);

        // & T^k
        {
            [[maybe_unused]] auto clause_scope = m_log.Section("Add_Trans_Cls");
            for (int i = 0; i < clauses.size(); ++i) {
                m_solver->AddClause(clauses[i]);
                LOG_L(m_log, 3, "Add Clause: ", CubeToStr(clauses[i]));
            }
        }

        // assume( bad^k & cons^k )
        Lit k_bad = GetBadK(m_k);
        Cube assumptions;
        assumptions.push_back(k_bad);
        for (auto c : GetConstraintsK(m_k)) {
            assumptions.push_back(c);
        }
        // Both bad and the constraints can allocate fresh variables at this depth.
        m_solver->EnsureMaxVar(m_maxVar);
        LOG_L(m_log, 3, "Assumption: ", CubeToStr(assumptions));
        {
            [[maybe_unused]] auto sat_scope = m_log.Section("SAT_BMC_Inc");
            bool sat = m_solver->Solve(assumptions);
            if (sat) return true;
        }

        // & cons^k
        {
            [[maybe_unused]] auto clause_scope = m_log.Section("Add_Cons_Cls");
            for (auto c : GetConstraintsK(m_k)) {
                m_solver->AddClause({c});
                LOG_L(m_log, 3, "Add Clause: ", ToSigned(c));
            }
        }
        // & !bad^k
        {
            [[maybe_unused]] auto clause_scope = m_log.Section("Add_Prop_Cls");
            m_solver->AddClause({~k_bad});
            LOG_L(m_log, 3, "Add Clause: ", ToSigned(~k_bad));
        }
        if (m_k == m_maxK) return false;
        ++m_k;
    }
}

bool BMC::CheckNonIncremental() {
    [[maybe_unused]] auto check_scope = m_log.Section("BMC_CheckNonInc");
    while (true) {
        Init();
        for (const auto &clause : m_clauses) m_solver->AddClause(clause);
        const int first = m_k;
        Cube enabled;
        // Select a nonempty prefix of this batch. The last enabled frame
        // must be bad. Even its immediate successor may have no legal inputs.
        for (int s = 0; s < m_step; ++s) {
            LOG_L(m_log, 1, "BMC Bound: ", m_k);
            Lit current = MkLit(m_model.GetNewVar());
            if (s == 0) {
                m_solver->AddClause({current});
            } else {
                m_solver->AddClause({~current, enabled.back()});
                m_solver->AddClause({~enabled.back(), current, GetBadK(m_k - 1)});
            }
            enabled.push_back(current);
            std::vector<Clause> clauses;
            GetClausesK(m_k, clauses);
            for (Lit c : GetConstraintsK(m_k)) clauses.push_back({c});
            for (auto &clause : clauses) {
                m_clauses.push_back(clause);
                if (s) clause.push_back(~current);
                m_solver->AddClause(clause);
            }
            Lit bad = GetBadK(m_k);
            m_clauses.push_back({~bad});
            if (s == m_step - 1 || m_k == m_maxK) {
                m_solver->AddClause({~current, bad});
                break;
            }
            ++m_k;
        }
        if (m_solver->Solve()) {
            m_k = first;
            for (size_t s = 1; s < enabled.size(); ++s) {
                if (m_solver->GetModel(VarOf(enabled[s])) != T_TRUE) break;
                ++m_k;
            }
            return true;
        }
        if (m_k == m_maxK) return false;
        ++m_k;
    }
}


std::string BMC::GetCNFPath(int k) const {
    const fs::path aig_path(m_settings.aigFilePath);
    const std::string file_name = aig_path.stem().string() + ".bmc_k" + std::to_string(k) + ".cnf";
    return (fs::path(m_settings.bmcCnfDir) / file_name).string();
}


bool BMC::WriteDimacs(const std::vector<Clause> &clauses, const std::string &path) const {
    std::vector<SignedVec> dimacs_clauses;
    dimacs_clauses.reserve(clauses.size());

    Var max_var = 0;
    for (const Clause &clause : clauses) {
        bool clause_is_true = false;
        SignedVec dimacs_clause;
        dimacs_clause.reserve(clause.size());

        for (Lit lit : clause) {
            if (IsConstTrue(lit)) {
                clause_is_true = true;
                break;
            }
            if (IsConstFalse(lit)) {
                continue;
            }

            dimacs_clause.push_back(ToSigned(lit));
            max_var = std::max(max_var, VarOf(lit));
        }

        if (!clause_is_true) {
            dimacs_clauses.push_back(std::move(dimacs_clause));
        }
    }

    std::ofstream cnf_file(path);
    if (!cnf_file) return false;

    cnf_file << "c Carat BMC CNF" << std::endl;
    cnf_file << "c source " << m_settings.aigFilePath << std::endl;
    cnf_file << "c k " << m_settings.bmcCnfK << std::endl;
    cnf_file << "p cnf " << max_var << " " << dimacs_clauses.size() << std::endl;

    for (const SignedVec &clause : dimacs_clauses) {
        for (int lit : clause) {
            cnf_file << lit << " ";
        }
        cnf_file << "0" << std::endl;
    }
    cnf_file.close();
    return cnf_file.good();
}


void BMC::Init() {
    [[maybe_unused]] auto init_scope = m_log.Section("BMC_Init");
    m_maxVar = m_model.NumVar();
    m_solver = std::make_shared<SATSolver>(m_model, m_settings.solver);

    // send initial state
    for (auto l : m_model.GetInitialState()) {
        m_solver->AddClause({l});
    }
}


void BMC::GetClausesK(int k, std::vector<Clause> &clauses) {
    auto &original_clauses = m_model.GetSimpClauses();
    for (int i = 0; i < original_clauses.size(); ++i) {
        Clause &ori = original_clauses[i];
        Clause cls_k;
        for (Lit v : ori) {
            cls_k.push_back(Unroll(v, k));
        }
        clauses.push_back(cls_k);
    }
}


// Only count literals used by the formula, never queries made after SAT.
Lit BMC::Unroll(Lit lit, int k) {
    Lit result = m_model.EnsurePrimeK(lit, k);
    m_maxVar = std::max(m_maxVar, VarOf(result));
    return result;
}


Lit BMC::GetBadK(int k) {
    return Unroll(m_model.GetBad(), k);
}


Cube BMC::GetConstraintsK(int k) {
    Cube res;
    for (Lit c : m_model.GetConstraints()) {
        res.push_back(Unroll(c, k));
    }
    return res;
}


} // namespace car
