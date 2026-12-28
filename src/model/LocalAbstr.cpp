#include "LocalAbstr.h"
#include "IncrCheckerHelpers.h"
#include "SATSolver.h"
#include <algorithm>
#include <limits>

namespace car {

LocalAbstr::LocalAbstr(Model &model, const Settings &settings, Log &log)
    : m_model(model), m_log(log), m_name(settings.alg == MCAlgorithm::IC3 ? "IC3" : "FCAR"),
      m_abstrConstr(settings.abstrConstr && !model.GetConstraints().empty()), m_abstrTrans(settings.abstrTrans),
      m_stride(model.NumVar() + 1), m_constraintOffset(m_abstrTrans ? model.NumVar() : 0),
      m_rng(settings.randomSeed), m_omitted(m_constraintOffset + (m_abstrConstr ? m_stride : 1)) {
    // Selectors are shared across time and polarities within each role.
    // Constraints and latch links on the same signal refine independently.
    const Var bad = VarOf(model.GetBad());
    auto omit = [&](Lit lit, Var offset) {
        if (!model.IsConstant(lit) && VarOf(lit) != bad) m_omitted[offset + VarOf(lit)] = true;
    };
    if (m_abstrConstr)
        for (Lit c : model.GetConstraints()) omit(c, m_constraintOffset);
    if (m_abstrTrans)
        for (Var v : model.GetModelLatches()) omit(model.LookupPrime(MkLit(v)), 0);
    for (Var v = 1; v < m_stride; ++v) {
        if (m_abstrTrans && m_omitted[v]) m_pending.push_back(MkLit(v));
        if (m_abstrConstr && m_omitted[m_constraintOffset + v])
            m_pending.push_back(MkLit(m_constraintOffset + v));
    }
    UpdateConstraints();
}

LocalAbstr::~LocalAbstr() = default;

const Cube &LocalAbstr::GetConstraints() const {
    return m_abstrConstr ? m_constraints : m_model.GetConstraints();
}

void LocalAbstr::FilterNext(Clause &targets) const {
    if (!m_abstrTrans) return;
    targets.erase(std::remove_if(targets.begin(), targets.end(),
                                 [&](Lit l) { return m_omitted[VarOf(l)]; }), targets.end());
}

void LocalAbstr::UpdateConstraints() {
    if (m_abstrConstr) {
        m_constraints.clear();
        for (Lit c : m_model.GetConstraints())
            if (!m_omitted[m_constraintOffset + VarOf(c)]) m_constraints.push_back(c);
    }
    if (m_log.Verbosity() >= 1) {
        int concrete = m_model.GetNumLatches();
        if (m_abstrTrans) {
            for (Var v : m_model.GetModelLatches())
                if (m_omitted[VarOf(m_model.LookupPrime(MkLit(v)))]) --concrete;
        }
        m_log.L(m_name, " concrete: constraints=", GetConstraints().size(), "/", m_model.GetConstraints().size(),
                " transitions=", concrete, "/", m_model.GetNumLatches());
    }
}

// EnsurePrimeK substitutes latch functions. Optional connections require
// separate latch variables at each step, above the shared selector IDs.
Lit LocalAbstr::At(Lit lit, int t) const {
    return MkLit(m_omitted.size() - 1 + t * m_stride + VarOf(lit), Sign(lit));
}

Lit LocalAbstr::Enable(int t) const {
    return At(MkLit(m_stride), t);
}

void LocalAbstr::Unroll(const Cube &initial, int depth) {
    if (depth <= m_bound) return;
    if (!m_bmc) {
        m_bmc = std::make_unique<SATSolver>(m_model, MCSATSolver::cadical);
        for (Lit l : initial) m_bmc->AddClause({At(l, 0)});
    }
    Clause clause;
    for (int t = m_bound + 1; t <= depth; ++t) {
        for (const Clause &src : m_model.GetSimpClauses()) {
            clause.clear();
            for (Lit l : src) clause.push_back(At(l, t));
            m_bmc->AddClause(clause);
        }
        // Total transitions can extend any shorter trace. Later constraints
        // can rule it out, so activate constraints only up to the queried bound.
        for (Lit c : m_model.GetConstraints()) {
            Var id = m_constraintOffset + VarOf(c);
            clause = {At(c, t), ~Enable(t)};
            if (m_abstrConstr && m_omitted[id]) clause.push_back(~MkLit(id));
            m_bmc->AddClause(clause);
        }
        if (t == 0) continue;
        for (Var v : m_model.GetModelLatches()) {
            Lit next = m_model.LookupPrime(MkLit(v));
            clause = {At(MkLit(v), t), ~At(next, t - 1)};
            if (m_abstrTrans && m_omitted[VarOf(next)]) clause.push_back(~MkLit(VarOf(next)));
            m_bmc->AddClause(clause);
            clause[0] = ~clause[0];
            clause[1] = ~clause[1];
            m_bmc->AddClause(clause);
        }
    }
    m_bound = depth;
}

void LocalAbstr::Refine(int depth) {
    // Collect failed selectors before adding any units to the solver.
    auto core = std::partition(m_pending.begin(), m_pending.end(),
                               [&](Lit l) { return !m_bmc->Failed(l); });
    if (core == m_pending.end()) {
        LOG_L(m_log, 1, m_name, " empty selector core, restoring all signals");
        core = m_pending.begin();
    }
    size_t constraints = 0, drivers = 0;
    for (auto it = core; it != m_pending.end(); ++it) {
        m_bmc->AddClause({*it});
        m_omitted[VarOf(*it)] = false;
        if (VarOf(*it) > m_constraintOffset) ++constraints;
        else ++drivers;
    }
    m_pending.erase(core, m_pending.end());
    LOG_L(m_log, 1, m_name, " refine: depth=", depth, " constraints=", constraints,
          " drivers=", drivers);
    UpdateConstraints();
}

bool LocalAbstr::CheckAndRefine(const Cube &initial, const State &start,
                                std::vector<std::pair<Cube, Cube>> &trace) {
    [[maybe_unused]] auto scoped = m_log.Section(m_name + "_AbstrBMC");
    int depth = 0;
    for (auto *s = &start; s->preState; s = s->preState.get()) ++depth;
    if (m_omitted.size() - 1 + (uint64_t(depth) + 1) * m_stride > std::numeric_limits<int32_t>::max()) {
        // Retry on the concrete model if unrolling would overflow SAT variable IDs.
        m_pending.clear();
        return false;
    }
    Unroll(initial, depth);

    // Only the depth comes from the candidate. Search all concrete paths
    // to bad at that depth, leaving both states and inputs free.
    std::shuffle(m_pending.begin(), m_pending.end(), m_rng);
    const size_t selectors = m_pending.size();
    if (!m_model.GetConstraints().empty()) {
        for (int t = 0; t <= depth; ++t) m_pending.push_back(Enable(t));
    }
    m_pending.push_back(At(m_model.GetBad(), depth));
    bool sat;
    {
        [[maybe_unused]] auto timer = m_log.Section("SAT_AbstrBMC");
        sat = m_bmc->Solve(m_pending);
    }
    m_pending.resize(selectors);
    if (!sat) {
        Refine(depth);
        return false;
    }

    LOG_L(m_log, 1, m_name, " concrete counterexample: depth=", depth);
    for (int t = 0; t <= depth; ++t) {
        auto read = [&](Var v) {
            return MkLit(v, m_bmc->GetModel(VarOf(At(MkLit(v), t))) != T_TRUE);
        };
        auto &[inputs, latches] = trace.emplace_back();
        for (Var v : m_model.GetModelInputs()) inputs.push_back(read(v));
        for (Var v : m_model.GetModelLatches()) latches.push_back(read(v));
    }
    return true;
}

} // namespace car
