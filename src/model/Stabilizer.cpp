#include "Stabilizer.h"
#include <ctime>

namespace car {
namespace {

using namespace std::chrono;
constexpr auto slowQuery = milliseconds(10);

nanoseconds CpuTime() {
    timespec ts{};
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
    return seconds(ts.tv_sec) + nanoseconds(ts.tv_nsec);
}

} // namespace

Stabilizer::Stabilizer(Model &model, const Settings &settings, Log &log)
    : m_model(model), m_log(log), m_solver(model), m_limit(settings.stabilize) {}

void Stabilizer::AppendLatchConstraints(std::vector<FrameList> &walls, std::vector<Cube> &excluded) const {
    // A frame blocks each of its cubes. Blocking !x represents the predicate x.
    for (Lit x : m_constraints.stable) walls.push_back(FrameList{Frame{Cube{~x}}});
    // x <-> x' makes fixing x equivalent to excluding !x at the successor.
    // An edge literal such as !bad must never be primed as a state predicate.
    for (Lit l : m_constraints.fixed)
        if (m_model.IsLatch(l)) excluded.push_back({~l});
}

void Stabilizer::LearnOneStep() {
    assert(m_depth == 0);
    auto start = CpuTime();
    // The first step uses only original CNF IDs, including the next functions
    // of latches. Keep the DAG definitions even with SAT simplification on.
    m_solver.EnsureMaxVar(m_model.NumVar());
    for (const auto &clause : m_model.GetClauses()) m_solver.AddClause(clause);
    for (Lit c : m_model.GetConstraints()) m_solver.AddClause({c});
    m_depth = 1;
    m_frames.emplace_back(m_model.NumVar() + 1);
    for (Var v : m_model.GetModelLatches()) {
        Lit x = MkLit(v);
        m_frames.back()[v] = m_model.LookupPrime(x);
        m_signals.push_back({x, x, m_frames.back()[v]});
    }
    LearnWindow();
    m_remaining -= CpuTime() - start;
}

// These copies and shoal labels share the learner's private SAT namespace.
// In particular, learning never changes the model's K-liveness counter IDs.
Lit Stabilizer::At(Lit lit, int t) const {
    if (t == 0 || m_model.IsConstant(lit)) return lit;
    return m_frames[t - 1][VarOf(lit)] ^ Sign(lit);
}

void Stabilizer::DefineGates(int t) {
    auto &frame = m_frames[t - 1];
    for (Var v : m_model.GetModelInputs()) frame[v] = MkLit(m_solver.GetNewVar());
    for (Var v : m_model.GetModelGates()) frame[v] = MkLit(m_solver.GetNewVar());
    m_solver.EnsureMaxVar(m_solver.MaxVar());
    for (auto clause : m_model.GetClauses()) {
        for (Lit &l : clause) l = At(l, t);
        m_solver.AddClause(clause);
    }
}

void Stabilizer::Exclude(int t, const std::vector<FrameList> &shoals, const std::vector<Cube> &dead) {
    for (const Cube &cube : dead) {
        Clause clause;
        for (Lit l : cube) clause.push_back(~At(l, t));
        m_solver.AddClause(clause);
    }
    // A shoal is a disjunction of frames. To avoid it, satisfy at least
    // one blocked cube in every frame.
    for (const auto &shoal : shoals) {
        for (const auto &frame : shoal) {
            Clause any;
            for (const Cube &cube : frame) {
                // Labels occur positively only in this disjunction.
                Lit label = MkLit(m_solver.GetNewVar());
                for (Lit l : cube) m_solver.AddClause({~label, At(l, t)});
                any.push_back(label);
            }
            m_solver.AddClause(any);
        }
    }
}

void Stabilizer::Refine(const std::vector<FrameList> &shoals, const std::vector<Cube> &dead) {
    assert(m_depth == 1);
    if (m_limit <= 1 || m_stop || m_slow || m_remaining <= nanoseconds::zero()) return;
    m_deadline = CpuTime() + m_remaining;
    // An input-dependent gate needs a fresh input also at the right endpoint.
    DefineGates(1);
    for (Var v : m_model.GetModelGates()) m_signals.push_back({MkLit(v), {}, {}});
    Exclude(1, shoals, dead);
    if (!m_model.GetModelGates().empty() || !shoals.empty() || !dead.empty()) LearnWindow();

    while (!m_stop && !m_slow && m_depth < m_limit && CpuTime() < m_deadline) {
        for (Lit c : m_model.GetConstraints()) m_solver.AddClause({At(c, m_depth)});
        m_frames.emplace_back(m_model.NumVar() + 1);
        for (Var v : m_model.GetModelLatches()) {
            m_frames.back()[v] = At(m_model.LookupPrime(MkLit(v)), m_depth);
        }
        ++m_depth;
        DefineGates(m_depth);
        Exclude(m_depth, shoals, dead);
        for (const Signal &s : m_signals)
            if (s.stable) AddEquality(s.x, m_depth - 1);
        LearnWindow();
    }
}

void Stabilizer::AddEquality(Lit x, int t) {
    Lit a = At(x, t), b = At(x, t + 1);
    m_solver.AddClause({~a, b});
    m_solver.AddClause({a, ~b});
}

bool Stabilizer::Unsat(const Cube &assumptions) {
    if (m_stop) return false;
    auto start = CpuTime();
    // Always finish the initial latch pass. A slow call rules out the next
    // window, whereas the cumulative limit can stop between queries.
    if (m_deadline != nanoseconds::zero() && start >= m_deadline) {
        m_stop = true;
        return false;
    }
    auto result = m_solver.solve(assumptions);
    if (CpuTime() - start >= slowQuery) m_slow = true;
    if (result == minicore::l_False) return true;
    if (result == minicore::l_Undef) {
        m_stop = true;
        return false;
    }

    // One model often witnesses changes of many signals.
    for (auto &s : m_signals) {
        if (s.stable || (s.rose && s.fell)) continue;
        auto a = m_solver.value(s.here), b = m_solver.value(s.next);
        s.rose |= a == minicore::l_False && b == minicore::l_True;
        s.fell |= a == minicore::l_True && b == minicore::l_False;
    }
    return false;
}

void Stabilizer::LearnWindow() {
    // Rotate a periodic run so the edge of interest is in the middle.
    // Both the past and future context can rule out spurious changes.
    const int focus = m_depth / 2;
    Lit bad = At(m_model.GetBad(), focus);
    for (auto &s : m_signals) {
        s.here = At(s.x, focus);
        s.next = At(s.x, focus + 1);
    }

    bool changed;
    do {
        changed = false;
        for (auto &s : m_signals) s.rose = s.fell = false;
        if (Unsat({bad})) {
            // No edge in this context can carry the acceptance literal.
            // Export its negation just like any other proved unit.
            m_constraints.fixed.push_back(~m_model.GetBad());
            m_stop = true;
        }
        for (auto &s : m_signals) {
            if (m_stop) break;
            if (!s.stable) {
                // A nonconstant Boolean signal must change in BOTH directions
                // on a cycle. Either change may occur on a non-accepting edge.
                if ((s.fell || !Unsat({s.here, ~s.next})) &&
                    (s.rose || !Unsat({~s.here, s.next}))) continue;
                for (int t = 0; t < m_depth; ++t) AddEquality(s.x, t);
                s.stable = changed = true;
                if (m_model.IsLatch(s.x)) m_constraints.stable.push_back(s.x);
            }
            if (s.pinned) continue;
            // Every accepting cycle visits bad. Its constant signals must
            // agree with that edge everywhere, including frame zero.
            for (Lit v : {s.x, ~s.x}) {
                if (!Unsat({bad, At(v, focus)})) continue;
                m_solver.AddClause({~v});
                if (m_model.IsLatch(s.x)) m_constraints.fixed.push_back(~v);
                s.pinned = changed = true;
                break;
            }
        }
    } while (changed && !m_stop);
    LOG_L(m_log, 2, "Stabilizer depth ", m_depth, ", stable latches ", m_constraints.stable.size(),
          ", fixed literals ", m_constraints.fixed.size());
}

} // namespace car
