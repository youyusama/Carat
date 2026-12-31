// Small AIGER fixtures for the accepting-cycle constraints and their consumers.
#include "CheckerFactory.h"
#include "KFAIR.h"
#include "SATSolver.h"
#include "Stabilizer.h"
#include <stdexcept>

using namespace car;

static void Check(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

static std::shared_ptr<aiger> Circuit(const char *text) {
    std::shared_ptr<aiger> aig(aiger_init(), aiger_reset);
    if (const char *error = aiger_read_from_string(aig.get(), text))
        throw std::runtime_error(error);
    return aig;
}

// x starts false, x' = u, legal edges satisfy x -> u. The accepting
// self-loop at x=1 can only be reached through a change of x.
static constexpr char rising[] = "aag 3 1 1 0 1 0 1 1\n2\n4 2 0\n7\n1\n4\n6 4 3\n";

static void LearnAndEncode(bool domain) {
    Settings settings;
    settings.eq = 0;
    settings.satSolveInDomain = domain;
    Log log(0, false);
    Model model(settings, log, Circuit(rising));
    auto x = model.GetBad();
    auto u = model.LookupPrime(x);
    Stabilizer learner(model, settings, log);
    learner.LearnOneStep();
    const auto &cycle = learner.Constraints();
    Check(!learner.m_solver.solve_in_domain, "first step used restricted solving");
    Check(cycle.stable == Cube{x} && cycle.fixed == Cube{x}, "missed constrained monotone latch");
    learner.Refine();
    Check(!learner.m_solver.solve_in_domain, "unrolling used restricted solving");

    std::vector<FrameList> walls;
    std::vector<Cube> excluded;
    learner.AppendLatchConstraints(walls, excluded);
    SATSolver direct(model, MCSATSolver::minicore), lift(model, MCSATSolver::minicore);
    direct.AddTrans();
    lift.AddTrans();
    direct.AddWallConstraints(walls);
    direct.AddShoalConstraints({}, excluded);
    Cube labels = lift.AddWallConstraintsAsLabels(walls);
    for (Lit l : lift.AddShoalConstraintsAsLabels({}, excluded)) labels.push_back(l);
    for (bool state : {false, true}) {
        for (bool input : {false, true}) {
            Cube assignment{x ^ !state, u ^ !input};
            Check(direct.Solve(assignment) == (state && input), "incorrect cycle restriction");
            Clause negated;
            for (Lit l : labels) negated.push_back(~l);
            lift.AddTempClause(negated);
            Check(lift.Solve(assignment) != (state && input), "lifting disagrees with cycle target");
            lift.ReleaseTempClause();
        }
    }
}

static void CheckWindows() {
    Settings settings;
    settings.eq = 0;
    Log log(0, false);
    // x' = y, z' = w, y' = w' = u. Only the second step forces x = z.
    Model model(settings, log, Circuit("aag 6 1 4 0 1 0 0 1\n2\n4 6\n6 2\n8 10\n10 2\n1\n12\n12 9 4\n"));
    for (int depth : {1, 2}) {
        settings.stabilize = depth;
        Stabilizer learner(model, settings, log);
        learner.LearnOneStep();
        Check(learner.Constraints().empty(), "one step excluded a legal edge");
        learner.Refine();
        Check(learner.Constraints().HasUnit(~model.GetBad()) == (depth == 2), "wrong window or gate mapping");
    }

    Stabilizer interrupted(model, settings, log);
    interrupted.m_solver.setRestartLimit(0);
    interrupted.LearnOneStep();
    interrupted.Refine();
    Check(interrupted.Constraints().empty(), "an unknown SAT result became a proof");
}

static void RefineWithHistory() {
    Settings settings;
    settings.eq = 0;
    Log log(0, false);
    // Each latch copies an independent input. Neither is unconditionally stable.
    Model model(settings, log, Circuit("aag 5 2 2 0 1 0 0 1\n2\n4\n6 2\n8 4\n1\n10\n10 8 6\n"));
    Lit x = MkLit(3), y = MkLit(4);
    for (bool shoal : {false, true}) {
        Stabilizer learner(model, settings, log);
        learner.LearnOneStep();
        Check(learner.Constraints().empty(), "unrestricted inputs became stable");
        // Both contexts restrict the next state to !x & !y.
        if (shoal)
            learner.Refine({FrameList{Frame{Cube{~x, ~y}}}});
        else
            learner.Refine({}, {Cube{x}, Cube{y}});
        Check(learner.Constraints().HasUnit(~model.GetBad()), "history was ignored");
    }
    Check(model.GetNewVar() == model.NumVar() + 1, "unrolling leaked private IDs into the model");
}

static void CheckCounterBoundary() {
    Settings settings;
    settings.eq = 0;
    settings.alg = MCAlgorithm::KLIVE;
    Log log(0, false);
    Model model(settings, log, Circuit(rising));
    KFAIR checker(settings, model, log);
    Lit x = model.GetBad();
    Lit k = ExtendKLive(model, {}, nullptr);
    // The only counter change is on the exit, after the repeated state.
    Check(!checker.DetectKLiveCex({{{}, {~x, ~k}}, {{}, {~x, ~k}}, {{}, {x, k}}}),
          "the edge after the loop counted as an accepting edge");
    Check(checker.DetectKLiveCex({{{}, {x, ~k}}, {{}, {x, k}}}), "missing accepting self-loop");
}

static void RunLiveness(Settings settings) {
    Log log(0, false);
    auto run = [&](const char *aag, CheckResult expected) {
        Model model(settings, log, Circuit(aag));
        auto checker = CreateBitLevelChecker(settings, model, log);
        Check(checker->Run() == expected, "wrong liveness verdict");
        return checker->GetCexTrace();
    };
    run(rising, CheckResult::Unsafe);
    // No state bits. The empty state still needs an accepting transition.
    auto trace = run("aag 1 1 0 0 0 0 0 1\n2\n1\n2\n", CheckResult::Unsafe);
    Check(trace.size() == 1 && trace.front().first == Cube{MkLit(1)}, "lost the accepting input on a stateless circuit");
    // One accepting edge on a two-cycle. Neither direction alone witnesses stability.
    trace = run("aag 1 0 1 0 0 0 0 1\n2 3\n1\n2\n", CheckResult::Unsafe);
    Check(trace.size() >= 2, "lost transitions without primary inputs");
    // Only the transient edge accepts.
    run("aag 1 0 1 0 0 0 0 1\n2 1\n1\n3\n", CheckResult::Safe);
}

int main() {
    LearnAndEncode(true);
    LearnAndEncode(false);
    CheckWindows();
    RefineWithHistory();
    CheckCounterBoundary();
    Settings settings;
    settings.eq = 0;
    for (auto alg : {MCAlgorithm::RLIVE, MCAlgorithm::KLIVE, MCAlgorithm::FAIR, MCAlgorithm::KFAIR}) {
        for (auto backend : {MCAlgorithm::IC3, MCAlgorithm::FCAR}) {
            settings.alg = alg;
            settings.safetyBaseAlg = backend;
            RunLiveness(settings);
        }
    }
}
