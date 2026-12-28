// Exercise invariant shrinking and the CNF interface shared by the checkers.
#include "CheckerFactory.h"
#include "IC3.h"
#include <array>
#include <functional>
#include <random>
#include <stdexcept>

using namespace car;

namespace car {
struct IC3InvariantTestAccess {
    static Frame Shrink(IC3 &checker, Frame inv, const Cube &init = {}) {
        checker.m_initialState = std::make_shared<State>(nullptr, Cube{}, init, 0);
        return checker.ShrinkInv(std::move(inv));
    }
};
}

static void Check(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

struct Circuit {
    std::shared_ptr<aiger> aig{aiger_init(), aiger_reset};
    unsigned next = 8;

    unsigned And(unsigned a, unsigned b) {
        if (a == 0 || b == 0) return 0;
        if (a == 1) return b;
        if (b == 1 || a == b) return a;
        unsigned result = next;
        next += 2;
        aiger_add_and(aig.get(), result, a, b);
        return result;
    }
    unsigned Or(unsigned a, unsigned b) { return And(a ^ 1, b ^ 1) ^ 1; }
    unsigned Truth(const std::function<bool(unsigned)> &predicate) {
        unsigned result = 0;
        for (unsigned state = 0; state < 8; ++state) {
            if (!predicate(state)) continue;
            unsigned term = 1;
            for (unsigned bit = 0; bit < 3; ++bit)
                term = And(term, 2 * (bit + 1) ^ ((state & (1 << bit)) ? 0 : 1));
            result = Or(result, term);
        }
        return result;
    }
    void Latches(const std::array<unsigned, 8> &transition) {
        for (unsigned bit = 0; bit < 3; ++bit) {
            unsigned next_lit = Truth([&](unsigned state) { return transition[state] & (1 << bit); });
            aiger_add_latch(aig.get(), 2 * (bit + 1), next_lit, nullptr);
            aiger_add_reset(aig.get(), 2 * (bit + 1), 1);
        }
    }
};

static bool Holds(const Frame &inv, unsigned state) {
    for (const Cube &cube : inv) {
        bool blocked = true;
        for (Lit lit : cube)
            blocked &= bool(state & (1 << (VarOf(lit) - 1))) != Sign(lit);
        if (blocked) return false;
    }
    return true;
}

static Frame Units() { return {{~MkLit(1)}, {~MkLit(2)}, {~MkLit(3)}}; }

static void Validate(const Frame &before, const Frame &after,
                     const std::array<unsigned, 8> &transition,
                     const std::function<bool(unsigned)> &bad) {
    for (const Cube &cube : after)
        Check(std::find(before.begin(), before.end(), cube) != before.end(), "result is not a subset");
    Check(Holds(after, 7), "initiation failed");
    for (unsigned state = 0; state < 8; ++state) {
        if (!Holds(after, state)) continue;
        Check(!bad(state), "safety failed");
        Check(Holds(after, transition[state]), "inductivity failed");
    }
}

static void RandomInvariants() {
    std::mt19937 random(731);
    for (int trial = 0; trial < 160; ++trial) {
        const unsigned region = trial < 80 ? 0x80 : (random() | 0x80) & 0xff;
        std::vector<unsigned> allowed;
        for (unsigned s = 0; s < 8; ++s)
            if ((region >> s) & 1) allowed.push_back(s);
        std::array<unsigned, 8> transition;
        for (unsigned s = 0; s < 8; ++s)
            transition[s] = ((region >> s) & 1) ? allowed[random() % allowed.size()] : random() % 8;
        const unsigned bad_mask = random() & ~region & 0xff;
        auto bad = [&](unsigned state) { return (bad_mask >> state) & 1; };
        Circuit circuit;
        circuit.Latches(transition);
        aiger_add_bad(circuit.aig.get(), circuit.Truth(bad), nullptr);
        Settings settings;
        settings.eq = 0;
        Log log(0, false);
        Model model(settings, log, circuit.aig);
        // A constant property can remove latches from the model's COI.
        if (model.GetModelLatches().size() != 3) continue;
        IC3 checker(settings, model, log);
        Frame inv;
        if (trial < 80) {
            inv = Units();
            inv.push_back({~MkLit(1), MkLit(2)});
            inv.push_back({~MkLit(1), ~MkLit(2), ~MkLit(3)});
            inv.push_back(inv.front());
        } else {
            // Multi-literal clauses exercise the disjunction of primed cubes.
            for (unsigned s = 0; s < 8; ++s) {
                if ((region >> s) & 1) continue;
                Cube cube;
                for (unsigned bit = 0; bit < 3; ++bit)
                    cube.push_back(MkLit(bit + 1, !(s & (1 << bit))));
                inv.push_back(std::move(cube));
            }
        }
        std::shuffle(inv.begin(), inv.end(), random);
        Frame result = IC3InvariantTestAccess::Shrink(checker, inv);
        if (trial < 80) Check(result.size() <= 3, "subsumption failed");
        Validate(inv, result, transition, bad);
    }
}

static void FeasClosure() {
    // x'=y, y'=x, z'=x|y: neither x nor y is individually necessary
    // for z, so NEC cannot discover this mutually supporting pair.
    std::array<unsigned, 8> transition;
    for (unsigned s = 0; s < 8; ++s)
        transition[s] = ((s & 2) >> 1) | ((s & 1) << 1) | ((s & 3) ? 4 : 0);
    Circuit circuit;
    circuit.Latches(transition);
    aiger_add_bad(circuit.aig.get(), 7, nullptr);
    Settings settings;
    settings.eq = 0;
    Log log(0, false);
    Model model(settings, log, circuit.aig);
    IC3 checker(settings, model, log);
    Frame result = IC3InvariantTestAccess::Shrink(checker, Units());
    Check(result.size() == 3, "FEAS did not close the dependency cycle");
    Validate(Units(), result, transition, [](unsigned s) { return !(s & 4); });
}

static void LivenessContexts() {
    std::array<unsigned, 8> transition;
    for (unsigned s = 0; s < 8; ++s) transition[s] = s;
    Circuit circuit;
    circuit.Latches(transition);
    aiger_add_bad(circuit.aig.get(), circuit.Truth([](unsigned s) { return s != 7; }), nullptr);
    Settings settings;
    settings.eq = 0;
    Log log(0, false);
    Model model(settings, log, circuit.aig);

    // FAIR forbids returning to the custom initial cube, not all model bads.
    // Its initial successor is 111, which satisfies the supplied invariant.
    {
        auto fair_transition = transition;
        fair_transition[0] = 7;
        Circuit fair_circuit;
        fair_circuit.Latches(fair_transition);
        aiger_add_bad(fair_circuit.aig.get(),
                     fair_circuit.Truth([](unsigned s) { return s != 7; }), nullptr);
        Model fair_model(settings, log, fair_circuit.aig);
        IC3 fair(settings, fair_model, log);
        fair.SetLoopRefuting(true);
        fair.SetSearchFromInitSucc(true);
        Cube initial{~MkLit(1), ~MkLit(2), ~MkLit(3)};
        Frame wall = IC3InvariantTestAccess::Shrink(fair, Units(), initial);
        Check(wall.size() == 1 && !Holds(wall, 0), "FAIR did not use the custom target");
        Validate(Units(), wall, fair_transition, [](unsigned s) { return s == 0; });
    }

    // RLIVE can exclude model bad states through previously known shoals.
    // A shoal equal to !P leaves only the all-true state as a successor.
    IC3 rlive(settings, model, log);
    rlive.SetSearchFromInitSucc(true);
    rlive.SetShoals({FrameList{Frame{Cube{MkLit(1), MkLit(2), MkLit(3)}}}});
    Frame shoal = IC3InvariantTestAccess::Shrink(rlive, Units());
    Check(shoal.empty(), "RLIVE did not preserve the shoal background");

    IC3 dead(settings, model, log);
    dead.SetDead({Cube{~MkLit(1)}, Cube{~MkLit(2)}, Cube{~MkLit(3)}});
    Check(IC3InvariantTestAccess::Shrink(dead, Units()).empty(), "RLIVE ignored dead states");

    // --bp checks P & T & !P', which is impossible for the identity system.
    settings.searchFromBadPred = true;
    IC3 predecessor(settings, model, log);
    Check(IC3InvariantTestAccess::Shrink(predecessor, Units()).empty(), "bad-predecessor target lost");
}

static void PublicGetInv() {
    std::array<unsigned, 8> transition;
    for (unsigned s = 0; s < 8; ++s)
        transition[s] = ((s & 2) >> 1) | ((s & 1) << 1) | ((s & 3) ? 4 : 0);
    Circuit circuit;
    circuit.Latches(transition);
    aiger_add_bad(circuit.aig.get(), 7, nullptr);
    for (MCSATSolver main_solver : {MCSATSolver::minicore, MCSATSolver::cadical}) {
        Settings settings;
        settings.eq = 0;
        settings.solver = main_solver;
        settings.shrinkInvariant = true;
        Log log(0, false);
        Model model(settings, log, circuit.aig);
        IC3 checker(settings, model, log);
        Check(checker.Run() == CheckResult::Safe, "IC3 run failed");
        FrameList inv = checker.GetInv();
        Check(inv.size() == 1, "IC3 changed FrameList semantics");
        Validate(inv[0], inv[0], transition, [](unsigned s) { return !(s & 4); });
        Check(checker.GetInv() == inv, "repeated extraction changed the invariant");
    }
}

static void CompactModel(const char *path) {
    Settings settings;
    settings.aigFilePath = path;
    settings.eq = 0;
    Log log(0, false);
    Model model(settings, log);
    // Only input 3 and latches 5, 7 survive. No AND clauses mention them.
    Check(model.GetModelInputs() == std::vector<Var>{1}, "input mapping");
    Check(model.GetModelLatches() == std::vector<Var>{2, 3}, "latch mapping");
    Check(model.GetPropertyCOIInputs().empty(), "transition-only input in property cone");
    Check(model.IsInput(~MkLit(1)) && !model.IsInput(MkLit(2)) &&
              model.IsLatch(MkLit(2)) && model.IsLatch(~MkLit(3)) &&
              !model.IsLatch(MkLit(model.TrueId())) && !model.IsAnd(MkLit(2)), "compact variable kinds");
    // CNF 4 is true, although circuit variable 4 is a latch outside the cone.
    Check(model.GetCircuitGraph()->IsLatch(4) && model.GetCircuitGraph()->IsInput(1),
          "original circuit kinds lost during compaction");
    Check(model.NumVar() == 4 && model.TrueId() == 4 && model.GetDependencyVec().size() == 5,
          "CNF upper bound");
    Check(model.GetBad() == MkLit(3) && model.LookupPrime(MkLit(3)) == MkLit(2), "bad and next");
    Check(model.LookupPrime(MkLit(2)) == ~MkLit(1) && model.EnsurePrimeK(~MkLit(2), 1) == MkLit(1),
          "inverted next value");
    for (Lit lit : {LIT_TRUE, LIT_FALSE, MkLit(3), ~MkLit(3), MkLit(5), ~MkLit(5), MkLit(7), ~MkLit(7)})
        Check(model.FromCNFLit(model.ToCNFLit(lit)) == lit, "literal round trip");
    Check(model.FromCNFLit(MkLit(4)) == LIT_TRUE && model.FromCNFLit(~MkLit(4)) == LIT_FALSE,
          "constant polarity");

    IC3 checker(settings, model, log);
    Cube primed{MkLit(2), ~MkLit(2), MkLit(3), ~MkLit(3)};
    checker.GetPrimed(primed);
    Check(primed == Cube{~MkLit(1), MkLit(1), MkLit(2), ~MkLit(2)}, "state cube polarity");
    Check(checker.Run() == CheckResult::Unsafe, "sparse counterexample");
    auto trace = checker.GetCexTrace();
    const auto internal = trace;
    model.RestoreTrace(trace);
    Check(trace.front().first == Cube{~MkLit(3)}, "restored input");
    Check(trace.front().second == Cube{~MkLit(5), ~MkLit(7)}, "restored initial state");
    Check(checker.GetCexTrace() == internal, "export changed the checker's CNF trace");
    WitnessBuilder builder(settings, log, model);
    builder.BeginWitness();
    Check(builder.BuildRawCube({MkLit(2)}) == 4 && builder.BuildCube({MkLit(2)}) == 10,
          "preprocessing and IC3 witness IDs");
}

static std::shared_ptr<aiger> ReadCircuit(const char *text) {
    std::shared_ptr<aiger> aig(aiger_init(), aiger_reset);
    if (const char *error = aiger_read_from_string(aig.get(), text))
        throw std::runtime_error(error);
    return aig;
}

static void GateResetNumbering() {
    // Gate 4 drives both reset and next. The initial-step latch is appended after it.
    auto aig = ReadCircuit("aag 4 2 1 0 1 1\n2\n4\n6 8 8\n6\n8 4 2\n");
    Settings settings;
    settings.eq = 0;
    Log log(0, false);
    Model model(settings, log, aig);
    const auto &graph = *model.GetCircuitGraph();
    Check(graph.IsLatch(3) && graph.IsAnd(4) && graph.IsLatch(5) &&
              !graph.IsLatch(4) && !graph.IsAnd(5), "gate reset circuit kinds");
    Check(model.IsLatch(MkLit(3)) && model.IsAnd(~MkLit(4)) && model.IsLatch(MkLit(5)) &&
              !model.IsLatch(MkLit(4)) && !model.IsAnd(MkLit(5)), "gate reset CNF kinds");
    Check(model.GetPropertyCOIInputs() == std::vector<Var>{1, 2}, "reset constraint inputs");
    const Lit gatePrime = model.EnsurePrimeK(MkLit(4), 1);
    Check(VarOf(gatePrime) > model.NumVar() && model.EnsurePrimeK(~MkLit(4), 1) == ~gatePrime,
          "gate between two latches needs its own unrolling variable");
}

static void SolverMaxVar() {
    Settings settings;
    Log log(0, false);
    Model model(settings, log, ReadCircuit("aag 1 1 0 0 0 1\n2\n2\n"));
    for (auto kind : {MCSATSolver::minicore, MCSATSolver::minisat, MCSATSolver::cadical, MCSATSolver::kissat}) {
        SATSolver solver(model, kind);
        const SATSolver &view = solver;
        const Var bound = view.MaxVar();
        Check(bound >= model.NumVar() && view.MaxVar() == bound, "MaxVar changed the bound");
        const Var aux = solver.GetNewVar();
        Check(aux == bound + 1 && view.MaxVar() == aux, "MaxVar consumed an ID");
        solver.AddClause({MkLit(aux + 5)});
        Check(view.MaxVar() >= aux + 5, "MaxVar missed a clause variable");
    }
}

static void L2SNumbering() {
    auto aig = ReadCircuit("aag 4 3 1 0 0 0 0 1\n2\n4\n6\n8 6 0\n1\n8\n");
    Settings settings;
    settings.alg = MCAlgorithm::L2S;
    settings.eq = 0;
    Log log(0, false);
    Model model(settings, log, aig);
    Check(model.GetCircuitGraph()->modelLatches == std::vector<Var>{4}, "L2S raw latch");
    auto checker = CreateBitLevelChecker(settings, model, log);
    Check(checker->Run() == CheckResult::Unsafe, "L2S lost a fair loop");
    Check(model.IsInput(MkLit(1)) && !model.IsInput(MkLit(2)) && model.IsInput(MkLit(3)),
          "L2S save input spans a latch");
    Check(model.GetPropertyCOIInputs() == std::vector<Var>{1, 3}, "L2S property input order");
    Check(model.LookupPrime(MkLit(2)) == MkLit(1), "L2S rebuilt next value");
}

static void InnardAssignments() {
    // g = a & b, a' = !b, b' = input. The current and next gate values differ.
    auto aig = ReadCircuit("aag 4 1 2 0 1 1\n2\n4 7 0\n6 2 1\n8\n8 6 4\n");
    Settings settings;
    settings.eq = 0;
    settings.internalSignals = true;
    Log log(0, false);
    Model model(settings, log, aig);
    Check(model.GetNumLatches() == 2 && model.GetNumStateVars() == 3, "state variable count");
    Lit a = MkLit(model.GetModelLatches()[0]);
    Lit b = MkLit(model.GetModelLatches()[1]);
    Lit g = model.GetBad();
    Lit input = MkLit(model.GetModelInputs()[0]);
    Check(model.IsAnd(g) && !model.IsLatch(g) && model.GetInnardLevel(g) == 1,
          "innard changed the circuit node kind");

    for (auto backend : {MCSATSolver::minicore, MCSATSolver::minisat, MCSATSolver::cadical}) {
        SATSolver solver(model, backend);
        solver.AddTrans();
        Check(solver.Solve({input, a, ~b}), "expected a valid assignment");
        Check(solver.GetAssignment(true).first == Cube{input}, "successor must use current inputs");
        Check(solver.GetAssignment(false).second == Cube{a, ~b, ~g}, "current state");
        Check(solver.GetAssignment(true).second == Cube{a, b, g}, "next state");
        Check(solver.Solve({~input, a, b}), "expected a second valid assignment");
        Check(solver.GetAssignment(false).second == Cube{a, b, g}, "second current state");
        Check(solver.GetAssignment(true).second == Cube{~a, ~b, ~g}, "second next state");
    }
}

static void InnardInitialState() {
    // a and b stay zero. The cube {a & b} contradicts the initial state
    // even though it contains no latch literal that conflicts with a reset.
    auto aig = ReadCircuit("aag 5 0 4 0 1 1\n2 2 0\n4 4 0\n6 10 0\n8 6 0\n8\n10 2 4\n");
    Settings settings;
    settings.alg = MCAlgorithm::FCAR;
    settings.eq = 0;
    settings.internalSignals = true;
    Log log(0, false);
    Model model(settings, log, aig);
    Check(model.GetInnards().size() == 1, "missing internal gate");
    auto checker = CreateBitLevelChecker(settings, model, log);
    Check(checker->Run() == CheckResult::Safe, "FCAR accepted an impossible initial cube");

    // BCAR's invariant must contain I and exclude c=1, d=0, which leads to bad.
    settings.alg = MCAlgorithm::BCAR;
    checker = CreateBitLevelChecker(settings, model, log);
    Check(checker->Run() == CheckResult::Safe, "BCAR rejected a safe circuit");
    WitnessBuilder builder(settings, log, model);
    builder.BeginWitness();
    checker->RefineWitnessPropertyLit(builder);
    auto holds = [&](unsigned state) {
        auto *w = builder.m_witnessAig;
        std::vector<unsigned> values(w->maxvar + 1);
        for (unsigned i = 0; i < 4; ++i) values[i + 1] = (state >> i) & 1;
        auto value = [&](unsigned l) { return values[l >> 1] ^ (l & 1); };
        for (unsigned i = 0; i < w->num_ands; ++i) {
            const auto &g = w->ands[i];
            values[g.lhs >> 1] = value(g.rhs0) & value(g.rhs1);
        }
        return value(builder.GetPropertyLit());
    };
    Check(holds(0), "BCAR witness excludes the initial state");
    for (unsigned s = 0; s < 16; ++s) {
        if (!holds(s)) continue;
        const unsigned next = (s & 3) | ((s & 3) == 3 ? 4 : 0) | ((s & 4) << 1);
        Check(!(s & 8) && holds(next), "BCAR witness is unsafe or not inductive");
    }
}

static void InnardSafetyQueries() {
    // g = a & b, h = !a & b. Both a and b reset to zero. The latch c
    // keeps the two clauses non-unit until the query assumes !c.
    auto aig = ReadCircuit("aag 5 0 3 0 2 1\n2 10 0\n4 10 0\n6 8 1\n6\n8 4 2\n10 4 3\n");
    Settings settings;
    settings.eq = 0;
    settings.internalSignals = true;
    Log log(0, false);
    Model model(settings, log, aig);
    Check(model.GetInnards().size() == 2, "missing state gates");
    Lit g = MkLit(model.GetInnards()[0]), h = MkLit(model.GetInnards()[1]);
    Lit c = MkLit(model.GetModelLatches()[2]);
    IC3 checker(settings, model, log);
    checker.Init();
    checker.Extend();
    auto frame = checker.m_transSolvers[1];
    frame->AddUC({~g, ~c});
    frame->AddUC({~h, ~c});
    frame->SetTempDomainCOI({~c});
    Check(!frame->Solve({~c}), "mutually exclusive internal gates both true");
    Check(frame->Solve({c}), "legal state blocked");

    Check(checker.InitiationCheck({g}), "gate contradicts initial latches");
    Check(!checker.InitiationCheck({~g}), "negated gate holds initially");

    auto stable = ReadCircuit("aag 3 0 2 0 1 1\n2 2 0\n4 4 0\n6\n6 4 2\n");
    Model hold(settings, log, stable);
    IC3 ic3(settings, hold, log);
    ic3.Init();
    ic3.Extend();
    Check(ic3.IsInductive({hold.GetBad()}, ic3.m_transSolvers[1]),
          "stable gate must remain false when false");
}

static void InnardsRejectJustice() {
    auto aig = ReadCircuit("aag 1 0 1 0 0 0 0 1\n2 2 0\n1\n2\n");
    Settings settings;
    settings.internalSignals = true;
    Log log(0, false);
    try {
        Model model(settings, log, aig);
    } catch (const std::invalid_argument &) {
        return;
    }
    throw std::runtime_error("Model accepted --is for a justice property");
}

static void IncrementalNumbering() {
    // Inputs 1, 2 and latch 3 are outside the cone. Gate 8 is the bad signal.
    auto aig = ReadCircuit("aag 8 2 5 0 1 1\n2\n4\n6 6 0\n8 0 1\n10 8 1\n"
                           "12 10 1\n14 12 1\n16\n16 14 12\n");
    Settings settings;
    settings.eq = 0;
    settings.internalSignals = true;
    settings.solver = MCSATSolver::minisat;
    Log log(0, false);
    Model model(settings, log, aig);
    Check(model.GetInnards().size() == 1 && model.NumVar() == 7, "compact in-memory model");
    const Lit gate = MkLit(model.GetInnards().front());
    const Lit next = model.LookupPrime(gate);
    const Var constant = model.TrueId();
    Check(!model.IsLatch(gate) && model.FromCNFLit(gate) == MkLit(8), "internal gate mapping");
    auto checkAuxiliary = [&](Lit lit) {
        Check(!model.IsInput(lit) && !model.IsLatch(lit) && !model.IsAnd(lit),
              "auxiliary variable classified as a circuit node");
    };
    checkAuxiliary(LIT_FALSE);
    checkAuxiliary(~MkLit(constant));
    checkAuxiliary(next);
    auto frame = std::make_shared<SATSolver>(model, settings.solver);
    auto lift = std::make_shared<SATSolver>(model, settings.solver);
    frame->AddTrans();
    lift->AddTrans();
    IC3 checker(settings, model, log);
    for (int k = 1; k <= 100; ++k) {
        const Lit unrolled = model.EnsurePrimeK(gate, k + 1);
        checkAuxiliary(unrolled);
        const Var reserved = lift->GetNewVar();
        lift->AddClause({~MkLit(reserved)});
        const Lit added = ExtendKLive(model, {frame}, lift);
        Check(VarOf(added) > reserved && VarOf(added) > VarOf(unrolled), "KLive ID collision");
        checkAuxiliary(unrolled);
        checkAuxiliary(MkLit(reserved));
        Check(!model.IsLatch(gate) && !model.IsAnd(added) &&
                  model.IsAnd(gate) && model.IsAnd(model.GetBad()), "KLive variable kinds");
        Check(model.TrueId() == constant && model.LookupPrime(gate) == next &&
                  model.EnsurePrimeK(gate, k + 1) == unrolled, "KLive changed an existing ID");
        Check(model.IsLatch(added) && model.GetInitialState().back() == ~added &&
                  model.LookupPrime(~added) == ~model.LookupPrime(added), "KLive latch mapping");
        Cube primed{gate, ~gate, added, ~added};
        checker.GetPrimed(primed);
        Check(primed == Cube{next, ~next, model.EnsurePrimeK(added, 1), model.EnsurePrimeK(~added, 1)},
              "priming innards and appended latches");
        Check(model.GetDependencyVec().size() == model.NumVar() + 1, "KLive dependency bound");
        Check(lift->Solve({added}) && lift->Solve({~added}), "auxiliary clause constrained KLive");
    }
}

static void KLiveTemporaryClauses() {
    // One retained input, one latch q. Two released MiniSat activations used to
    // overlap the gates for next(k) and reject valid assignments with q = k = 0.
    auto aig = ReadCircuit("aag 4 3 1 0 0 0 0 1\n2\n4\n6\n8 6 0\n1\n8\n");
    Settings settings;
    settings.alg = MCAlgorithm::KLIVE;
    settings.eq = 0;
    Log log(0, false);
    Model model(settings, log, aig);
    auto lift = std::make_shared<SATSolver>(model, MCSATSolver::minisat);
    lift->AddTrans();
    const Lit q = model.GetBad();
    for (int i = 0; i < 2; ++i) {
        lift->AddTempClause({q});
        Check(lift->Solve({q}), "temporary clause");
        lift->ReleaseTempClause();
    }
    const Lit k = ExtendKLive(model, {}, lift);
    const Lit next = model.LookupPrime(k);
    const Lit bad = model.GetBad();
    const Lit input = MkLit(model.GetModelInputs().front());
    for (bool i : {false, true})
        for (bool a : {false, true})
            for (bool b : {false, true}) {
                Cube c{i ? input : ~input, a ? q : ~q, b ? k : ~k,
                       (a || b) ? next : ~next, (a && b) ? bad : ~bad};
                Check(lift->Solve(c), "valid KLive transition was blocked");
                c[3] = ~c[3];
                Check(!lift->Solve(c), "incorrect KLive next value");
                c[3] = ~c[3];
                c[4] = ~c[4];
                Check(!lift->Solve(c), "incorrect KLive bad value");
            }
}

int main(int argc, char **argv) {
    try {
        if (argc > 1) CompactModel(argv[1]);
        GateResetNumbering();
        SolverMaxVar();
        L2SNumbering();
        InnardInitialState();
        InnardSafetyQueries();
        InnardAssignments();
        InnardsRejectJustice();
        IncrementalNumbering();
        KLiveTemporaryClauses();
        RandomInvariants();
        FeasClosure();
        LivenessContexts();
        PublicGetInv();
        std::cout << "PASS IC3 invariant shrinking\n";
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
