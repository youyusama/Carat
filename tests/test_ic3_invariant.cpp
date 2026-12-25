// Exercise ShrinkInv and its public callers with the integration fixture.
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

int main() {
    try {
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
