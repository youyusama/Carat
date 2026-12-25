// Build with src/sat/minicore/src/{solver,mlqp}.cpp and -std=c++17 -Isrc/sat/minicore/src
#include "solver.h"
#include <stdexcept>

using namespace minicore;

static void check(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

struct Probe : Solver {
    Probe() { newVarUntil(96); }

    bool hasQueuedVariable() const {
        for (Var v = 0; v < nVars(); ++v)
            if (order_list.inBucket(v)) return true;
        return false;
    }

    // With no clauses every free variable is a decision. Skip the reserved activator.
    std::vector<Lit> decisionsInOrder() {
        check(solve() == l_True, "empty formula must be SAT");
        std::vector<Lit> result;
        for (Lit lit : trail)
            if (var(lit) != 0) result.push_back(lit);
        return result;
    }
};

int main() {
    auto normal = Probe().decisionsInOrder();
    check(normal.size() == 96, "missing decisions");
    std::vector<Lit> cube;
    auto expected = normal;
    for (size_t i = normal.size(); i-- > 0;) {
        if (i % 4 == 0) continue;
        cube.push_back(normal[i]);
        expected[i] = ~normal[i];
    }

    Probe hinted;
    hinted.preferFalse(cube);
    check(hinted.decisionsInOrder() == expected, "phase mode changed order or chose the wrong polarity");

    // The first hinted decision conflicts. The other hint must survive the restart.
    Probe restarted;
    restarted.restart_first = 1;
    restarted.addClause({normal[0], normal[1]});
    restarted.addClause({normal[0], ~normal[1]});
    restarted.preferFalse({normal[0], normal[2]});
    check(restarted.solve() == l_True && restarted.starts > 1 && restarted.value(normal[2]) == l_False,
          "phase hint lost across a restart");

    Lit a = mkLit(1), b = mkLit(2);
    // A conflict during assumption propagation needs no decision queue in either mode.
    for (bool restricted : {false, true}) {
        Probe lazy;
        lazy.setSolveInDomain(restricted);
        for (Var v : {1, 2, 3}) {
            lazy.domainSet()[v] = 1;
            lazy.domainList().push_back(v);
        }
        check(lazy.addClause({~a, b}), "failed to add implication");
        check(lazy.solve({a, ~b}) == l_False && !lazy.hasQueuedVariable(),
              "assumption conflict prepared the decision queue");
        check(lazy.solve({a}) == l_True && lazy.value(b) == l_True && lazy.value(mkLit(3)) != l_Undef,
              "next query did not prepare the decision queue");
        check((lazy.value(mkLit(96)) == l_Undef) == restricted, "wrong decision domain");
    }

    Probe growing;
    growing.preferFalse({~a});
    growing.newVarUntil(256);
    check(growing.solve() == l_True && growing.value(a) == l_True && growing.value(mkLit(256)) == l_False,
          "variables added after preferFalse must use the normal polarity");

    Probe limited;
    limited.setRestartLimit(0);
    limited.preferFalse({~a});
    check(limited.solve() == l_Undef, "expected a solve without search");
    limited.setRestartLimit(-1);
    check(limited.solve() == l_True && limited.value(a) == l_False, "phase hint survived an unknown result");

    Probe restricted;
    restricted.setSolveInDomain(true);
    restricted.domainSet()[var(b)] = 1;
    restricted.domainList().push_back(var(b));
    restricted.preferFalse({~a, ~b});
    check(restricted.solve() == l_True && restricted.value(a) == l_Undef && restricted.value(b) == l_True,
          "out-of-domain variable consumed a decision");

    Probe solver;
    solver.preferFalse({a, ~b});
    check(solver.solve({a, ~b}) == l_True, "hints must respect assumptions");
    check(solver.solve() == l_True && solver.value(a) == l_True && solver.value(b) == l_False,
          "unused hints leaked into the next solve");

    solver.preferFalse({a, ~b});
    check(solver.addTempClause({~a, b}), "temporary clause failed");
    check(solver.solve({a, ~b}) == l_False, "hints changed UNSAT");
    solver.releaseTempClause();
    check(solver.solve() == l_True && solver.value(a) == l_True, "hints survived UNSAT");

    solver.preferFalse({a, ~b});
    check(solver.solve() == l_True && solver.value(a) == l_False && solver.value(b) == l_True,
          "wrong polarity for signed literals");

    solver.preferFalse({~a});
    solver.preferFalse({b});
    check(solver.solve() == l_True && solver.value(a) == l_False && solver.value(b) == l_False,
          "the latest phase preference should replace the previous one");
}
