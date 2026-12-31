#include "WLCEGAR.h"
#include "Log.h"
#include "model/WLModel.h"
#include "model/Bitblastor.h"
#include "model/PackageResize.h"
#include "SATSolver.h"
#include "ArrayDomain.h"
#include "WLSimulator.h"
#include "array_cegar/ArrayAbstraction.h"

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

namespace car {

struct WLCEGARTestAccess {
    static bool Inject(WLCEGAR &checker, unsigned delay) {
        arrays::RefinementBatch batch;
        const auto &a = checker.m_abstraction;
        if (a.OriginalReads().empty()) throw std::logic_error("fixture lost the read");
        const auto &r = a.OriginalReads().begin()->second;
        batch.targets.insert({a.ArrayGroup(r.array), r.address, delay});
        return checker.ReloadModel(batch);
    }

    static void Exercise(WLCEGAR &checker) {
        if (!Inject(checker, 2) || checker.MaxDelay() != 2) throw std::runtime_error("delay injection failed");
        // Force a subsequent build to exceed the AIGER literal space, without
        // exhausting memory. The installed build must still be the delay-2 one.
        if (Inject(checker, std::numeric_limits<unsigned>::max()) || checker.MaxDelay() != 2)
            throw std::runtime_error("failed rebuild changed active precision");
    }
};
} // namespace car

namespace {
using namespace car;
using namespace car::arrays;
void Check(bool ok, const char *msg) {
    if (!ok) throw std::runtime_error(msg);
}

Btor2IR Example(uint32_t width) {
    Btor2IR ir;
    ir.AddSort({1, BTOR2_TAG_SORT_bitvec, 1});
    ir.AddSort({2, BTOR2_TAG_SORT_bitvec, width});
    ir.AddSort({3, BTOR2_TAG_SORT_array, 0, 2, 1});
    ir.AddNode({10, 0, BTOR2_TAG_state, 3});
    ir.AddNode({20, 0, BTOR2_TAG_state, 3});
    ir.AddNode({21, 0, BTOR2_TAG_init, 3, 2, {20, 10}});
    ir.AddNode({22, 0, BTOR2_TAG_next, 3, 2, {10, 10}});
    ir.AddNode({23, 0, BTOR2_TAG_next, 3, 2, {20, 20}});
    ir.AddNode({30, 0, BTOR2_TAG_input, 2});
    ir.AddNode({31, 0, BTOR2_TAG_zero, 2});
    ir.AddNode({32, 0, BTOR2_TAG_read, 1, 2, {10, -30}});
    ir.AddNode({33, 0, BTOR2_TAG_read, 1, 2, {10, -30}});
    ir.AddNode({34, 0, BTOR2_TAG_read, 1, 2, {10, -31}});
    ir.AddNode({35, 0, BTOR2_TAG_eq, 1, 2, {10, 20}});
    ir.AddNode({36, 0, BTOR2_TAG_neq, 1, 2, {20, 10}});
    ir.AddNode({37, 0, BTOR2_TAG_input, 3});
    ir.AddNode({38, 0, BTOR2_TAG_read, 1, 2, {37, 30}});
    ir.AddNode({39, 0, BTOR2_TAG_bad, 0, 1, {36}});
    return ir;
}

void Commit(CoverageMode mode) {
    auto ir = Example(2);
    ArrayOptions options;
    options.coverage = mode;
    options.earlyExpand = false;
    ArrayAbstraction a(ir, options);
    auto p0 = a.InitialPrecision();
    auto seeded = a.Build(p0);
    Check(p0.targets.size() == 1 && p0.targets.front().address.bits == "11" &&
              a.SelectorCount(seeded) == 0 && a.SlotCount(seeded) == 2 &&
              !seeded.Ports().guardStates && !seeded.PrefixLength() &&
              !seeded.Ports().reads.at(a.OriginalReads().at(34)).miss,
          "one signed constant must bind both roots without a selector or guard");
    // Start without the seed to test canonicalization of a later request for it.
    p0.targets.clear();
    auto initial = a.Build(p0);
    const auto q = a.Comparisons().at(35);
    Check(q == a.Comparisons().at(36) && initial.Ports().pairs.size() == 1 &&
              initial.Ports().scalar.at(35) == -initial.Ports().scalar.at(36),
          "comparison sharing");
    Check(a.ArrayGroup(20) == 10 && a.ArrayGroup(37) == 37, "groups");
    Check(a.RootRead(10, Address::Native(-30)).original == 32 && initial.Ports().reads.size() == 4,
          "ordinary read identity");
    Check(!a.ExtendPrecision(initial, {}), "empty batch progressed");
    RefinementBatch b;
    b.reads.insert(a.RootRead(20, Address::Native(-30)));
    Check(!a.ExtendPrecision(initial, b), "auxiliary port progressed");
    b.reads.clear();
    Formula f{};
    f.op = Op::Pair;
    f.pair = q;
    Expr premise = a.Intern(f);
    Lemma lemma{true, premise, q, true, {}};
    b.lemmas.insert(lemma);
    auto hold = a.Build(a.ExtendPrecision(initial, b).value());
    Check(hold.Ports().monitor.at(q).size() == 1 && hold.Ports().selector.empty(),
          "lemma-only commit failed");
    Check(!a.ExtendPrecision(hold, b), "duplicate lemma progressed");
    b.targets.insert({10, Address::Native(-30), 5});
    b.targets.insert({10, Address::Native(-30), 2});
    auto p = a.Build(a.ExtendPrecision(hold, b).value());
    b.targets.insert({10, Address::Native(-30), 0});
    b.targets.insert({10, Address::Native(-30), 9});
    b.targets.insert({10, Address::Native(-30), 3});
    ArrayAbstraction::Expansions expanded;
    auto capped = a.Build(a.ExtendPrecision(p, b, &expanded).value());
    Check(mode == CoverageMode::DC
              ? expanded.size() == 1 && expanded.at(10) == ArrayAbstraction::ExpansionReason::DCCapacity
              : expanded.empty(), "DC capacity reason");
    unsigned i = 0;
    for (unsigned d : {2, 5, 0, 3}) Check(capped.Snapshot().targets.at(i++).delay == d, "batch order");
    Check(capped.Snapshot().targets.size() == 4 &&
              capped.Snapshot().full.count(10) == (mode == CoverageMode::DC),
          "capacity");
    Check(!a.ExtendPrecision(capped, {b.targets}), "overflow target progressed");
    b = {};
    b.targets.insert({10, Address::Native(-31), 7});
    Check(!a.ExtendPrecision(seeded, b), "a seeded constant advanced twice");
    auto constant = a.Build(a.ExtendPrecision(initial, b).value());
    Check(!constant.PrefixLength() && constant.Snapshot().full.empty() &&
              constant.Snapshot().targets == seeded.Snapshot().targets && !a.SelectorCount(constant),
          "constant normalization");
    b.targets.insert({37, Address::Native(-30), 0});
    bool rejected = false;
    try {
        a.ExtendPrecision(hold, b);
    } catch (const std::invalid_argument &) {
        rejected = true;
    }
    Check(rejected && hold.Snapshot().targets.empty(), "cross-group target accepted");

    options.earlyExpand = true;
    ArrayAbstraction eager(ir, options);
    auto old = eager.Build(eager.InitialPrecision());
    b = {};
    b.targets.insert({10, Address::Native(-30), 5});
    auto two = eager.Build(eager.ExtendPrecision(old, b).value());
    Check(two.Snapshot().targets.size() == 2 && !two.Snapshot().full.count(10), "premature expansion");
    premise = eager.Intern(f);
    b.lemmas.insert({true, premise, q, true, {}});
    b.targets.insert({10, Address::Witness(q), 2});
    auto full = eager.Build(eager.ExtendPrecision(two, b, &expanded).value());
    Check(expanded.size() == 1 && expanded.at(10) == ArrayAbstraction::ExpansionReason::Early,
          "early expansion reason");
    Check(full.Snapshot().full.count(10) && full.Snapshot().lemmas.size() == 1 &&
              full.Ports().monitor.at(q).empty() && !full.Ports().pairs.at(q).omega &&
              full.Ports().selector.empty() && full.Ports().points.at(10).size() == 4 &&
              full.PrefixLength() == 0,
          "failed to retire active group");
}

void InitialConstants() {
    auto ir = Example(2);
    // Read 34 uses -zero. Two writes add addresses 0 and 1, one repeats 3.
    ir.AddNode({40, 0, BTOR2_TAG_one, 2});
    ir.AddNode({41, 0, BTOR2_TAG_ones, 2});
    ir.AddNode({42, 0, BTOR2_TAG_write, 3, 3, {10, 31, 32}});
    ir.AddNode({43, 0, BTOR2_TAG_write, 3, 3, {42, 40, 32}});
    ir.AddNode({44, 0, BTOR2_TAG_write, 3, 3, {43, 41, 32}});
    ir.MutableNode(22).args[1] = 44;
    ArrayAbstraction eager(ir);
    auto full = eager.Build(eager.InitialPrecision());
    Check(full.Snapshot().full.count(10) && eager.SlotCount(full) == 8, "initial 75% expansion");
    ArrayOptions options;
    options.initialConstantSlots = false;
    ArrayAbstraction lazy(ir, options);
    auto initial = lazy.InitialPrecision();
    Check(initial.targets.empty() && initial.full.empty() && initial.pairs == full.Snapshot().pairs,
          "disabling initial constants must skip the initial expansion and preserve comparisons");
    options.initialConstantSlots = true;
    options.earlyExpand = false;
    ArrayAbstraction sparse(ir, options);
    auto partial = sparse.Build(sparse.InitialPrecision());
    Check(partial.Snapshot().full.empty() && sparse.SlotCount(partial) == 6 &&
              sparse.SelectorCount(partial) == 0, "failed to deduplicate fixed read/write addresses");

    auto large = Example(10);
    Id base = 37;
    for (unsigned i = 0; i < 512; ++i) {
        const Id index = large.FreshId(), write = large.FreshId();
        large.AddNode({index, 0, BTOR2_TAG_constd, 2, 0, {}, std::to_string(i)});
        large.AddNode({write, 0, BTOR2_TAG_write, 3, 3, {base, index, 32}});
        base = write;
    }
    ArrayAbstraction bounded(large);
    auto p = bounded.InitialPrecision();
    Check(p.full.empty() && p.targets.size() == 1 && p.targets.front().group == 10,
          "an expensive store chain should skip only its own group");
}

void InvalidPrecision() {
    auto ir = Example(2);
    ir.AddNode({40, 0, BTOR2_TAG_state, 3});
    ir.AddNode({41, 0, BTOR2_TAG_next, 3, 2, {40, 20}});
    ArrayAbstraction model(ir);
    const auto initial = model.Build(model.InitialPrecision());
    const auto q = model.Comparisons().at(35);
    const auto roots = Pair::Make(10, {10}, {40});
    const auto reject = [](auto action, const char *msg) {
        try {
            action();
        } catch (const std::invalid_argument &) {
            return;
        }
        throw std::runtime_error(msg);
    };
    reject([&] { model.Build({}); }, "missing original comparison");
    ArrayAbstraction other(ir);
    reject([&] { other.ExtendPrecision(initial, {}); }, "foreign precision extension");
    RefinementBatch batch;
    batch.pairs.insert(Pair::Make(10, {10}, {37}));
    reject([&] { model.ExtendPrecision(initial, batch); }, "cross-group auxiliary pair");
    batch = {};
    batch.reads.insert(model.RootRead(10, Address::Native(-30)));
    reject([&] { model.ExtendPrecision(initial, batch); }, "original read registered as auxiliary");

    Formula f{};
    f.op = Op::Witness;
    f.pair = roots;
    const auto witness = model.Intern(f);
    f.pair = q;
    const auto otherWitness = model.Intern(f);
    f = {};
    f.op = Op::Equal;
    f.args = {witness, otherWitness};
    reject([&] { model.Intern(f); }, "two different lemma witnesses");
    f.args = {witness};
    reject([&] { model.Intern(f); }, "invalid formula arity");
    f.args.push_back(witness);
    const auto premise = model.Intern(f);
    batch = {};
    batch.lemmas.insert({true, premise, q, false, roots});
    reject([&] { model.ExtendPrecision(initial, batch); }, "unregistered witness");
    batch.pairs.insert(roots);
    batch.targets.insert({10, Address::Witness(roots), 0});
    reject([&] { model.ExtendPrecision(initial, batch); }, "target used a same-batch witness");
    batch.targets.clear();
    auto next = model.Build(model.ExtendPrecision(initial, batch).value());
    Check(next.Ports().pairs.count(roots) && next.Ports().monitor.at(q).size() == 1,
          "missing same-batch lemma dependency");
    auto incomplete = next.Snapshot();
    incomplete.pairs.erase(roots);
    reject([&] { model.Build(incomplete); }, "removed an active formula dependency");
    batch = {};
    batch.lemmas.insert({true, premise, q, false, {}});
    reject([&] { model.ExtendPrecision(next, batch); }, "duplicate lemma with invalid witness");
    batch = {};
    batch.targets.insert({10, Address::Witness(roots), 0});
    auto staged = model.ExtendPrecision(next, batch).value();
    staged.targets.push_back(staged.targets.front());
    reject([&] { model.Build(staged); }, "externally modified precision accepted");
    Check(initial.Snapshot().pairs.size() == 1 && next.Snapshot().targets == initial.Snapshot().targets,
          "invalid extension changed an existing build");
}

// Both an initial-frame lemma and a nonconstant latch reset need "first".
// Check that sharing it across the bitblaster does not change the constraints.
void SharedFirst() {
    auto ir = Example(2);
    ir.AddNode({40, 0, BTOR2_TAG_state, 1});
    ir.AddNode({41, 0, BTOR2_TAG_init, 1, 2, {40, 32}});
    ir.AddNode({42, 0, BTOR2_TAG_next, 1, 2, {40, 40}});
    ArrayAbstraction model(ir);
    Formula f{};
    f.op = Op::First;
    Expr first = model.Intern(f);
    auto p = model.InitialPrecision();
    p.lemmas.insert({false, first, model.Comparisons().at(35), true, {}});
    auto build = model.Build(p);
    auto test = [](const Btor2IR &ir, Id state) {
        WordLayout shared, separate;
        auto a = GenerateWLAig(ir, shared, state);
        auto b = GenerateWLAig(ir, separate);
        Check(state && a->num_latches + 1 == b->num_latches && a->num_constraints == b->num_constraints,
              "initial-step sharing failed");
    };
    test(build.IR(), build.Ports().first);
    PackageResize resized(build.IR());
    test(resized.IR(), resized.BooleanState(build.Ports().first));
}

void SolverQueries() {
    auto ir = Example(2);
    ArrayAbstraction model(ir);
    auto build = model.Build(model.InitialPrecision());
    WordLayout layout;
    Log log(0, false);
    Model bitModel(Settings{}, log, GenerateWLAig(build.IR(), layout));
    for (auto kind : {MCSATSolver::minicore, MCSATSolver::minisat, MCSATSolver::cadical}) {
        SATSolver solver(bitModel, kind);
        Lit x = MkLit(solver.GetNewVar());
        solver.AddClause({x});
        Check(!solver.Solve({~x}) && solver.Solve(), "stale assumptions across SAT calls");
        Lit y = MkLit(solver.GetNewVar());
        solver.AddClause({x, y});
        Check(solver.Solve({y}) && solver.GetModel(VarOf(y)) == T_TRUE &&
              solver.Solve({~y}) && solver.GetModel(VarOf(y)) == T_FALSE,
              "assumptions leaked across opposite queries");
    }
}

// Identical fixed precision for comparing circuit costs before preprocessing.
void Costs(CoverageMode mode) {
    auto ir = Example(3);
    ArrayAbstraction model(ir, {mode});
    auto p = model.InitialPrecision();
    p.targets.clear();
    for (unsigned delay : {2, 0, 1}) p.targets.push_back({10, Address::Native(-30), delay});
    auto build = model.Build(p);
    WordLayout layout;
    auto aig = GenerateWLAig(build.IR(), layout, build.Ports().first);
    Check(model.SelectorCount(build) == 3 && model.SlotCount(build) == 6, "precision changed");
    const char *names[] = {"dc", "gc", "uc", "oc"};
    std::cout << "fixed " << names[static_cast<size_t>(mode)] << " guards=" << build.Ports().guardStates
              << " selectors=3 cells=6"
              << " inputs=" << aig->num_inputs << " latches=" << aig->num_latches << " ands=" << aig->num_ands
              << " constraints=" << aig->num_constraints << '\n';
}

void Wide() {
    auto ir = Example(80);
    ArrayAbstraction a(ir);
    auto p = a.InitialPrecision();
    Check(a.OriginalAddress(-31).bits == std::string(80, '1'), "wide negative constant");
    Check(!AtCapacity(SIZE_MAX, 80) && !EarlyExpand(SIZE_MAX, 80) &&
              EarlyExpand(SIZE_MAX, std::numeric_limits<size_t>::digits) && EarlyExpand(2, 1) &&
              !EarlyExpand(1, 1),
          "capacity arithmetic");
    p.full.insert(10);
    try {
        a.Build(p);
    } catch (const std::overflow_error &) {
        return;
    }
    throw std::runtime_error("oversized expansion accepted");
}
} // namespace

int main(int argc, char **argv) {
    Check(argc == 2, "model path required");
    Wide();
    InitialConstants();
    InvalidPrecision();
    SharedFirst();
    SolverQueries();
    for (auto mode : {CoverageMode::DC, CoverageMode::GC, CoverageMode::UC, CoverageMode::OC}) {
        Commit(mode);
        Costs(mode);
        Settings s;
        s.wlCoverage = mode;
        s.aigFilePath = argv[1];
        Log log(1, false);
        WLModel model(s, log);
        WLCEGAR checker(s, log, model);
        WLCEGARTestAccess::Exercise(checker);
        Check(checker.Run() == CheckResult::Unsafe && checker.GetTrace().steps.size() == 1,
              "lost initial bad with no legal successor");
        Check(WLSimulator(model.SourceIR()).Verify(checker.GetTrace()).kind ==
                  WLSimulator::VerificationKind::Confirmed,
              "invalid source trace");

        // The only possible bad depth is 2. Its successor violates the environment.
        // Exercise both sides of the DC proof boundary, including D=0.
        Settings boundary = s;
        boundary.wlValidateAigTrace = true;
        boundary.aigFilePath = (std::filesystem::path(argv[1]).parent_path() / "boundary.btor2").string();
        WLModel delayed(boundary, log);
        for (unsigned d : {0, 2, 3}) {
            WLCEGAR engine(boundary, log, delayed);
            Check(WLCEGARTestAccess::Inject(engine, d), "boundary delay injection failed");
            Check(engine.Run() == CheckResult::Unsafe && engine.GetTrace().steps.size() == 3,
                  "the guard lost a terminal bad at the prefix boundary");
            Check(WLSimulator(delayed.SourceIR()).Verify(engine.GetTrace()).kind ==
                      WLSimulator::VerificationKind::Confirmed,
                  "invalid source trace at the prefix boundary");
        }
    }
    std::cout << "PASS precision and short prefix checks\n";
}
