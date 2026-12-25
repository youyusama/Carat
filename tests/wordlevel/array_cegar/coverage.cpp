#include "array_cegar/ArrayAbstraction.h"
#include "WLSimulator.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace car;
using namespace car::arrays;
using Build = ArrayAbstraction::BuildResult;
using List = std::vector<unsigned>;
using Mask = uint64_t;
constexpr Mask all = ~Mask{0};
constexpr CoverageMode modes[]{CoverageMode::DC, CoverageMode::GC, CoverageMode::UC, CoverageMode::OC};

void Check(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

struct Fixture {
    Btor2IR ir;
    Id a, x, b, y;

    Id Add(Btor2Tag tag, Id sort, std::initializer_list<Id> args = {}) {
        Btor2IRNode node;
        node.id = ir.FreshId();
        node.tag = tag;
        node.sortId = sort;
        node.nargs = static_cast<uint32_t>(args.size());
        std::copy(args.begin(), args.end(), node.args.begin());
        ir.AddNode(node);
        return node.id;
    }

    explicit Fixture(unsigned width, bool extra = false, bool deadEnd = false) {
        const auto bit = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 1});
        const auto index = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, width});
        const auto array = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_array, 0, index, bit});
        const auto one = Add(BTOR2_TAG_one, bit);
        a = Add(BTOR2_TAG_input, array);
        x = Add(BTOR2_TAG_input, index);
        Add(BTOR2_TAG_read, bit, {a, x});
        if (extra) {
            b = Add(BTOR2_TAG_input, array);
            y = Add(BTOR2_TAG_input, index);
            Add(BTOR2_TAG_read, bit, {a, y});
            Add(BTOR2_TAG_read, bit, {b, x});
        }
        if (deadEnd) {
            Id alive = Add(BTOR2_TAG_state, bit);
            Id zero = Add(BTOR2_TAG_zero, bit);
            Add(BTOR2_TAG_init, bit, {alive, one});
            Add(BTOR2_TAG_next, bit, {alive, zero});
            Add(BTOR2_TAG_constraint, 0, {alive});
        }
        Add(BTOR2_TAG_bad, 0, {one});
    }
};

unsigned Count(unsigned bits) {
    unsigned n = 0;
    for (; bits; bits &= bits - 1) ++n;
    return n;
}

// End-of-trace definitions only. No state recurrence or generated gate is
// used to decide whether this assignment should be admitted.
std::array<bool, 4> Reference(const List &visits, const List &delays, const List &p) {
    int last[8];
    std::fill_n(last, 8, -1);
    unsigned seen = 0;
    for (size_t t = 0; t < visits.size(); ++t) {
        last[visits[t]] = static_cast<int>(t);
        seen |= 1u << visits[t];
    }
    const int end = static_cast<int>(visits.size()) - 1;
    unsigned selected = 0, due = 0;
    int previous = end + 1;
    bool dc = true, gc = true, uniqueHits = true, sorted = true;
    for (unsigned i = 0; i < p.size(); ++i) {
        const int target = end - static_cast<int>(delays[i]);
        dc &= target >= 0 && p[i] == visits[target];
        if (target >= 0) due |= 1u << visits[target];

        // GC searches from the target backwards, then from the endpoint.
        auto missed = [&](int from) {
            for (int t = from; t >= 0; --t)
                if (!(selected & (1u << visits[t]))) return t;
            return -1;
        };
        int choice = missed(target);
        if (choice < 0) choice = missed(end);
        gc &= choice < 0 || p[i] == visits[choice];

        if (last[p[i]] >= 0) {
            if (selected & (1u << p[i])) uniqueHits = false;
            if (last[p[i]] >= previous) sorted = false;
        }
        previous = last[p[i]];
        selected |= 1u << p[i];
        if (gc) {
            Check(!(due & ~selected), "GC missed a due target in a prefix");
            Check(Count(seen & selected) == std::min(i + 1, Count(seen)),
                  "GC did not maximize prefix coverage");
        }
    }
    const bool uc = uniqueHits && !(due & ~selected) &&
                    Count(seen & selected) == std::min<unsigned>(p.size(), Count(seen));
    return {dc, gc, uc, uc && sorted};
}

// Execute the actual emitted IR. Each bit of a uint64_t represents a separate
// selector assignment. Only the operators emitted for this fixture are needed.
class Lanes {
    using Word = std::array<Mask, 3>;
    const Btor2IR &ir;
    std::vector<Word> initial, current, nextState;
    std::vector<unsigned> widths;
    std::vector<std::pair<Id, Id>> updates;

    Mask Get(Id ref, unsigned bit = 0) const {
        return ref < 0 ? ~current.at(-ref)[bit] : current.at(ref)[bit];
    }

  public:
    explicit Lanes(const Build &build) : ir(build.IR()) {
        Id maxId = 0;
        for (const auto &n : ir.Nodes()) maxId = std::max(maxId, n.id);
        initial.resize(maxId + 1);
        nextState.resize(maxId + 1);
        widths.resize(maxId + 1);
        for (const auto &n : ir.Nodes()) {
            if (n.sortId) widths[n.id] = ir.Sort(n.sortId).width;
            Check(widths[n.id] <= 3, "unexpected test width");
            if (n.tag == BTOR2_TAG_one) initial[n.id][0] = all;
            if (n.tag == BTOR2_TAG_next) updates.emplace_back(n.args[0], n.args[1]);
            if (n.tag == BTOR2_TAG_init) {
                const auto tag = ir.Node(n.args[1]).tag;
                Check(tag == BTOR2_TAG_zero || tag == BTOR2_TAG_one, "nonconstant fixture init");
                initial[n.args[0]][0] = tag == BTOR2_TAG_one ? all : 0;
            }
        }
    }

    void Selector(Id id, unsigned lane, unsigned value) {
        for (unsigned bit = 0; bit < widths[id]; ++bit)
            if (value & (1u << bit)) initial[id][bit] |= Mask{1} << lane;
    }

    Mask Execute(Id x, const List &visits) {
        current = initial;
        Mask bad = 0;
        for (unsigned visit : visits) {
            for (unsigned bit = 0; bit < widths[x]; ++bit) current[x][bit] = (visit & (1u << bit)) ? all : 0;
            for (const auto &n : ir.Nodes()) {
                auto &result = current[n.id][0];
                const auto &[a, b, c] = n.args;
                switch (n.tag) {
                case BTOR2_TAG_input:
                case BTOR2_TAG_state:
                case BTOR2_TAG_zero:
                case BTOR2_TAG_one:
                case BTOR2_TAG_init:
                case BTOR2_TAG_next: break;
                case BTOR2_TAG_ite: result = (Get(a) & Get(b)) | (~Get(a) & Get(c)); break;
                case BTOR2_TAG_implies: result = ~Get(a) | Get(b); break;
                case BTOR2_TAG_and: result = Get(a) & Get(b); break;
                case BTOR2_TAG_or: result = Get(a) | Get(b); break;
                case BTOR2_TAG_eq:
                    result = all;
                    for (unsigned bit = 0; bit < widths.at(std::abs(a)); ++bit)
                        result &= ~(Get(a, bit) ^ Get(b, bit));
                    break;
                case BTOR2_TAG_bad: bad = Get(a); break;
                case BTOR2_TAG_constraint:
                    Check(Get(a) == all, "coverage restricted an intermediate frame");
                    break;
                default: throw std::runtime_error("unexpected IR operation in coverage fixture");
                }
            }
            // Simultaneous update, even if a next expression is another latch.
            for (const auto &[state, value] : updates)
                for (unsigned bit = 0; bit < widths[state]; ++bit) nextState[state][bit] = Get(value, bit);
            for (const auto &[state, value] : updates) current[state] = nextState.at(state);
        }
        return bad;
    }
};

List Unpack(unsigned pattern, unsigned width, unsigned n) {
    List values(n);
    for (auto &v : values) {
        v = pattern & ((1u << width) - 1);
        pattern >>= width;
    }
    return values;
}

struct Counts {
    size_t configurations{0}, assignments{0}, shortPrefixes{0};
};

void CheckSequence(unsigned width, const List &delays, const std::vector<List> &strings, Counts *counts) {
    Fixture m(width);
    const unsigned k = static_cast<unsigned>(delays.size());
    const unsigned assignments = 1u << (width * k);
    const unsigned maxDelay = delays.empty() ? 0 : *std::max_element(delays.begin(), delays.end());
    const unsigned sumDelay = std::accumulate(delays.begin(), delays.end(), 0u);
    const bool atCapacity = k == (1u << width);
    const unsigned firstMode = atCapacity ? 1 : 0; // DC expands at saturation.
    std::vector<ArrayAbstraction> owners;
    std::vector<Build> builds;
    owners.reserve(4);
    builds.reserve(4);
    for (unsigned i = firstMode; i < 4; ++i) {
        ArrayOptions options;
        options.coverage = modes[i];
        options.earlyExpand = false;
        auto &a = owners.emplace_back(m.ir, options);
        auto p = a.InitialPrecision();
        for (unsigned d : delays) p.targets.push_back({m.a, Address::Native(m.x), d});
        auto &build = builds.emplace_back(a.Build(p));
        const unsigned states[]{sumDelay, k ? 2 * sumDelay + k - 1 : 0, k ? maxDelay + k + 2 : 0,
                                k ? maxDelay + k + 1 : 0};
        Check(build.Ports().guardStates == states[i], "unexpected guard state count");
        Check(build.PrefixLength() == (i == 0 ? maxDelay : 0), "bad prefix length");
    }

    std::vector<std::array<bool, 4>> exists(strings.size());
    for (unsigned base = 0; base < assignments; base += 64) {
        const unsigned lanes = std::min(64u, assignments - base);
        std::vector<Lanes> simulations;
        std::vector<List> selectors;
        for (unsigned lane = 0; lane < lanes; ++lane) selectors.push_back(Unpack(base + lane, width, k));
        for (const Build &build : builds) {
            auto &sim = simulations.emplace_back(build);
            const auto &targets = build.Snapshot().targets;
            for (unsigned lane = 0; lane < lanes; ++lane)
                for (unsigned i = 0; i < k; ++i)
                    sim.Selector(build.Ports().selector.at(targets[i]), lane, selectors[lane][i]);
        }
        for (size_t s = 0; s < strings.size(); ++s) {
            std::array<Mask, 4> expected{};
            for (unsigned lane = 0; lane < lanes; ++lane) {
                const auto admitted = Reference(strings[s], delays, selectors[lane]);
                for (unsigned i = firstMode; i < 4; ++i)
                    if (admitted[i]) expected[i] |= Mask{1} << lane;
            }
            for (unsigned i = firstMode; i < 4; ++i) {
                Mask actual = simulations[i - firstMode].Execute(m.x, strings[s]);
                if (lanes < 64) actual &= (Mask{1} << lanes) - 1;
                if (actual != expected[i])
                    throw std::runtime_error("guard mismatch for mode " + std::to_string(i) + ", string " +
                                             std::to_string(s) + ", k=" + std::to_string(k));
                exists[s][i] |= actual != 0;
            }
        }
    }
    for (size_t s = 0; s < strings.size(); ++s) {
        const bool shortPrefix = strings[s].size() <= maxDelay;
        if (!atCapacity) Check(exists[s][0] != shortPrefix, "DC prefix boundary");
        for (unsigned i = 1; i < 4; ++i) Check(exists[s][i], "no lifting for a visit string");
        if (counts) {
            ++counts->configurations;
            counts->assignments += assignments;
            counts->shortPrefixes += shortPrefix;
        }
    }
}

void CheckIndependence(CoverageMode mode) {
    Fixture m(2, true);
    ArrayOptions options;
    options.coverage = mode;
    options.earlyExpand = false;
    ArrayAbstraction a(m.ir, options);
    auto p = a.InitialPrecision();
    p.targets = {
        {m.a, Address::Native(m.x), 0}, {m.b, Address::Native(m.x), 0}, {m.a, Address::Native(m.y), 0}};
    auto build = a.Build(p);
    WLTrace choices;
    choices.steps.resize(2);
    for (const auto &[target, selector] : build.Ports().selector)
        choices.steps[0].stateValues[selector] = BitVector::One(2);
    for (auto id : {m.x, m.y}) choices.steps[1].inputValues[id] = BitVector::One(2);
    WLSimulator sim(build.IR());
    auto exec = sim.Simulate(choices, {}, WLSimulator::MissingChoices::Zero);
    Check(exec.constraintsHold[0] && exec.constraintsHold[1] && !exec.bad[0] && exec.bad[1],
          "sequence guards leaked across groups or into constraints");
    // x=1,y=0. Their own selectors miss, though both values occur in the group.
    choices.steps[1].inputValues[m.y] = BitVector::Zero(2);
    choices.steps[0].stateValues[build.Ports().selector.at(p.targets[0])] = BitVector::Zero(2);
    exec = sim.Simulate(choices, {}, WLSimulator::MissingChoices::Zero);
    Check(exec.constraintsHold[1] && !exec.bad[1], "different address sequences shared a hit");
}

void CheckDeadEnd(CoverageMode mode) {
    Fixture m(2, false, true);
    ArrayOptions options;
    options.coverage = mode;
    ArrayAbstraction a(m.ir, options);
    auto p = a.InitialPrecision();
    p.targets.push_back({m.a, Address::Native(m.x), 2});
    auto build = a.Build(p);
    WLTrace choices;
    choices.steps.resize(2);
    auto exec = WLSimulator(build.IR()).Simulate(choices, {}, WLSimulator::MissingChoices::Zero);
    Check(exec.constraintsHold[0] && !exec.constraintsHold[1], "wrong dead-end fixture");
    Check(exec.bad[0] == (mode != CoverageMode::DC), "initial bad lost on a short prefix");
    Check(build.PrefixLength() == (mode == CoverageMode::DC ? 2 : 0), "dead-end prefix length");
}

void CheckWitness(CoverageMode mode) {
    Fixture m(1);
    const Id array = m.ir.Node(m.a).sortId;
    const Id bit = m.ir.Sort(array).elementSort;
    const Id b = m.Add(BTOR2_TAG_input, array);
    const Id eq = m.Add(BTOR2_TAG_eq, bit, {m.a, b});
    const Id ne = m.Add(BTOR2_TAG_neq, bit, {b, m.a});
    ArrayOptions options;
    options.coverage = mode;
    ArrayAbstraction a(m.ir, options);
    auto p = a.InitialPrecision();
    const Pair &q = a.Comparisons().at(eq);
    p.targets.push_back({m.a, Address::Witness(q), 0});
    auto build = a.Build(p);
    const auto &ports = build.Ports();
    const auto &pair = ports.pairs.at(q);
    Check(ports.pairs.size() == 1 && ports.scalar.at(ne) == -ports.scalar.at(eq),
          "reversed comparisons failed to share an equality bit");

    // p=0 throughout. At t=0, e=0, omega=1, and the miss ports differ.
    // At t=1, e=1 via nu(0), omega=0, and both read the same cell value.
    WLTrace choices;
    choices.steps.resize(2);
    auto &first = choices.steps[0].inputValues;
    first[pair.omega] = BitVector::One(1);
    first[pair.left.miss] = BitVector::One(1);
    first[pair.nextInput] = BitVector::One(1);
    WLSimulator sim(build.IR());
    auto exec = sim.Simulate(choices, {pair.equal}, WLSimulator::MissingChoices::Zero);
    Check(exec.constraintsHold[0] && exec.constraintsHold[1] && !exec.bad[0] && exec.bad[1] &&
              exec.observations[0].at(pair.equal).IsZero() && exec.observations[1].at(pair.equal).IsOne(),
          "witness, equality and frozen selector were not independent");
    choices.steps[1].inputValues[ports.points.at(m.a).front().cells.at(b)] = BitVector::One(1);
    exec = sim.Simulate(choices, {}, WLSimulator::MissingChoices::Zero);
    Check(!exec.constraintsHold[1], "equal arrays must agree at a selected address");

    p.full.insert(m.a);
    auto full = a.Build(p);
    const auto &exact = full.Ports().pairs.at(q);
    Check(exact.equal && exact.nextInput && !exact.omega && !exact.left.miss && !exact.right.miss &&
              full.Ports().selector.empty() && full.Ports().guardStates == 0,
          "full expansion retained a witness or lost the comparison state");
    WLTrace final;
    final.steps.resize(1);
    WLSimulator expanded(full.IR());
    exec = expanded.Simulate(final, {}, WLSimulator::MissingChoices::Zero);
    Check(!exec.constraintsHold[0], "full comparison allowed false inequality");
    final.steps[0].inputValues[full.Ports().points.at(m.a).at(1).cells.at(b)] = BitVector::One(1);
    exec = expanded.Simulate(final, {}, WLSimulator::MissingChoices::Zero);
    Check(exec.constraintsHold[0], "full comparison missed the last address");
    final.steps[0].stateValues[exact.equal] = BitVector::One(1);
    exec = expanded.Simulate(final, {}, WLSimulator::MissingChoices::Zero);
    Check(!exec.constraintsHold[0], "full comparison allowed false equality");
}

void CheckSaturation() {
    Fixture m(1);
    ArrayOptions options;
    options.coverage = CoverageMode::DC;
    options.earlyExpand = false;
    ArrayAbstraction a(m.ir, options);
    auto p = a.InitialPrecision();
    p.targets.push_back({m.a, Address::Native(m.x), 1});
    auto before = a.Build(p);
    Check(before.PrefixLength() == 1, "DC first delayed target");
    RefinementBatch batch;
    batch.targets.insert({m.a, Address::Native(m.x), 0});
    auto after = a.Build(a.ExtendPrecision(before, batch).value());
    Check(after.Snapshot().full.count(m.a) && after.PrefixLength() == 0 && after.Ports().selector.empty() &&
              after.Ports().guardStates == 0,
          "DC did not retire a saturated sequence");
    const auto &read = after.Ports().reads.begin()->second;
    Check(!read.miss, "expanded read still has a miss port");

    // For visits (1,0,0), DC delays (1,0) would let both selectors pick 0.
    // The full encoding must also observe address 1 at the first frame.
    WLTrace choices;
    choices.steps.resize(3);
    auto &initial = choices.steps.front().inputValues;
    initial[m.x] = BitVector::One(1);
    initial[after.Ports().points.at(m.a).at(1).cells.at(m.a)] = BitVector::One(1);
    auto exec = WLSimulator(after.IR()).Simulate(choices, {read.value}, WLSimulator::MissingChoices::Zero);
    Check(exec.observations[0].at(read.value).IsOne() && exec.observations[1].at(read.value).IsZero(),
          "full encoding lost a free input value");
}

void CheckLimits(CoverageMode mode) {
    Fixture m(80);
    ArrayOptions options;
    options.coverage = mode;
    ArrayAbstraction a(m.ir, options);
    auto p = a.InitialPrecision();
    p.targets.push_back({m.a, Address::Native(m.x), 1});
    Check(a.Build(p).Ports().selector.size() == 1, "wide symbolic index was truncated");
    for (bool full : {false, true}) {
        p.targets.front().delay = std::numeric_limits<unsigned>::max();
        if (full) p.full.insert(m.a);
        bool rejected = false;
        try {
            a.Build(p);
        } catch (const std::overflow_error &) {
            rejected = true;
        }
        Check(rejected, "unrepresentable delay or address domain was truncated");
    }
}

void CheckDeepMixedDAG() {
    Fixture m(2);
    const Id arraySort = m.ir.Node(m.a).sortId;
    const Id bit = m.ir.Sort(arraySort).elementSort;
    Id term = m.a;
    constexpr unsigned depth = 8193;
    for (unsigned i = 0; i < depth; ++i) {
        const Id read = m.Add(BTOR2_TAG_read, bit, {term, -m.x});
        term = m.Add(BTOR2_TAG_write, arraySort, {term, -m.x, -read});
    }
    const Id last = m.Add(BTOR2_TAG_read, bit, {term, -m.x});
    Btor2IR reversed;
    reversed.CopySortsFrom(m.ir);
    for (auto it = m.ir.Nodes().rbegin(); it != m.ir.Nodes().rend(); ++it) reversed.AddNode(*it);
    ArrayAbstraction a(reversed);
    auto p = a.InitialPrecision();
    p.targets.push_back({m.a, Address::Native(-m.x), 0});
    auto build = a.Build(p);
    Check(build.IR().Nodes().size() < 6 * depth, "shared DAG duplicated during translation");
    WLTrace choices;
    choices.steps.resize(1);
    choices.steps[0].stateValues[build.Ports().selector.begin()->second] = BitVector::Ones(2);
    const Id value = build.Ports().scalar.at(last);
    auto exec = WLSimulator(build.IR()).Simulate(choices, {value}, WLSimulator::MissingChoices::Zero);
    Check(exec.bad[0] && exec.observations[0].at(value).IsOne(), "deep signed address coverage");
}

} // namespace

int main() {
    try {
        Counts counts;
        std::vector<List> strings;
        for (unsigned n = 1; n <= 4; ++n)
            for (unsigned pattern = 0; pattern < (1u << (2 * n)); ++pattern)
                strings.push_back(Unpack(pattern, 2, n));
        for (unsigned i = 0; i < 6; ++i) {
            CheckSequence(2, {i}, strings, &counts);
            for (unsigned j = 0; j < 6; ++j) {
                if (i == j) continue;
                CheckSequence(2, {i, j}, strings, &counts);
                for (unsigned k = 0; k < 6; ++k)
                    if (i != k && j != k) CheckSequence(2, {i, j, k}, strings, &counts);
            }
        }
        Check(counts.configurations == 53040 && counts.assignments == 2782560 &&
                  counts.shortPrefixes == 41772,
              "incomplete Appendix C enumeration");
        CheckSequence(2, {}, {{0}, {3, 1, 3}}, nullptr);
        CheckSequence(2, {2, 0, 5, 1}, {{1}, {1, 1, 1}, {1, 0, 1, 2}, {3, 0, 2, 1}}, nullptr);
        CheckSequence(3, {0, 2, 3}, {{1, 3, 3, 3, 6, 3}}, nullptr);
        for (auto mode : modes) {
            CheckIndependence(mode);
            CheckDeadEnd(mode);
            CheckWitness(mode);
            CheckLimits(mode);
        }
        CheckSaturation();
        CheckDeepMixedDAG();
        std::cout << "PASS " << counts.configurations << " configurations, " << counts.assignments
                  << " assignments per encoding, " << counts.shortPrefixes << " short prefixes\n";
    } catch (const std::exception &error) {
        std::cerr << "FAIL " << error.what() << '\n';
        return 1;
    }
}
