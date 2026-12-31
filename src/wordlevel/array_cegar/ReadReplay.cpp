#include "ReadReplay.h"
#include "ArrayDomain.h"
#include "Equality.h"
#include "FormulaEvaluation.h"
#include "Replay.h"

#include <btorsim/btorsimbv.h>

#include <algorithm>
#include <cassert>
#include <chrono>
#include <exception>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace car::arrays {

namespace {

bool Endpoint(const WLSimulator::Execution &run) {
    return !run.bad.empty() && run.bad.back() &&
           std::all_of(run.constraintsHold.begin(), run.constraintsHold.end(),
                       [](bool holds) { return holds; });
}

// Retain only nondeterministic ports. In particular, a state lacking next
// may be an AIG input even at time zero, when it still has an initializer.
void KeepFreeChoices(const Btor2IR &ir, WLTrace &choices) {
    if (choices.steps.empty() || choices.steps.size() - 1 > std::numeric_limits<unsigned>::max())
        throw std::runtime_error("array replay requires a nonempty representable trace");
    std::set<Id> init, next;
    std::vector<Id> inputs, states;
    for (const auto &node : ir.Nodes()) {
        if (node.tag == BTOR2_TAG_init) init.insert(node.args[0]);
        if (node.tag == BTOR2_TAG_next) next.insert(node.args[0]);
        if (node.tag == BTOR2_TAG_input) inputs.push_back(node.id);
        if (node.tag == BTOR2_TAG_state) states.push_back(node.id);
    }
    for (size_t t = 0; t < choices.steps.size(); ++t) {
        auto &step = choices.steps[t];
        const auto &defined = t ? next : init;
        for (Id id : defined) step.stateValues.erase(id);
        const auto check = [&](const auto &values, Id id) {
            auto it = values.find(id);
            if (it == values.end() || it->second == BitVector{} ||
                it->second.Width() != ir.Sort(ir.Node(id).sortId).width)
                throw std::runtime_error("missing or malformed decoded port " + std::to_string(id) +
                                         " at frame " + std::to_string(t));
        };
        for (Id id : inputs) check(step.inputValues, id);
        for (Id id : states)
            if (!defined.count(id)) check(step.stateValues, id);
        if (!step.arrayInputValues.empty() || !step.arrayStateValues.empty() ||
            step.inputValues.size() != inputs.size() ||
            step.stateValues.size() + defined.size() != states.size())
            throw std::runtime_error("unexpected port in decoded abstract trace");
    }
}

// Frozen selectors give each address one first hit for the whole trace.
// Copy only free choices. Pointwise init/next recompute the other cells.
void NormalizeDuplicateSlots(const Replay &replay, WLTrace &choices) {
    const auto &model = replay.abstraction;
    const auto &initial = choices.steps.front().stateValues;
    for (const auto &[group, points] : replay.build.Ports().points) {
        if (points.size() < 2 || replay.build.Snapshot().full.count(group)) continue;
        std::unordered_map<std::string, const Point *> first;
        for (const auto &point : points) {
            auto [it, added] = first.try_emplace(initial.at(point.selector).ToBinary(), &point);
            if (added) continue;
            for (const auto &[root, cell] : point.cells) {
                const Id representative = it->second->cells.at(root);
                const bool input = model.IR().Node(root).tag == BTOR2_TAG_input;
                const size_t begin = model.Inits().count(root) ? 1 : 0;
                const size_t end = model.Next().count(root) ? 1 : choices.steps.size();
                for (size_t t = begin; t < end; ++t) {
                    auto &step = choices.steps[t];
                    auto &values = input ? step.inputValues : step.stateValues;
                    values.at(cell) = values.at(representative);
                }
            }
        }
    }
}

ArrayValue FreeArray(const Replay &replay, const WLTrace &choices, Id root, size_t time) {
    const auto &model = replay.abstraction;
    const auto &ir = model.IR();
    const Id group = model.ArrayGroup(root);
    const auto &node = ir.Node(root);
    const auto &step = choices.steps.at(time);
    const auto &data = node.tag == BTOR2_TAG_input ? step.inputValues : step.stateValues;
    const auto &points = replay.build.Ports().points.at(group);
    ArrayValue array;
    array.defaultValue = BitVector::Zero(ir.Sort(ir.Sort(node.sortId).elementSort).width);
    // Full expansion already enumerates the domain once, in address order.
    if (replay.build.Snapshot().full.count(group)) {
        const auto width = model.IndexWidth(group);
        if (!AtCapacity(points.size(), width))
            throw std::runtime_error("incomplete free array in a fully expanded group");
        array.entries.reserve(points.size());
        for (const auto &point : points) {
            assert(!point.selector && point.z == array.entries.size());
            array.entries.push_back({BitVector::FromUInt64(width, point.z), data.at(point.cells.at(root))});
        }
        return array;
    }
    std::map<std::string, ArrayEntry> cells;
    for (const auto &point : points) {
        const auto &index = choices.steps.front().stateValues.at(point.selector);
        const auto &value = data.at(point.cells.at(root));
        auto [it, added] = cells.try_emplace(index.ToBinary());
        if (added)
            it->second = {index, value};
        else if (it->second.value != value)
            throw std::runtime_error("inconsistent same-address cells of free root " + std::to_string(root) +
                                     " at frame " + std::to_string(time));
    }
    array.entries.reserve(cells.size());
    for (auto &cell : cells) array.entries.push_back(std::move(cell.second));
    return array;
}

#ifndef NDEBUG
void CheckShadow(const Replay &replay, const WLTrace &choices, const ReplayFrame &shadow,
                 const std::map<Read, BitVector> &reads, const WLSimulator::Frame &frame) {
    const auto &ports = replay.build.Ports();
    for (const auto &[id, expr] : ports.scalar)
        if (frame.Scalar(expr) != shadow.scalar.at(id))
            throw std::runtime_error("repair passes disagree at source scalar " + std::to_string(id));
    for (const auto &[read, binding] : ports.reads)
        if (frame.Scalar(binding.value) != reads.at(read))
            throw std::runtime_error("repair passes disagree at an ordinary read");
    for (const auto &[group, points] : ports.points) {
        for (const auto &point : points) {
            const auto address = point.selector ? choices.steps.front().stateValues.at(point.selector)
                                                : BitVector::FromUInt64(replay.abstraction.IndexWidth(group),
                                                                        point.z);
            for (const auto &[root, cell] : point.cells) {
                if (frame.Scalar(cell) != ReadAt(shadow.roots.at(root), address))
                    throw std::runtime_error("repair passes disagree at root " + std::to_string(root));
            }
        }
    }
}

void CheckMonitors(const Replay &replay, size_t t, const WLSimulator::Frame &frame) {
    FormulaValues current, previous;
    for (const auto &[q, monitors] : replay.build.Ports().monitor) {
        for (const auto &m : monitors) {
            const auto &l = m.lemma;
            const bool now = Evaluate(replay, t, l.premise, current).IsOne();
            const bool trigger = l.step ? t && Evaluate(replay, t - 1, l.premise, previous).IsOne() : now;
            const bool holds = !trigger || replay.v[t].equal.at(q) == l.positive;
            if (frame.Scalar(m.premise).IsOne() != now ||
                (l.step && frame.Scalar(m.history).IsOne() != trigger) ||
                frame.Scalar(m.signal).IsOne() != holds)
                throw std::logic_error("lemma monitor disagrees with repaired replay");
        }
    }
}
#endif

} // namespace

ReadReplay::ReadReplay(Replay &replay, WLTrace choices)
    : m_replay(replay), m_choices(std::move(choices)), m_shadow(replay.abstraction.IR()),
      m_abstract(replay.build.IR()) {
    replay.abstraction.CheckBuild(replay.build);
    KeepFreeChoices(replay.build.IR(), m_choices);
    NormalizeDuplicateSlots(replay, m_choices);
    ProjectChoices();
}

void ReadReplay::ProjectChoices() {
    auto &R = m_replay;
    const auto &model = R.abstraction;
    const auto &ir = model.IR();
    R.frozen.clear();
    R.v.clear();
    R.concrete.steps.assign(m_choices.steps.size(), {});
    for (const auto &[group, points] : R.build.Ports().points) {
        auto &frozen = R.frozen[group];
        for (const auto &point : points)
            if (point.selector) frozen.insert(m_choices.steps.front().stateValues.at(point.selector).ToBinary());
    }
    for (const auto &node : ir.Nodes()) {
        const bool input = node.tag == BTOR2_TAG_input;
        if (!input && node.tag != BTOR2_TAG_state) continue;
        const bool array = ir.Sort(node.sortId).tag == BTOR2_TAG_SORT_array;
        const size_t begin = !input && model.Inits().count(node.id) ? 1 : 0;
        const size_t end = !input && model.Next().count(node.id) ? 1 : m_choices.steps.size();
        for (size_t t = begin; t < end; ++t) {
            auto &step = R.concrete.steps[t];
            if (array) {
                auto &values = input ? step.arrayInputValues : step.arrayStateValues;
                values.emplace(node.id, FreeArray(R, m_choices, node.id, t));
            } else {
                auto &values = input ? step.inputValues : step.stateValues;
                const auto &src = m_choices.steps[t];
                values.emplace(node.id, (input ? src.inputValues : src.stateValues).at(node.id));
            }
        }
    }
}

bool ReadReplay::ReplayConcrete() {
    auto &choices = m_replay.concrete;
    ++m_replay.simulations;
    const auto run = m_shadow.Simulate(choices, {});
    for (size_t t = 0; t < run.bad.size(); ++t) {
        if (!run.constraintsHold[t]) break;
        if (run.bad[t]) {
            choices.steps.resize(t + 1);
            return true;
        }
    }
    return false;
}

Id ReadReplay::AddressExpression(const Address &address) const {
    assert(address.kind == Address::Kind::Native);
    const auto &scalar = m_replay.build.Ports().scalar;
    return address.id < 0 ? -scalar.at(-address.id) : scalar.at(address.id);
}

BitVector ReadReplay::OriginalValue(const Address &address, size_t time) const {
    if (address.kind == Address::Kind::Constant) return address.ConstantValue();
    return m_pi.observations.at(time).at(AddressExpression(address));
}

bool ReadReplay::SimulateAbstract() {
    std::set<Id> observe;
    const auto &ports = m_replay.build.Ports();
    for (const auto &[q, binding] : ports.pairs) {
        observe.insert(binding.equal);
#ifndef NDEBUG
        // Only the empty-repair cross-check reads witnesses from pi_A.
        if (binding.omega) observe.insert(binding.omega);
#endif
    }
    for (const auto &[read, binding] : ports.reads)
        if (read.address.kind != Address::Kind::Constant) observe.insert(AddressExpression(read.address));
    ++m_replay.simulations;
    m_pi = m_abstract.Simulate(m_choices, {observe.begin(), observe.end()});
    return Endpoint(m_pi);
}

struct ReadReplay::Corrections {
    const std::set<ReadEvent> *active;
    History *history;
    // The choices map is stable across both simulations. Only values in
    // the dedicated miss ports are exchanged, never the map entries.
    std::vector<std::pair<BitVector *, BitVector>> patches;
#ifndef NDEBUG
    std::vector<std::map<Read, BitVector>> readValues;
#endif

    void SwapInputs() noexcept {
        for (auto &[input, value] : patches) std::swap(*input, value);
    }
};

bool ReadReplay::Repair(const std::set<ReadEvent> *active, const Observer &observe, bool saveHistory) {
    const size_t length = m_choices.steps.size();
    if (m_pi.observations.size() != length)
        throw std::runtime_error("read repair requires abstract observations");
    if (!active) {
        m_candidates.clear();
        m_replay.v.clear();
    }
    Corrections trial;
    trial.active = active;
    trial.history = !active && saveHistory ? &m_replay.v : nullptr;
#ifndef NDEBUG
    History shadow;
    if (!trial.history) trial.history = &shadow;
    trial.readValues.resize(length);
#endif
    if (trial.history) trial.history->resize(length);

    SimulateWithReadCorrections(trial);
    return ReplayPatchedAbstraction(trial, observe);
}

void ReadReplay::SimulateWithReadCorrections(Corrections &trial) {
    const auto &model = m_replay.abstraction;
    const auto &ports = m_replay.build.Ports();
    // Recompute the address at every trial. An upstream correction can
    // expose a miss input which was masked in the original trace.
    const auto onRead = [&](size_t t, const Read &read, const BitVector &address,
                            const BitVector &exact) -> BitVector {
        const BitVector *value = &exact;
        if (m_replay.Miss(model.ArrayGroup(read.array), address)) {
            auto &raw = m_choices.steps[t].inputValues.at(ports.reads.at(read).miss);
            if (trial.active && !trial.active->count({t, read})) {
                value = &raw;
            } else if (raw != exact) {
                trial.patches.emplace_back(&raw, exact);
                if (!trial.active) m_candidates.emplace(t, read);
            }
        }
#ifndef NDEBUG
        trial.readValues[t].emplace(read, *value);
#endif
        return *value;
    };

    WLSimulator::SimulationOptions source;
    source.onArrayOp = [&](size_t t, const Btor2IRNode &node, const BitVector &exact,
                           const WLSimulator::Frame &frame) -> BitVector {
        if (node.tag == BTOR2_TAG_read) {
            const auto &read = model.OriginalReads().at(node.id);
            return onRead(t, read, frame.Scalar(node.args[1]), exact);
        }
        const auto &q = model.Comparisons().at(node.id);
        const auto pair = ports.pairs.find(q);
        // Trivial comparisons and directly defined initials already agree
        // with the exact result on the newly computed operands.
        if (pair == ports.pairs.end() || (!t && pair->second.initial.kind != Initial::Kind::Free))
            return exact;
        const auto &e = m_pi.observations[t].at(pair->second.equal);
        return node.tag == BTOR2_TAG_neq ? e.Apply(btorsim_bv_not) : e;
    };
    source.onFrame = [&](size_t t, const WLSimulator::Frame &frame) {
        // Also force reads hidden by unselected branches. Auxiliary reads
        // have no source node but own an independent miss input just like
        // original reads. Neither witness endpoint participates in Repair.
        for (const auto &[read, binding] : ports.reads) {
            if (read.original) {
                frame.Scalar(read.original);
            } else {
                const auto &a = read.address;
                const auto address =
                    a.kind == Address::Kind::Native ? frame.Scalar(a.id) : OriginalValue(a, t);
                onRead(t, read, address, frame.ReadArray(read.array, address));
            }
        }
        if (!trial.history) return;
        auto &record = trial.history->at(t);
        for (const auto &[id, expression] : ports.scalar) record.scalar.emplace(id, frame.Scalar(id));
        for (const auto &[group, roots] : model.Groups())
            for (Id root : roots) record.roots.emplace(root, frame.Array(root));
    };
    ++m_replay.simulations;
    m_shadow.Simulate(m_replay.concrete, {}, WLSimulator::MissingChoices::Reject, source);
}

bool ReadReplay::ReplayPatchedAbstraction(Corrections &trial, const Observer &observe) {
    const auto &ports = m_replay.build.Ports();
    WLSimulator::SimulationOptions circuit;
    if (trial.history || observe) {
        circuit.onFrame = [&](size_t t, const WLSimulator::Frame &frame) {
            if (trial.history) {
                auto &record = trial.history->at(t);
                for (const auto &[q, binding] : ports.pairs) {
                    record.equal.emplace(q, frame.Scalar(binding.equal).IsOne());
                    if (binding.omega) record.omega.emplace(q, frame.Scalar(binding.omega));
                }
#ifndef NDEBUG
                CheckShadow(m_replay, m_choices, record, trial.readValues[t], frame);
                if (trial.history == &m_replay.v) CheckMonitors(m_replay, t, frame);
                if (trial.active && trial.active->empty())
                    for (const auto &[id, expected] : m_pi.observations[t])
                        if (frame.Scalar(id) != expected)
                            throw std::runtime_error("empty repair changed abstract observations");
#endif
            }
            if (observe) observe(t, frame);
        };
    }
    bool endpoint;
    trial.SwapInputs();
    try {
        ++m_replay.simulations;
        endpoint = Endpoint(m_abstract.Simulate(m_choices, {}, WLSimulator::MissingChoices::Reject, circuit));
    } catch (...) {
        trial.SwapInputs();
        throw;
    }
    trial.SwapInputs();
    return endpoint;
}

void ReadReplay::RefineReads(AnalysisResult &result) {
    auto retained = std::move(m_candidates); // ordered by time, then stable port identity
    const auto restoresEndpoint = [&] {
        ++result.trials;
        return Repair(&retained);
    };

    // Try both halves before moving to finer blocks, so the budget also
    // reaches late events. Each level scans the surviving events in order.
    if (retained.size() >= 64) {
        size_t budget = std::min<size_t>(96, retained.size() / 4);
        std::vector<decltype(retained)::node_type> block;
        block.reserve(retained.size() / 2);
        for (size_t width = retained.size() / 2; width >= 2 && budget; width /= 2) {
            auto next = retained.begin();
            size_t remaining = retained.size();
            while (remaining >= 2 && budget) {
                const size_t count = std::min(width, remaining);
                if (count == retained.size()) break; // empty repair preserves the endpoint
                for (size_t i = 0; i < count; ++i) block.push_back(retained.extract(next++));
                remaining -= count;
                --budget;
                if (restoresEndpoint()) {
                    for (auto &event : block) retained.insert(next, std::move(event));
                }
                block.clear();
            }
        }
    }

    // Repair is not monotone. Recheck individual survivors to a fixed point.
    bool changed;
    do {
        changed = false;
        for (auto it = retained.begin(); it != retained.end();) {
            auto event = retained.extract(it++);
            if (restoresEndpoint())
                retained.insert(std::move(event));
            else
                changed = true;
        }
    } while (changed);
    result.retained = retained.size();

    // Frozen selectors cover the same value across the whole group and trace.
    // Group only on the original endpoint, before any read corrections.
    struct Candidate {
        const Read *read{nullptr};
        size_t time{0};
        BitVector value;
    };
    std::map<std::pair<Id, std::string>, Candidate> candidates;
    for (const auto &[t, read] : retained) {
        const Id group = m_replay.abstraction.ArrayGroup(read.array);
        auto value = OriginalValue(read.address, t);
        auto &best = candidates[{group, value.ToBinary()}];
        // In time/port order the last event minimizes delay, unless a
        // constant has already fixed it at zero.
        if (!best.read || best.read->address.kind != Address::Kind::Constant)
            best = {&read, t, std::move(value)};
    }
    for (const auto &[key, candidate] : candidates) {
        const Id group = key.first;
        const auto &[read, t, value] = candidate;
        const bool missed = m_replay.RequestSlotOnMiss(result.batch, group, read->address, t, value);
        if (missed && result.verbose) {
            result.details.push_back("read at frame " + std::to_string(t) + " array=" +
                                     std::to_string(read->array) + " group=" + std::to_string(group));
        }
    }
    if (result.batch.targets.empty())
        throw std::runtime_error("read refinement has no missed target on the abstract endpoint");
}

} // namespace car::arrays

namespace car {

ArrayAbstraction::AnalysisResult ArrayAbstraction::AnalyzeCounterexample(const BuildResult &build,
                                                                         WLTrace choices, bool verbose) {
    using Clock = std::chrono::steady_clock;
    using Milliseconds = std::chrono::duration<double, std::milli>;
    const auto replayStart = Clock::now();
    try {
        arrays::Replay replay{*this, build, {}, {}, {}};
        arrays::ReadReplay reads(replay, std::move(choices));
        AnalysisResult result;
        result.verbose = verbose;
        if (reads.ReplayConcrete()) {
            result.kind = AnalysisResult::Kind::ConcreteCandidate;
            result.simulations = replay.simulations;
            result.trace = std::move(replay.concrete);
            result.replayMs = Milliseconds(Clock::now() - replayStart).count();
            return result;
        }
        if (!reads.SimulateAbstract())
            throw std::runtime_error("decoded choices do not reproduce the abstract endpoint");
#ifndef NDEBUG
        const std::set<arrays::ReadEvent> empty;
        if (!reads.Repair(&empty))
            throw std::runtime_error("empty repair failed to reproduce the abstract endpoint");
#endif
        // Fully expanded comparisons are exact and have no witness port.
        const auto &pairs = build.Ports().pairs;
        const bool canRefineEquality = std::any_of(pairs.begin(), pairs.end(),
                                                  [](const auto &pair) { return pair.second.omega != 0; });
        const bool equalityConflict = reads.Repair(nullptr, {}, canRefineEquality);
        result.readCorrections = reads.CandidateCount();
        const auto refineStart = Clock::now();
        result.replayMs = Milliseconds(refineStart - replayStart).count();
        if (equalityConflict) {
            if (!canRefineEquality) throw std::logic_error("repaired endpoint has no abstract comparison");
            arrays::RefineEquality(replay, result);
        } else {
            replay.v.clear();
            reads.RefineReads(result);
        }
        result.refineMs = Milliseconds(Clock::now() - refineStart).count();
        result.simulations += replay.simulations;
        result.kind = AnalysisResult::Kind::Refined;
        return result;
    } catch (const std::exception &error) {
        AnalysisResult result;
        result.reason = std::string("array counterexample analysis: ") + error.what();
        return result;
    }
}

} // namespace car
