#include "WLSimulator.h"
#include "ArrayDomain.h"
#include "BitVector.h"

#include <btorsim/btorsimbv.h>

#include <cassert>
#include <exception>
#include <limits>
#include <memory>
#include <stdexcept>
#include <unordered_set>

namespace car {

class WLSimulator::Impl {
  public:
    struct ArrayStorage {
        unsigned indexWidth{0};
        unsigned elementWidth{0};
        BitVector defaultValue;
        std::unordered_map<std::string, BitVector> entries;
    };

    // Copies and ite branches share read-only sparse roots. Keep writes
    // as a frame-local chain so a deep store term needs one entry per write
    // instead of copying the complete accumulated array at each intermediate.
    struct Write {
        size_t previous;
        std::string address;
        BitVector data;
    };

    struct Value {
        BitVector bits;
        std::shared_ptr<ArrayStorage> array;
        size_t head{0}; // one-based index into m_writes, zero denotes the root

        static Value BV(BitVector bits) { return {std::move(bits), nullptr}; }
        static Value Boolean(bool value) {
            return BV(value ? BitVector::One(1) : BitVector::Zero(1));
        }
        static Value Array(ArrayStorage array) {
            return {{}, std::make_shared<ArrayStorage>(std::move(array))};
        }
        bool IsTrue() const { return bits.Width() == 1 && bits.IsOne(); }
    };

    explicit Impl(const Btor2IR &ir) : m_ir(ir) {
        try {
            m_ir.ValidateSupportedArrays();
            Index();
        } catch (const std::exception &) {
            // Verify classifies unsupported IR separately from broken IR.
            // Surface the original exception at the same API boundary as before.
            m_irError = std::current_exception();
        }
    }

    WLSimulator::VerificationResult Verify(const WLTrace &trace) {
        WLSimulator::VerificationResult result;
        try {
            Execute(trace, {}, WLSimulator::MissingChoices::Reject, true, nullptr);
            result.kind = VerificationKind::Confirmed;
            m_verificationNode = m_bad;
        } catch (const VerificationFailure &failure) {
            result.kind = failure.kind;
            result.reason = failure.what();
        } catch (const Btor2Unsupported &error) {
            result.kind = VerificationKind::Unsupported;
            result.reason = error.what();
        } catch (const std::exception &error) {
            result.kind = VerificationKind::InternalError;
            result.reason = error.what();
        }
        result.time = m_time;
        result.nodeId = m_verificationNode;
        return result;
    }

    WLSimulator::Execution Simulate(const WLTrace &trace, const std::vector<int64_t> &observe,
                                   WLSimulator::MissingChoices missing,
                                   const WLSimulator::SimulationOptions &options) {
        try {
            return Execute(trace, observe, missing, false, &options);
        } catch (const std::exception &error) {
            throw std::runtime_error("IR simulation at frame " + std::to_string(m_time) +
                " node " + std::to_string(m_verificationNode) + ": " + error.what());
        }
    }

  private:
    class CurrentFrame final : public WLSimulator::Frame {
      public:
        explicit CurrentFrame(Impl &execution) : m_execution(execution) {}

        BitVector Scalar(int64_t id) const override {
            const auto &value = m_execution.EvalConcrete(id);
            if (value.array)
                m_execution.Fail(VerificationKind::Invalid, id,
                                 "scalar query requires a BV expression");
            return value.bits;
        }

        ArrayValue Array(int64_t id) const override {
            const auto value = m_execution.Materialize(m_execution.EvalConcrete(id));
            if (!value.array)
                m_execution.Fail(VerificationKind::Invalid, id, "array query requires an array expression");
            ArrayValue result;
            result.defaultValue = value.array->defaultValue;
            result.entries.reserve(value.array->entries.size());
            for (const auto &[address, entry] : value.array->entries)
                result.entries.push_back({BitVector::FromBinary(value.array->indexWidth, address), entry});
            return result;
        }

        BitVector ReadArray(int64_t id, const BitVector &address) const override {
            const auto &value = m_execution.EvalConcrete(id);
            if (!value.array || address == BitVector{} || address.Width() != value.array->indexWidth)
                m_execution.Fail(VerificationKind::Invalid, id,
                                 "array query sort/width mismatch");
            return m_execution.ReadPoint(value, address.ToBinary());
        }

        std::optional<BitVector> FindArrayDifference(
            int64_t lhs, int64_t rhs) const override {
            auto left = m_execution.Materialize(m_execution.EvalConcrete(lhs));
            auto right = m_execution.Materialize(m_execution.EvalConcrete(rhs));
            if (!left.array || !right.array)
                m_execution.Fail(VerificationKind::Invalid, lhs,
                                 "array difference requires two arrays");
            return ArrayDifference(*left.array, *right.array);
        }

      private:
        Impl &m_execution;
    };

    struct VerificationFailure : std::runtime_error {
        VerificationKind kind;
        VerificationFailure(VerificationKind kind, const std::string &reason)
            : std::runtime_error(reason), kind(kind) {}
    };

    [[noreturn]] void Fail(VerificationKind kind, int64_t id,
                           const std::string &reason) {
        m_verificationNode = id;
        throw VerificationFailure(kind, reason);
    }

    static const BitVector &ArrayAt(const ArrayStorage &array,
                                     const std::string &address) {
        auto it = array.entries.find(address);
        return it == array.entries.end() ? array.defaultValue : it->second;
    }

    const BitVector &ReadPoint(const Value &value, const std::string &address) const {
        for (size_t i = value.head; i; i = m_writes[i - 1].previous) {
            const auto &write = m_writes[i - 1];
            if (write.address == address) return write.data;
        }
        return ArrayAt(*value.array, address);
    }

    // A query copies the cached Value, keeping the original root shared.
    // At the frame boundary a moved successor can own its root exclusively.
    Value Materialize(Value value) const {
        if (!value.head) return value;
        if (value.array.use_count() != 1)
            value.array = std::make_shared<ArrayStorage>(*value.array);
        std::vector<size_t> chain;
        for (size_t i = value.head; i; i = m_writes[i - 1].previous)
            chain.push_back(i - 1);
        for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
            const auto &write = m_writes[*it];
            value.array->entries[write.address] = write.data;
        }
        value.head = 0;
        return value;
    }

    static void CheckArraySorts(const ArrayStorage &lhs, const ArrayStorage &rhs) {
        if (lhs.indexWidth != rhs.indexWidth || lhs.elementWidth != rhs.elementWidth)
            throw std::runtime_error("array comparison sort mismatch");
    }

    static bool ArraysEqual(const ArrayStorage &lhs, const ArrayStorage &rhs) {
        if (&lhs == &rhs) return true;
        CheckArraySorts(lhs, rhs);
        size_t covered = lhs.entries.size();
        for (const auto &[address, value] : lhs.entries)
            if (value != ArrayAt(rhs, address)) return false;
        for (const auto &[address, value] : rhs.entries) {
            if (lhs.entries.count(address)) continue;
            if (value != lhs.defaultValue) return false;
            ++covered;
        }
        return lhs.defaultValue == rhs.defaultValue || arrays::AtCapacity(covered, lhs.indexWidth);
    }

    static std::optional<BitVector> ArrayDifference(const ArrayStorage &lhs,
                                                    const ArrayStorage &rhs) {
        if (&lhs == &rhs) return std::nullopt;
        CheckArraySorts(lhs, rhs);
        if (lhs.defaultValue != rhs.defaultValue) {
            // The first gap is a difference, so this visits at most the
            // explicit union plus one address, even for wide indices.
            std::string address(lhs.indexWidth, '0');
            do {
                if (ArrayAt(lhs, address) != ArrayAt(rhs, address))
                    return BitVector::FromBinary(lhs.indexWidth, address);
            } while (arrays::NextAddress(address));
            return std::nullopt;
        }

        // With equal defaults, find the least explicit difference without sorting.
        const std::string *first = nullptr;
        auto scan = [&](const ArrayStorage &a, const ArrayStorage &b) {
            for (const auto &[address, value] : a.entries)
                if ((!first || address < *first) && value != ArrayAt(b, address))
                    first = &address;
        };
        scan(lhs, rhs);
        scan(rhs, lhs);
        if (!first) return std::nullopt;
        return BitVector::FromBinary(lhs.indexWidth, *first);
    }

    static bool ValuesEqual(const Value &lhs, const Value &rhs) {
        return bool(lhs.array) == bool(rhs.array) &&
               (lhs.array ? ArraysEqual(*lhs.array, *rhs.array) : lhs.bits == rhs.bits);
    }

    const Btor2IRSort &PortSort(int64_t id, Btor2Tag tag, Btor2SortTag kind) {
        if (id <= 0)
            Fail(VerificationKind::Invalid, id, "invalid concrete trace interface");
        const Btor2IRNode *node;
        try {
            node = &m_ir.Node(id);
        } catch (const std::runtime_error &) {
            Fail(VerificationKind::Invalid, id, "unknown concrete trace interface ID");
        }
        if (node->tag != tag || !node->sortId)
            Fail(VerificationKind::Invalid, id, "invalid concrete trace interface");
        const auto &sort = m_ir.Sort(node->sortId);
        if (sort.tag != kind) Fail(VerificationKind::Invalid, id, "invalid concrete trace interface sort");
        return sort;
    }

    Value TraceArray(int64_t id, const Btor2IRSort &sort, const ArrayValue &value) {
        ArrayStorage array;
        array.indexWidth = m_ir.Sort(sort.indexSort).width;
        array.elementWidth = m_ir.Sort(sort.elementSort).width;
        array.entries.reserve(value.entries.size());
        for (const auto &entry : value.entries) {
            if (entry.index == BitVector{} || entry.index.Width() != array.indexWidth ||
                entry.value == BitVector{} || entry.value.Width() != array.elementWidth)
                Fail(VerificationKind::Invalid, id, "array entry width mismatch");
            auto [it, inserted] = array.entries.try_emplace(entry.index.ToBinary(), entry.value);
            if (!inserted && it->second != entry.value)
                Fail(VerificationKind::Invalid, id, "conflicting duplicate array entries");
        }
        if (value.defaultValue) {
            if (*value.defaultValue == BitVector{} || value.defaultValue->Width() != array.elementWidth)
                Fail(VerificationKind::Invalid, id, "array default width mismatch");
            array.defaultValue = *value.defaultValue;
        } else {
            if (m_missing == MissingChoices::Reject &&
                !arrays::AtCapacity(array.entries.size(), array.indexWidth))
                Fail(VerificationKind::Incomplete, id, "array assignment is not total");
            array.defaultValue = BitVector::Zero(array.elementWidth);
        }
        return Value::Array(std::move(array));
    }

    Value MissingChoice(int64_t id) {
        const auto &sort = m_ir.Sort(m_ir.Node(id).sortId);
        const bool array = sort.tag == BTOR2_TAG_SORT_array;
        if (m_missing == MissingChoices::Reject)
            Fail(VerificationKind::Incomplete, id, array ? "missing concrete array choice"
                                                         : "missing concrete bit-vector choice");
        if (!array) return Value::BV(BitVector::Zero(sort.width));
        const auto width = m_ir.Sort(sort.elementSort).width;
        return Value::Array({m_ir.Sort(sort.indexSort).width, width, BitVector::Zero(width), {}});
    }

    // The four maps have disjoint legal ID sets. Once validated, each
    // supplied value directly seeds this frame's evaluation cache.
    void LoadTracePorts(const WLTraceStep &step) {
        const auto loadScalars = [&](const auto &values, Btor2Tag tag) {
            for (const auto &[id, value] : values) {
                const auto &sort = PortSort(id, tag, BTOR2_TAG_SORT_bitvec);
                if (value == BitVector{} || value.Width() != sort.width)
                    Fail(VerificationKind::Invalid, id, "bit-vector width mismatch");
                m_cache.emplace(id, Value::BV(value));
            }
        };
        const auto loadArrays = [&](const auto &values, Btor2Tag tag) {
            for (const auto &[id, value] : values) {
                const auto &sort = PortSort(id, tag, BTOR2_TAG_SORT_array);
                m_cache.emplace(id, TraceArray(id, sort, value));
            }
        };
        loadScalars(step.inputValues, BTOR2_TAG_input);
        loadArrays(step.arrayInputValues, BTOR2_TAG_input);
        loadScalars(step.stateValues, BTOR2_TAG_state);
        loadArrays(step.arrayStateValues, BTOR2_TAG_state);
        if (step.inputValues.size() + step.arrayInputValues.size() != m_allInputs.size()) {
            for (int64_t id : m_allInputs)
                if (!m_cache.count(id)) m_cache.emplace(id, MissingChoice(id));
        }

        // Fixed scalar overrides may replace inputs, but never excuse missing
        // or malformed original choices.
        if (m_options && m_time < m_options->overrides.size())
            for (const auto &[id, value] : m_options->overrides[m_time])
                m_cache.insert_or_assign(id, Value::BV(value));
    }

    Value InitialValue(int64_t id, const Value &rhs) const {
        if (!rhs.array && IsArraySort(m_ir.Node(id).sortId))
            return Value::Array(NewUniformArray(id, rhs.bits));
        return Materialize(rhs);
    }

    void Initialize(const WLTraceStep &step) {
        LoadTracePorts(step);
        // Supplied states seed simultaneous init equations. Only those
        // candidates need checking; omitted states are computed by construction.
        for (int64_t id : m_states) EvalConcrete(id);
        if (step.stateValues.empty() && step.arrayStateValues.empty()) return;
        for (const auto &[id, expression] : m_init) {
            if (!step.stateValues.count(id) && !step.arrayStateValues.count(id)) continue;
            if (!ValuesEqual(m_cache.at(id), InitialValue(id, EvalConcrete(expression))))
                Fail(VerificationKind::Invalid, id, "initial state violates init");
        }
    }

    void Advance(const WLTraceStep &step, std::vector<Value> &successors) {
        // Evaluate every successor before applying writes. Later transitions
        // may read the original array or retain it for another write chain.
        successors.clear();
        for (const auto &transition : m_next)
            successors.push_back(EvalConcrete(transition.second));
        ClearEvaluationCache();
        if (!m_writes.empty()) {
            for (auto &value : successors)
                if (value.head) value = Materialize(std::move(value));
            m_writes.clear();
        }
        ++m_time;
        LoadTracePorts(step);
        for (int64_t id : m_freeNext)
            if (!m_cache.count(id)) m_cache.emplace(id, MissingChoice(id));
        for (size_t i = 0; i < m_next.size(); ++i) {
            const auto id = m_next[i].first;
            auto [it, inserted] = m_cache.try_emplace(id, std::move(successors[i]));
            if (!inserted) {
                if (!ValuesEqual(it->second, successors[i]))
                    Fail(VerificationKind::Invalid, id, "reported state disagrees with computed transition");
                it->second = std::move(successors[i]);
            }
        }
    }

    void CheckOptions(size_t frames) {
        if (!m_options) return;
        if (m_options->onArrayOp && !m_options->overrides.empty())
            Fail(VerificationKind::Invalid, 0, "dynamic array operations cannot use fixed overrides");
        if (m_options->overrides.size() > frames)
            Fail(VerificationKind::Invalid, 0, "override frame exceeds trace length");
        for (size_t time = 0; time < m_options->overrides.size(); ++time) {
            m_time = static_cast<unsigned>(time);
            for (const auto &[id, value] : m_options->overrides[time]) {
                m_verificationNode = id;
                if (id <= 0)
                    Fail(VerificationKind::Invalid, id, "override requires a positive expression ID");
                const auto &node = m_ir.Node(id);
                if (!node.sortId || IsArraySort(node.sortId) ||
                    node.tag == BTOR2_TAG_state || node.tag == BTOR2_TAG_init ||
                    node.tag == BTOR2_TAG_next)
                    Fail(VerificationKind::Invalid, id, "override requires a non-state BV expression");
                if (value == BitVector{} || value.Width() != NodeWidth(id))
                    Fail(VerificationKind::Invalid, id, "override width mismatch");
            }
        }
        m_time = 0;
        m_verificationNode = 0;
    }

    WLSimulator::Execution Execute(const WLTrace &trace, const std::vector<int64_t> &observe,
                                  WLSimulator::MissingChoices missing, bool verify,
                                  const WLSimulator::SimulationOptions *options) {
        m_options = options;
        m_missing = missing;
        m_time = 0;
        m_verificationNode = 0;
        struct Cleanup {
            Impl &self;
            ~Cleanup() {
                self.m_options = nullptr;
                self.ClearEvaluationCache();
                self.m_writes.clear();
            }
        } cleanup{*this};
        if (m_irError) std::rethrow_exception(m_irError);
        const auto frames = trace.steps.size();
        if (!frames)
            Fail(VerificationKind::Incomplete, 0, "concrete trace is empty");
        if (m_badCount != 1)
            Fail(VerificationKind::Unsupported, 0, "concrete verification requires exactly one bad");
        if (frames - 1 > std::numeric_limits<unsigned>::max())
            Fail(VerificationKind::Incomplete, 0, "trace length exceeds the frame number range");
        CheckOptions(frames);
        WLSimulator::Execution execution;
        if (!verify) {
            execution.constraintsHold.reserve(frames);
            execution.bad.reserve(frames);
            execution.observations.reserve(frames);
        }
        Initialize(trace.steps.front());
        std::vector<Value> successors;
        if (frames > 1) successors.reserve(m_next.size());
        for (;;) {
            bool constraintsHold = true;
            for (int64_t id : m_constraints) {
                const bool holds = EvalConcrete(id).IsTrue();
                if (verify && !holds) Fail(VerificationKind::Invalid, id, "constraint is false");
                constraintsHold &= holds;
            }
            const bool bad = EvalConcrete(m_bad).IsTrue();
            if (!verify) {
                execution.constraintsHold.push_back(constraintsHold);
                execution.bad.push_back(bad);
                auto &step = execution.observations.emplace_back();
                if (!observe.empty()) step.reserve(observe.size());
                for (int64_t id : observe) {
                    const auto &value = EvalConcrete(id);
                    if (value.array) Fail(VerificationKind::Invalid, id, "observation requires a BV expression");
                    step.emplace(id, value.bits);
                }
                if (m_options && m_options->onFrame) {
                    CurrentFrame frame(*this);
                    m_options->onFrame(m_time, frame);
                }
            }
            if (m_time == frames - 1) {
                if (verify && !bad)
                    Fail(VerificationKind::Invalid, m_bad, "bad is false in the final frame");
                break;
            }
            Advance(trace.steps[m_time + 1], successors);
        }
        return execution;
    }

    void Index() {
        std::unordered_map<int64_t, int64_t> next;
        for (const Btor2IRNode &node : m_ir.Nodes()) {
            switch (node.tag) {
            case BTOR2_TAG_input:
                m_allInputs.push_back(node.id);
                break;
            case BTOR2_TAG_state: m_states.push_back(node.id); break;
            case BTOR2_TAG_init:
            case BTOR2_TAG_next:
                if (node.args[0] <= 0 || m_ir.Node(node.args[0]).tag != BTOR2_TAG_state)
                    throw EvaluationError(node, "init/next requires a state");
                (node.tag == BTOR2_TAG_init ? m_init : next)[node.args[0]] = node.args[1];
                break;
            case BTOR2_TAG_bad: m_bad = node.args[0]; ++m_badCount; break;
            case BTOR2_TAG_constraint:
                m_constraints.push_back(node.args[0]);
                break;
            default: break;
            }
        }
        for (auto id : m_states) {
            const auto it = next.find(id);
            if (it == next.end()) m_freeNext.push_back(id);
            else m_next.emplace_back(id, it->second);
        }
    }

    bool IsArraySort(int64_t sortId) const {
        return sortId && m_ir.Sort(sortId).tag == BTOR2_TAG_SORT_array;
    }

    unsigned NodeWidth(int64_t id) const {
        return m_ir.Sort(m_ir.Node(id).sortId).width;
    }

    ArrayStorage NewUniformArray(int64_t id, BitVector initial) const {
        const auto &sort = m_ir.Sort(m_ir.Node(id).sortId);
        const auto width = m_ir.Sort(sort.elementSort).width;
        if (initial.Width() != width)
            throw std::runtime_error("uniform array element width mismatch");
        return {m_ir.Sort(sort.indexSort).width, width, std::move(initial), {}};
    }

    // Advance still needs the write log after releasing the cached roots.
    void ClearEvaluationCache() {
        m_cache.clear();
        m_active.clear();
    }

    // Resolve only selected ite branches. A state has a same-frame dependency
    // only while evaluating its missing initializer, never on its next RHS.
    int64_t MissingDependency(int64_t id) const {
        if (id < 0) return m_cache.count(-id) ? 0 : -id;
        const auto &node = m_ir.Node(id);
        if (node.tag == BTOR2_TAG_state) {
            auto init = m_init.find(id);
            if (init != m_init.end() && !m_cache.count(init->second)) return init->second;
            return 0;
        }
        if (node.tag == BTOR2_TAG_ite) {
            auto condition = m_cache.find(node.args[0]);
            if (condition == m_cache.end()) return node.args[0];
            if (condition->second.array)
                throw EvaluationError(node, "array-valued ite condition");
            const auto branch = node.args[condition->second.IsTrue() ? 1 : 2];
            return m_cache.count(branch) ? 0 : branch;
        }
        for (uint32_t i = 0; i < node.OperandCount(); ++i)
            if (!m_cache.count(node.args.at(i))) return node.args[i];
        return 0;
    }

    // Use an explicit stack for deep mixed write / read / scalar DAGs.
    // m_active spans nested Frame queries from onArrayOp as well.
    const Value &EvalConcrete(int64_t id) {
        auto known = m_cache.find(id);
        if (known != m_cache.end()) return known->second;
        std::vector<int64_t> pending;
        const auto push = [&](int64_t ref) {
            if (!ref || ref == std::numeric_limits<int64_t>::min())
                throw std::runtime_error("invalid IR reference");
            if (!m_active.insert(ref).second)
                Fail(VerificationKind::Incomplete, ref,
                     "cyclic value, initialization or array callback dependency");
            pending.push_back(ref);
        };
        push(id);
        while (!pending.empty()) {
            const auto ref = pending.back();
            m_verificationNode = ref < 0 ? -ref : ref;
            if (auto child = MissingDependency(ref)) {
                push(child);
                continue;
            }
            m_cache.emplace(ref, EvalUncached(ref));
            m_active.erase(ref);
            pending.pop_back();
        }
        return m_cache.at(id);
    }

    Value EvalUncached(int64_t signedId) {
        if (signedId < 0) {
            const Value &value = m_cache.at(-signedId);
            if (value.array)
                throw std::runtime_error("array value cannot be inverted");
            return Value::BV(value.bits.Apply(btorsim_bv_not));
        }
        const auto &node = m_ir.Node(signedId);
        if (node.tag == BTOR2_TAG_state) {
            assert(!m_time); // All successors are already present after Advance.
            const auto init = m_init.find(node.id);
            return init == m_init.end() ? MissingChoice(node.id)
                                        : InitialValue(node.id, m_cache.at(init->second));
        }
        auto result = EvalOperation(node);
        if (m_options && m_options->onArrayOp &&
            (node.tag == BTOR2_TAG_read ||
             ((node.tag == BTOR2_TAG_eq || node.tag == BTOR2_TAG_neq) &&
              m_cache.at(node.args[0]).array))) {
            CurrentFrame frame(*this);
            auto bits = m_options->onArrayOp(m_time, node, result.bits, frame);
            m_verificationNode = node.id;
            if (bits == BitVector{} || bits.Width() != NodeWidth(node.id))
                Fail(VerificationKind::Invalid, node.id, "array callback result width mismatch");
            result.bits = std::move(bits);
        }
        return result;
    }

    Value EvalOperation(const Btor2IRNode &node) {
        const auto arg = [&](size_t index) -> const Value & { return m_cache.at(node.args[index]); };
        switch (node.tag) {
        case BTOR2_TAG_const:
            if (IsArraySort(node.sortId)) {
                if (node.nargs != 1 || arg(0).array)
                    throw EvaluationError(node, "malformed uniform array");
                return Value::Array(NewUniformArray(node.id, arg(0).bits));
            }
            return Value::BV(BitVector::FromBinary(
                NodeWidth(node.id), node.constant));
        case BTOR2_TAG_constd:
            return Value::BV(BitVector::FromDecimal(
                NodeWidth(node.id), node.constant));
        case BTOR2_TAG_consth:
            return Value::BV(BitVector::FromHex(
                NodeWidth(node.id), node.constant));
        case BTOR2_TAG_zero:
            return Value::BV(BitVector::Zero(NodeWidth(node.id)));
        case BTOR2_TAG_one:
            return Value::BV(BitVector::One(NodeWidth(node.id)));
        case BTOR2_TAG_ones:
            return Value::BV(BitVector::Ones(NodeWidth(node.id)));
        case BTOR2_TAG_read: {
            const auto &array = arg(0);
            const auto &index = arg(1);
            if (!array.array || index.array || index.bits.Width() != array.array->indexWidth)
                throw EvaluationError(node, "malformed array read");
            return Value::BV(ReadPoint(array, index.bits.ToBinary()));
        }
        case BTOR2_TAG_write: {
            Value array = arg(0);
            const auto &index = arg(1);
            const auto &data = arg(2);
            if (!array.array || index.array || data.array ||
                index.bits.Width() != array.array->indexWidth ||
                data.bits.Width() != array.array->elementWidth)
                throw EvaluationError(node, "malformed array write");
            m_writes.push_back({array.head, index.bits.ToBinary(), data.bits});
            array.head = m_writes.size();
            return array;
        }
        case BTOR2_TAG_ite: {
            const Value &condition = arg(0);
            if (condition.array)
                throw EvaluationError(node, "array-valued ite condition");
            return condition.IsTrue() ? arg(1) : arg(2);
        }
        case BTOR2_TAG_slice: {
            const Value &value = arg(0);
            if (value.array)
                throw EvaluationError(node, "slice of array value");
            return Value::BV(value.bits.Slice(
                static_cast<unsigned>(node.args[1]),
                static_cast<unsigned>(node.args[2])));
        }
        case BTOR2_TAG_uext: {
            const Value &value = arg(0);
            return Value::BV(value.bits.ZeroExtend(
                NodeWidth(node.id) - value.bits.Width()));
        }
        case BTOR2_TAG_sext: {
            const Value &value = arg(0);
            return Value::BV(value.bits.SignExtend(
                NodeWidth(node.id) - value.bits.Width()));
        }
        default: break;
        }

        if (node.nargs == 1)
            return EvalUnary(node, arg(0));
        if (node.nargs == 2)
            return EvalBinary(node, arg(0), arg(1));
        throw EvaluationError(node, "unsupported simulator operation");
    }

    Value EvalUnary(const Btor2IRNode &node, const Value &operand) const {
        if (operand.array)
            throw EvaluationError(node, "scalar operation consumes array");
        auto apply = [&](BitVector::UnaryOperation operation) {
            return Value::BV(operand.bits.Apply(operation));
        };
        switch (node.tag) {
        case BTOR2_TAG_not: return apply(btorsim_bv_not);
        case BTOR2_TAG_inc: return apply(btorsim_bv_inc);
        case BTOR2_TAG_dec: return apply(btorsim_bv_dec);
        case BTOR2_TAG_neg: return apply(btorsim_bv_neg);
        case BTOR2_TAG_redand: return apply(btorsim_bv_redand);
        case BTOR2_TAG_redor: return apply(btorsim_bv_redor);
        case BTOR2_TAG_redxor: return apply(btorsim_bv_redxor);
        default: throw EvaluationError(node, "unsupported unary operation");
        }
    }

    Value EvalBinary(const Btor2IRNode &node,
                     const Value &lhs,
                     const Value &rhs) const {
        if (lhs.array && rhs.array &&
            (node.tag == BTOR2_TAG_eq || node.tag == BTOR2_TAG_neq)) {
            bool equal = ArraysEqual(*Materialize(lhs).array, *Materialize(rhs).array);
            return Value::Boolean(node.tag == BTOR2_TAG_eq ? equal : !equal);
        }
        if (lhs.array || rhs.array)
            throw EvaluationError(node, "scalar operation consumes array");
        const BitVector &x = lhs.bits;
        const BitVector &y = rhs.bits;
        auto apply = [&](BitVector::BinaryOperation operation) {
            return Value::BV(x.Apply(operation, y));
        };
        auto reverse = [&](BitVector::BinaryOperation operation) {
            return Value::BV(y.Apply(operation, x));
        };
        switch (node.tag) {
        case BTOR2_TAG_add: return apply(btorsim_bv_add);
        case BTOR2_TAG_sub: return apply(btorsim_bv_sub);
        case BTOR2_TAG_mul: return apply(btorsim_bv_mul);
        case BTOR2_TAG_and: return apply(btorsim_bv_and);
        case BTOR2_TAG_or: return apply(btorsim_bv_or);
        case BTOR2_TAG_xor: return apply(btorsim_bv_xor);
        case BTOR2_TAG_nand: return apply(btorsim_bv_nand);
        case BTOR2_TAG_nor: return apply(btorsim_bv_nor);
        case BTOR2_TAG_xnor: return apply(btorsim_bv_xnor);
        case BTOR2_TAG_eq:
        case BTOR2_TAG_iff: return apply(btorsim_bv_eq);
        case BTOR2_TAG_neq: return apply(btorsim_bv_neq);
        case BTOR2_TAG_implies: return apply(btorsim_bv_implies);
        case BTOR2_TAG_ult: return apply(btorsim_bv_ult);
        case BTOR2_TAG_ulte: return apply(btorsim_bv_ulte);
        case BTOR2_TAG_ugt: return reverse(btorsim_bv_ult);
        case BTOR2_TAG_ugte: return reverse(btorsim_bv_ulte);
        case BTOR2_TAG_slt: return apply(btorsim_bv_slt);
        case BTOR2_TAG_slte: return apply(btorsim_bv_slte);
        case BTOR2_TAG_sgt: return reverse(btorsim_bv_slt);
        case BTOR2_TAG_sgte: return reverse(btorsim_bv_slte);
        case BTOR2_TAG_udiv: return apply(btorsim_bv_udiv);
        case BTOR2_TAG_urem: return apply(btorsim_bv_urem);
        case BTOR2_TAG_sdiv: return apply(btorsim_bv_sdiv);
        case BTOR2_TAG_srem: return apply(btorsim_bv_srem);
        case BTOR2_TAG_smod: return apply(btorsim_bv_smod);
        case BTOR2_TAG_sll:
            // btorsim narrows the shift to uint32_t. Any larger amount
            // already exceeds every representable bit-vector width.
            if (y.Width() > 32 && !y.Slice(y.Width() - 1, 32).IsZero())
                return Value::BV(BitVector::Zero(x.Width()));
            return apply(btorsim_bv_sll);
        case BTOR2_TAG_srl: return apply(btorsim_bv_srl);
        case BTOR2_TAG_sra: return apply(btorsim_bv_sra);
        case BTOR2_TAG_concat: return apply(btorsim_bv_concat);
        case BTOR2_TAG_rol:
        case BTOR2_TAG_ror: {
            // The bundled rotation helpers leak their temporary remainder.
            const auto width = BitVector::FromUInt64(x.Width(), x.Width());
            const auto amount = y.Apply(btorsim_bv_urem, width);
            const auto inverse = width.Apply(btorsim_bv_sub, amount);
            const bool left = node.tag == BTOR2_TAG_rol;
            auto lo = x.Apply(btorsim_bv_sll, left ? amount : inverse);
            auto hi = x.Apply(btorsim_bv_srl, left ? inverse : amount);
            return Value::BV(lo.Apply(btorsim_bv_or, hi));
        }
        case BTOR2_TAG_uaddo: {
            BitVector sum = x.Apply(btorsim_bv_add, y);
            return Value::Boolean(sum.Apply(btorsim_bv_ult, x).IsOne());
        }
        case BTOR2_TAG_usubo:
            return Value::Boolean(x.Apply(btorsim_bv_ult, y).IsOne());
        case BTOR2_TAG_umulo:
            return UnsignedMulOverflow(x, y);
        case BTOR2_TAG_saddo: return SignedAddOverflow(x, y);
        case BTOR2_TAG_ssubo: return SignedSubOverflow(x, y);
        case BTOR2_TAG_smulo: return SignedMulOverflow(x, y);
        case BTOR2_TAG_sdivo: return SignedDivOverflow(x, y);
        default: throw EvaluationError(node, "unsupported binary operation");
        }
    }

    static Value SignedAddOverflow(const BitVector &x,
                                   const BitVector &y) {
        BitVector sum = x.Apply(btorsim_bv_add, y);
        const bool sx = x.GetBit(x.Width() - 1);
        const bool sy = y.GetBit(y.Width() - 1);
        const bool sr = sum.GetBit(sum.Width() - 1);
        return Value::Boolean(sx == sy && sr != sx);
    }

    static Value SignedSubOverflow(const BitVector &x,
                                   const BitVector &y) {
        BitVector difference = x.Apply(btorsim_bv_sub, y);
        const bool sx = x.GetBit(x.Width() - 1);
        const bool sy = y.GetBit(y.Width() - 1);
        const bool sr = difference.GetBit(difference.Width() - 1);
        return Value::Boolean(sx != sy && sr != sx);
    }

    static Value SignedMulOverflow(const BitVector &x,
                                   const BitVector &y) {
        const unsigned width = x.Width();
        BitVector product = x.SignExtend(width).Apply(
            btorsim_bv_mul, y.SignExtend(width));
        BitVector low = product.Slice(width - 1, 0);
        return Value::Boolean(product != low.SignExtend(width));
    }

    static Value UnsignedMulOverflow(const BitVector &x,
                                     const BitVector &y) {
        const unsigned width = x.Width();
        BitVector product = x.ZeroExtend(width).Apply(
            btorsim_bv_mul, y.ZeroExtend(width));
        return Value::Boolean(!product.Slice(2 * width - 1, width).IsZero());
    }

    static Value SignedDivOverflow(const BitVector &x,
                                   const BitVector &y) {
        BitVector minimum = BitVector::Zero(x.Width());
        minimum.SetBit(x.Width() - 1, true);
        return Value::Boolean(x == minimum && y.IsOnes());
    }

    static std::runtime_error EvaluationError(const Btor2IRNode &node,
                                              const std::string &message) {
        return std::runtime_error(
            "BTOR2 simulator error at line " + std::to_string(node.line) +
            " (id " + std::to_string(node.id) + "): " + message);
    }

    const Btor2IR &m_ir;
    std::exception_ptr m_irError;
    const WLSimulator::SimulationOptions *m_options{nullptr};
    WLSimulator::MissingChoices m_missing{WLSimulator::MissingChoices::Reject};
    int64_t m_verificationNode{0};
    std::unordered_set<int64_t> m_active;
    std::vector<Write> m_writes;
    std::vector<int64_t> m_allInputs;
    std::vector<int64_t> m_states;
    std::unordered_map<int64_t, int64_t> m_init;
    std::vector<std::pair<int64_t, int64_t>> m_next;
    std::vector<int64_t> m_freeNext;
    int64_t m_bad{0};
    unsigned m_badCount{0};
    std::vector<int64_t> m_constraints;
    unsigned m_time{0};
    std::unordered_map<int64_t, Value> m_cache;
};

WLSimulator::WLSimulator(const Btor2IR &ir)
    : m_impl(std::make_unique<Impl>(ir)) {}

WLSimulator::~WLSimulator() = default;

WLSimulator::VerificationResult
WLSimulator::Verify(const WLTrace &trace) {
    return m_impl->Verify(trace);
}

WLSimulator::Execution WLSimulator::Simulate(const WLTrace &choices,
    const std::vector<int64_t> &observe, MissingChoices missing,
    const SimulationOptions &options) {
    return m_impl->Simulate(choices, observe, missing, options);
}

// COI drops only irrelevant choices. Restore those explicitly before replaying
// the full source model; never silently complete a missing retained SAT port.
void WLSimulator::CompleteCoiChoices(const Btor2IR &source, const Btor2IR &property,
                                     WLTrace &trace) {
    if (trace.steps.empty()) return;
    std::unordered_set<int64_t> retained, initialized, updated;
    for (const auto &node : property.Nodes()) retained.insert(node.id);
    for (const auto &node : source.Nodes()) {
        if (node.tag == BTOR2_TAG_init) initialized.insert(node.args[0]);
        if (node.tag == BTOR2_TAG_next) updated.insert(node.args[0]);
    }
    for (const auto &node : source.Nodes()) {
        const bool state = node.tag == BTOR2_TAG_state;
        if ((!state && node.tag != BTOR2_TAG_input) || retained.count(node.id)) continue;
        const size_t begin = state && initialized.count(node.id) ? 1 : 0;
        const size_t end = state && updated.count(node.id) ? 1 : trace.steps.size();
        const auto &sort = source.Sort(node.sortId);
        const bool array = sort.tag == BTOR2_TAG_SORT_array;
        const auto width = array ? source.Sort(sort.elementSort).width : sort.width;
        for (size_t t = begin; t < end; ++t) {
            auto &step = trace.steps[t];
            if (array) {
                auto &values = state ? step.arrayStateValues : step.arrayInputValues;
                ArrayValue value;
                value.defaultValue = BitVector::Zero(width);
                values.emplace(node.id, std::move(value));
            } else {
                auto &values = state ? step.stateValues : step.inputValues;
                values.emplace(node.id, BitVector::Zero(width));
            }
        }
    }
}

} // namespace car
