#include "ArrayAbstraction.h"
#include "Formula.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace car {
using namespace arrays;

class ArrayAbstraction::Builder {
    using Sequence = std::vector<std::pair<Id, unsigned>>; // hit, delay

  public:
    Builder(const ArrayAbstraction &owner, Precision &&precision)
        : m_owner(owner), m_source(owner.IR()), m_result(owner, std::move(precision)),
          m_precision(m_result.precision), m_ir(m_result.ir), m_ports(m_result.bindings) {}

    BuildResult Run() {
        m_ir.ReserveFreshIdsAfter(m_source);
        for (const auto &[id, sort] : m_source.Sorts()) {
            if (sort.tag != BTOR2_TAG_SORT_bitvec) continue;
            m_ir.AddSort(sort);
            m_sorts.emplace(sort.width, id);
        }
        m_bool = Sort(1);
        m_true = Emit(BTOR2_TAG_one, m_bool);
        m_false = Emit(BTOR2_TAG_zero, m_bool);
        DeclarePorts();
        for (Id id : m_owner.m_valueOrder) Translate(m_source.Node(id));
        for (const Read &read : m_precision.reads) BindRead(read);
        BuildTransitions();
        for (const auto &node : m_source.Nodes())
            if (node.tag == BTOR2_TAG_constraint) Require(Scalar(node.args[0]));
        BuildComparisons();
        BuildLemmas();
        BuildBad();
        return std::move(m_result);
    }

  private:
    bool Full(Id group) const { return m_precision.full.count(group); }

    const Btor2IRSort &SourceSort(Id id) const { return m_source.Sort(m_source.Node(id).sortId); }

    Id Sort(uint32_t width) {
        auto &sort = m_sorts[width];
        if (!sort) sort = m_ir.AddSort({m_ir.FreshId(), BTOR2_TAG_SORT_bitvec, width});
        return sort;
    }

    Id Emit(Btor2Tag tag, Id sort, std::initializer_list<Id> args = {}, const std::string &bits = {}) {
        Btor2IRNode node;
        if (args.size() > node.args.size()) throw std::logic_error("invalid IR arity");
        node.id = m_ir.FreshId();
        node.tag = tag;
        node.sortId = sort;
        node.nargs = static_cast<uint32_t>(args.size());
        std::copy(args.begin(), args.end(), node.args.begin());
        node.constant = bits;
        m_ir.AddNode(node);
        return node.id;
    }

    Id Constant(const std::string &bits) {
        if (bits.empty() || bits.size() > std::numeric_limits<uint32_t>::max())
            throw std::length_error("invalid array constant width");
        auto &result = m_constants[bits];
        if (!result) result = Emit(BTOR2_TAG_const, Sort(static_cast<uint32_t>(bits.size())), {}, bits);
        return result;
    }

    Id Equal(Id a, Id b) {
        // Share hit comparators among writes, reads and the coverage guard.
        auto &value = m_equalities[std::minmax(a, b)];
        if (!value) value = Emit(BTOR2_TAG_eq, m_bool, {a, b});
        return value;
    }

    Id And(Id a, Id b) {
        if (a == m_true) return b;
        if (b == m_true) return a;
        return Emit(BTOR2_TAG_and, m_bool, {a, b});
    }

    Id Or(Id a, Id b) {
        if (a == m_false) return b;
        if (b == m_false) return a;
        return Emit(BTOR2_TAG_or, m_bool, {a, b});
    }

    Id Ite(Id condition, Id yes, Id no) {
        return Emit(BTOR2_TAG_ite, m_ir.Node(yes).sortId, {condition, yes, no});
    }

    Id Implies(Id condition, Id consequence) {
        return Emit(BTOR2_TAG_implies, m_bool, {condition, consequence});
    }

    void Require(Id condition) { Emit(BTOR2_TAG_constraint, 0, {condition}); }
    void Init(Id state, Id value) { Emit(BTOR2_TAG_init, m_ir.Node(state).sortId, {state, value}); }
    void Next(Id state, Id value) { Emit(BTOR2_TAG_next, m_ir.Node(state).sortId, {state, value}); }

    // AIGER needs one variable per input/latch bit and reserves the low
    // literal bit for negation. Check before expanding a domain or delay chain.
    void ReserveBits(size_t count, size_t width) {
        if (width && count > m_remainingBits / width)
            throw std::overflow_error("array model exceeds AIGER variable space");
        m_remainingBits -= count * width;
    }

    size_t DomainSize(Id group) {
        const uint32_t width = m_owner.IndexWidth(group);
        if (width >= std::numeric_limits<size_t>::digits)
            throw std::overflow_error("array domain exceeds host size_t");
        const size_t count = size_t{1} << width;
        const size_t roots = m_owner.ArrayRoots(group).size();
        const size_t elementWidth = m_source.Sort(SourceSort(group).elementSort).width;
        if (count > std::vector<Point>().max_size() ||
            count > std::vector<Btor2IRNode>().max_size() / std::max<size_t>(1, roots))
            throw std::length_error("array domain exceeds IR capacity");
        // Even a rootless group needs one concrete address per point.
        if (!roots && count > m_remainingBits)
            throw std::overflow_error("array domain exceeds AIGER variable space");
        ReserveBits(count * roots, elementWidth);
        return count;
    }

    void AddPoint(Id group, Id selector, BitVector fixed = {}) {
        auto &point = m_ports.points.at(group).emplace_back();
        point.selector = selector;
        point.fixed = std::move(fixed);
        m_addresses[group].push_back(selector ? selector : Constant(point.fixed.ToBinary()));
        const Id element = SourceSort(group).elementSort;
        for (Id root : m_owner.ArrayRoots(group)) {
            // An input stays an input. A state without next keeps a free
            // successor on every step, independently of its initial value.
            Id cell = Emit(m_source.Node(root).tag, element);
            point.cells.emplace(root, cell);
            m_values[root].push_back(cell);
        }
    }

    void DeclareRead(const Read &read) {
        auto &binding = m_ports.reads[read];
        const Id group = m_owner.ArrayGroup(read.array);
        if (Full(group)) return;
        if (read.address.kind == Address::Kind::Constant) {
            const auto &points = m_addresses.at(group);
            if (std::find(points.begin(), points.end(), Constant(read.address.bits)) != points.end()) return;
        }
        const Id element = SourceSort(read.array).elementSort;
        ReserveBits(1, m_source.Sort(element).width);
        binding.miss = Emit(BTOR2_TAG_input, element);
    }

    void DeclarePorts() {
        for (const auto &node : m_source.Nodes()) {
            if (node.tag != BTOR2_TAG_input && node.tag != BTOR2_TAG_state) continue;
            const auto &sort = m_source.Sort(node.sortId);
            if (sort.tag == BTOR2_TAG_SORT_array) {
                m_values[node.id];
            } else {
                ReserveBits(1, sort.width);
                m_ir.AddNode(node);
                m_ports.scalar.emplace(node.id, node.id);
            }
        }
        std::map<Id, size_t> sizes;
        for (const auto &[group, roots] : m_owner.Groups()) {
            m_ports.points[group];
            m_addresses[group];
            if (Full(group)) sizes[group] = DomainSize(group);
        }
        for (const auto &[group, count] : sizes) {
            m_ports.points.at(group).reserve(count);
            m_addresses.at(group).reserve(count);
            for (Id root : m_owner.ArrayRoots(group)) m_values.at(root).reserve(count);
            for (size_t z = 0; z < count; ++z)
                AddPoint(group, 0, BitVector::FromUInt64(m_owner.IndexWidth(group), z));
        }
        for (const Target &target : m_precision.targets) {
            const Id group = target.group;
            if (Full(group)) continue;
            const auto &sort = SourceSort(group);
            ReserveBits(m_owner.ArrayRoots(group).size(), m_source.Sort(sort.elementSort).width);
            if (target.address.kind == Address::Kind::Constant) {
                AddPoint(group, 0, target.address.ConstantValue());
                continue;
            }
            ReserveBits(1, m_owner.IndexWidth(group));
            const Id selector = Emit(BTOR2_TAG_state, sort.indexSort);
            m_ports.selector.emplace(target, selector);
            Next(selector, selector);
            AddPoint(group, selector);
        }
        for (const Pair &q : m_precision.pairs) {
            m_ports.monitor[q];
            auto &binding = m_ports.pairs[q];
            ReserveBits(2, 1);
            binding.equal = Emit(BTOR2_TAG_state, m_bool);
            binding.nextInput = Emit(BTOR2_TAG_input, m_bool);
            binding.initial = m_owner.InitialValue(q);
            if (!Full(q.group)) {
                const auto &sort = SourceSort(q.group);
                ReserveBits(1, m_owner.IndexWidth(q.group));
                ReserveBits(2, m_source.Sort(sort.elementSort).width);
                binding.omega = Emit(BTOR2_TAG_input, sort.indexSort);
                binding.left.miss = Emit(BTOR2_TAG_input, sort.elementSort);
                binding.right.miss = Emit(BTOR2_TAG_input, sort.elementSort);
            }
        }
        for (const auto &[id, read] : m_owner.OriginalReads()) DeclareRead(read);
        for (const Read &read : m_precision.reads) DeclareRead(read);
    }

    Id Scalar(Id id) const { return id < 0 ? -m_ports.scalar.at(-id) : m_ports.scalar.at(id); }

    Id AddressValue(const Address &address) {
        switch (address.kind) {
        case Address::Kind::Native: return Scalar(address.id);
        case Address::Kind::Witness: {
            const Id omega = m_ports.pairs.at(address.pair).omega;
            if (!omega) throw std::logic_error("witness of fully expanded comparison");
            return omega;
        }
        case Address::Kind::Constant: return Constant(address.bits);
        }
        throw std::logic_error("invalid array address kind");
    }

    Id PointValue(Term term, size_t i) const {
        return term.uniform ? Scalar(term.id) : m_values.at(term.id).at(i);
    }

    Id ReadAt(Id group, Term term, Id address, ReadBinding &binding, bool fixed = false) {
        const auto &points = m_addresses.at(group);
        size_t count = points.size();
        Id result = binding.miss;
        // A known hit is an exact fallback. Only earlier selectors can shadow
        // it. A dynamic read in a full group defaults to the last point.
        if (!result) {
            if (fixed) {
                count = std::find(points.begin(), points.end(), address) - points.begin();
                if (count == points.size()) throw std::logic_error("missing fixed array point");
            } else {
                if (!Full(group) || !count) throw std::logic_error("missing read fallback");
                --count;
            }
            result = PointValue(term, count);
        }
        // First physical hit wins for every read, including witnesses.
        // ReadReplay uses this same order to normalize duplicate selectors.
        const auto &slots = m_ports.points.at(group);
        while (count) {
            const size_t i = --count;
            if (fixed && !slots[i].selector) continue;
            result = Ite(Equal(address, points[i]), PointValue(term, i), result);
        }
        binding.value = result;
        return result;
    }

    Id BindRead(const Read &read) {
        return ReadAt(m_owner.ArrayGroup(read.array), {read.array}, AddressValue(read.address),
                      m_ports.reads.at(read), read.address.kind == Address::Kind::Constant);
    }

    Id PairValue(const Pair &pair) {
        if (pair.lhs == pair.rhs) return m_true;
        if (pair.lhs.uniform && pair.rhs.uniform) return Equal(Scalar(pair.lhs.id), Scalar(pair.rhs.id));
        return m_ports.pairs.at(pair).equal;
    }

    void Translate(const Btor2IRNode &node) {
        const auto &[a, b, c] = node.args;
        if (m_source.Sort(node.sortId).tag == BTOR2_TAG_SORT_array) {
            auto &values = m_values[node.id];
            const Id group = m_owner.ArrayGroup(node.id);
            const auto &addresses = m_addresses.at(group);
            if (addresses.empty()) return;
            values.reserve(addresses.size());
            switch (node.tag) {
            case BTOR2_TAG_write: {
                const Id address = Scalar(b), data = Scalar(c);
                const auto &base = m_values.at(a);
                const auto literal = m_owner.Constant(b);
                const auto &points = m_ports.points.at(group);
                for (size_t i = 0; i < addresses.size(); ++i) {
                    if (literal && !points[i].selector)
                        values.push_back(points[i].fixed == *literal ? data : base.at(i));
                    else
                        values.push_back(Ite(Equal(addresses[i], address), data, base.at(i)));
                }
                break;
            }
            case BTOR2_TAG_ite: {
                const Id condition = Scalar(a);
                const auto &yes = m_values.at(b), &no = m_values.at(c);
                for (size_t i = 0; i < addresses.size(); ++i)
                    values.push_back(Ite(condition, yes.at(i), no.at(i)));
                break;
            }
            case BTOR2_TAG_const: values.assign(addresses.size(), Scalar(a)); break;
            default: throw std::logic_error("unsupported array point expression");
            }
            return;
        }

        Id value = node.id;
        auto q = m_owner.Comparisons().find(node.id);
        if (q != m_owner.Comparisons().end()) {
            value = PairValue(q->second);
            if (node.tag == BTOR2_TAG_neq) value = -value;
        } else if (node.tag == BTOR2_TAG_read) {
            value = BindRead(m_owner.OriginalReads().at(node.id));
        } else {
            Btor2IRNode copy = node;
            for (unsigned i = 0; i < node.OperandCount(); ++i) copy.args[i] = Scalar(node.args[i]);
            m_ir.AddNode(copy);
        }
        m_ports.scalar.emplace(node.id, value);
    }

    void BuildTransitions() {
        for (const auto &node : m_source.Nodes()) {
            if (node.tag != BTOR2_TAG_init && node.tag != BTOR2_TAG_next) continue;
            const Id root = node.args[0], rhs = node.args[1];
            const auto &sort = SourceSort(root);
            if (sort.tag == BTOR2_TAG_SORT_bitvec) {
                Btor2IRNode copy = node;
                copy.args[1] = Scalar(rhs);
                m_ir.AddNode(copy);
                continue;
            }
            const Term term{rhs, SourceSort(rhs).tag == BTOR2_TAG_SORT_bitvec};
            const auto &cells = m_values.at(root);
            for (size_t i = 0; i < cells.size(); ++i)
                Emit(node.tag, sort.elementSort, {cells[i], PointValue(term, i)});
        }
        for (const auto &[q, b] : m_ports.pairs) {
            Next(b.equal, b.nextInput);
            if (b.initial.kind == Initial::Kind::Same) Init(b.equal, m_true);
            if (b.initial.kind == Initial::Kind::Defaults)
                Init(b.equal, Equal(Scalar(b.initial.lhs), Scalar(b.initial.rhs)));
        }
    }

    void BuildComparisons() {
        for (auto &[q, b] : m_ports.pairs) {
            Id same = m_true;
            const auto count = m_addresses.at(q.group).size();
            for (size_t i = 0; i < count; ++i) {
                const Id lhs = PointValue(q.lhs, i);
                const Id rhs = PointValue(q.rhs, i);
                same = And(same, Equal(lhs, rhs));
            }
            if (Full(q.group)) {
                Require(Equal(b.equal, same));
            } else {
                if (same != m_true) Require(Implies(b.equal, same));
                const Id left = ReadAt(q.group, q.lhs, b.omega, b.left);
                const Id right = ReadAt(q.group, q.rhs, b.omega, b.right);
                Require(Equal(b.equal, Equal(left, right)));
            }
        }
    }

    Id Register(Id initial, Id next) {
        ReserveBits(1, 1);
        const Id state = Emit(BTOR2_TAG_state, m_bool);
        Init(state, initial);
        Next(state, next);
        return state;
    }

    Id TranslateFormula(const Formula &f, const std::map<Expr, Id> &values) {
        const auto arg = [&](size_t i) { return values.at(f.args.at(i)); };
        switch (f.op) {
        case Op::Scalar: return Scalar(f.scalar);
        case Op::Constant: return Constant(f.bits);
        case Op::Read: return m_ports.reads.at(f.read).value;
        case Op::Pair: return PairValue(f.pair);
        case Op::Witness: return AddressValue(Address::Witness(f.pair));
        case Op::First:
            if (!m_ports.first) m_ports.first = Register(m_true, m_false);
            return m_ports.first;
        case Op::Not: return -arg(0);
        case Op::Equal: return Equal(arg(0), arg(1));
        case Op::Ite: return Ite(arg(0), arg(1), arg(2));
        case Op::And:
        case Op::Or: {
            const bool conjunction = f.op == Op::And;
            Id result = conjunction ? m_true : m_false;
            for (Expr child : f.args)
                result = conjunction ? And(result, values.at(child)) : Or(result, values.at(child));
            return result;
        }
        }
        throw std::logic_error("invalid lemma operator");
    }

    void BuildLemmas() {
        // Only visit premises of active conclusions. A stopped lemma may
        // mention a witness which was removed by this very expansion.
        std::vector<Expr> roots;
        for (const auto &lemma : m_precision.lemmas)
            if (!Full(lemma.conclusion.group)) roots.push_back(lemma.premise);
        std::map<Expr, Id> values;
        for (Expr e : FormulaNodes(m_owner, std::move(roots)))
            values.emplace_hint(values.end(), e, TranslateFormula(m_owner.Expression(e), values));

        std::map<Expr, Id> history;
        for (const auto &lemma : m_precision.lemmas) {
            const Pair &q = lemma.conclusion;
            if (Full(q.group)) continue;
            const Id premise = values.at(lemma.premise);
            Id previous = 0;
            if (lemma.step) {
                auto &h = history[lemma.premise];
                if (!h) h = Register(m_false, premise);
                previous = h;
            }
            // Constrain the edge just taken, including the terminal frame.
            // No condition refers to the terminal frame's free successor.
            const Id equal = m_ports.pairs.at(q).equal;
            const Id signal = Implies(lemma.step ? previous : premise, lemma.positive ? equal : -equal);
            Require(signal);
            m_ports.monitor.at(q).push_back({lemma, signal, premise, previous});
        }
    }

    Id GuardState(Id initial) {
        ++m_ports.guardStates;
        const Id state = Emit(BTOR2_TAG_state, m_bool);
        Init(state, initial);
        return state;
    }

    Id Delay(Id value, unsigned depth) {
        while (depth) {
            const Id state = GuardState(m_false);
            Next(state, value);
            value = state;
            --depth;
        }
        return value;
    }

    Id DelayCoverage(const Sequence &sequence) {
        Id guard = m_true;
        for (auto [hit, d] : sequence) {
            ReserveBits(d, 1);
            guard = And(guard, Delay(hit, d));
            m_result.prefixLength = std::max(m_result.prefixLength, d);
        }
        return guard;
    }

    Id GreedyCoverage(const Sequence &sequence) {
        Id guard = m_true, prefix = m_false;
        for (size_t i = 0; i < sequence.size(); ++i) {
            const auto [hit, d] = sequence[i];
            ReserveBits(d, 2);
            // L' records the current hit on a miss by the preceding slots.
            // Its undelayed value is the fallback for all short prefixes.
            Id latest = hit;
            if (i) {
                ReserveBits(1, 1);
                const Id l = GuardState(m_true);
                latest = Ite(prefix, l, hit);
                Next(l, latest);
            }
            Id condition = latest;
            if (d) {
                // M is exactly the first stage of Delay^0_d(M'). M'_1 = 1.
                const Id m = GuardState(m_false);
                Next(m, i ? Or(m, -prefix) : m_true);
                const Id hadMiss = Delay(m, d - 1);
                const Id targetHit = Delay(latest, d);
                condition = Ite(hadMiss, targetHit, latest);
            }
            guard = And(guard, condition);
            if (i + 1 < sequence.size()) prefix = Or(prefix, hit);
        }
        return guard;
    }

    Id JointCoverage(const Sequence &sequence, bool ordered) {
        Id any = m_false, overlap = m_false, order = m_true, used = m_true;
        unsigned maxDelay = 0;
        ReserveBits(sequence.size(), 1);
        ReserveBits(ordered ? 1 : 2, 1);
        for (size_t i = 0; i < sequence.size(); ++i) {
            const auto [hit, d] = sequence[i];
            maxDelay = std::max(maxDelay, d);
            if (ordered && i) {
                const Id o = GuardState(m_true);
                const Id next = And(-hit, Or(sequence[i - 1].first, o));
                Next(o, next);
                order = And(order, next);
            }
            if (!ordered && i) overlap = Or(overlap, And(any, hit));
            if (!ordered || i + 1 == sequence.size()) {
                const Id u = GuardState(m_false);
                const Id next = Or(u, hit);
                Next(u, next);
                used = And(used, next);
            }
            any = Or(any, hit);
        }
        if (!ordered) {
            const Id e = GuardState(m_true);
            order = And(e, -overlap);
            Next(e, order);
        }
        const Id f = GuardState(m_true);
        const Id covered = And(f, any);
        Next(f, covered);
        Id guard = And(order, Or(covered, used));

        // Only H_k is delayed. All targets tap the same chain, initialized
        // to true so targets beyond this prefix impose no requirement.
        ReserveBits(maxDelay, 1);
        std::vector<Id> chain{any};
        while (chain.size() <= maxDelay) {
            const Id state = GuardState(m_true);
            Next(state, chain.back());
            chain.push_back(state);
        }
        for (const auto &term : sequence) guard = And(guard, chain[term.second]);
        return guard;
    }

    Id EmitCoverage(const Sequence &sequence) {
        switch (m_owner.Options().coverage) {
        case CoverageMode::DC: return DelayCoverage(sequence);
        case CoverageMode::GC: return GreedyCoverage(sequence);
        case CoverageMode::UC: return JointCoverage(sequence, false);
        case CoverageMode::OC: return JointCoverage(sequence, true);
        }
        throw std::logic_error("invalid array coverage mode");
    }

    void BuildBad() {
        // A sequence is local to a group AND an address. Preserve target
        // insertion order rather than sorting the existing delays.
        std::map<std::pair<Id, Address>, Sequence> sequences;
        for (const Target &t : m_precision.targets) {
            if (Full(t.group) || t.address.kind == Address::Kind::Constant) continue;
            Id hit = Equal(m_ports.selector.at(t), AddressValue(t.address));
            sequences[{t.group, t.address}].emplace_back(hit, t.delay);
        }
        Id guard = m_true;
        for (const auto &[key, sequence] : sequences) guard = And(guard, EmitCoverage(sequence));

        for (const auto &source : m_source.Nodes()) {
            if (source.tag != BTOR2_TAG_bad) continue;
            auto node = source;
            if (m_ports.bad) throw std::runtime_error("array abstraction requires one bad output");
            m_ports.bad = Scalar(node.args[0]);
            m_ports.guardedBad = And(m_ports.bad, guard);
            node.args[0] = m_ports.guardedBad;
            m_ir.AddNode(node);
        }
        if (!m_ports.bad) throw std::runtime_error("missing bad output in array abstraction");
    }

    const ArrayAbstraction &m_owner;
    const Btor2IR &m_source;
    BuildResult m_result;
    const Precision &m_precision;
    Btor2IR &m_ir;
    Bindings &m_ports;
    Id m_bool{0}, m_true{0}, m_false{0};
    size_t m_remainingBits{std::numeric_limits<uint32_t>::max() >> 1};
    std::map<uint32_t, Id> m_sorts;
    std::map<std::string, Id> m_constants;
    std::map<std::pair<Id, Id>, Id> m_equalities;
    std::map<Id, std::vector<Id>> m_addresses;        // selector or fixed address, by group
    std::unordered_map<Id, std::vector<Id>> m_values; // point values, by array term
};

ArrayAbstraction::BuildResult ArrayAbstraction::Build(Precision precision) const {
    ValidatePrecision(precision);
    return Builder(*this, std::move(precision)).Run();
}

} // namespace car
