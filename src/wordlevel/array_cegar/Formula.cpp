#include "Formula.h"

#include <sstream>
#include <utility>

namespace car::arrays {

// Normalize using syntax and constants only. Never specialize to a replay.
Expr Formulas::Not(Expr a) {
    const auto &f = m_model.Expression(a);
    if (f.op == Op::Not) return f.args.front();
    if (f.op == Op::Constant) {
        auto bits = f.bits;
        for (char &b : bits) b = b == '0' ? '1' : '0';
        return Constant(std::move(bits));
    }
    return Make(Op::Not, {a});
}

Expr Formulas::Equal(Expr a, Expr b) {
    if (a == b) return Bool(true);
    const auto &x = m_model.Expression(a), &y = m_model.Expression(b);
    if (x.op == Op::Constant && y.op == Op::Constant) return Bool(x.bits == y.bits);
    return Make(Op::Equal, {a, b});
}

Expr Formulas::Ite(Expr g, Expr x, Expr y) {
    const auto &condition = m_model.Expression(g);
    if (condition.op == Op::Constant) return condition.bits == "1" ? x : y;
    return Make(Op::Ite, {g, x, y});
}

Expr Formulas::ReadValue(const Read &read) {
    Formula f{};
    f.op = Op::Read;
    f.read = read;
    return m_model.Intern(std::move(f));
}

Expr Formulas::Witness(const Pair &q) {
    Formula f{};
    f.op = Op::Witness;
    f.pair = q;
    return m_model.Intern(std::move(f));
}

Expr Formulas::Comparison(const Pair &q) {
    if (q.lhs == q.rhs) return Bool(true);
    if (q.lhs.uniform && q.rhs.uniform) return Equal(Scalar(q.lhs.id), Scalar(q.rhs.id));
    Formula f{};
    f.op = Op::Pair;
    f.pair = q;
    return m_model.Intern(std::move(f));
}

// Preserve original scalar DAGs. Normalize read leaves, negations, and
// reversed or negated equality aliases so complementary premises cancel.
Expr Formulas::Scalar(Id id) {
    if (auto it = m_scalars.find(id); it != m_scalars.end()) return it->second;
    std::vector<Id> work{id};
    while (!work.empty()) {
        Id current = work.back();
        if (m_scalars.count(current)) {
            work.pop_back();
            continue;
        }
        const auto &n = m_model.IR().Node(current);
        Expr value;
        if (current < 0 || n.tag == BTOR2_TAG_not) {
            Id child = current < 0 ? -current : n.args[0];
            if (!m_scalars.count(child)) {
                work.push_back(child);
                continue;
            }
            value = Not(m_scalars.at(child));
        } else if (auto constant = m_model.Constant(current)) {
            value = Constant(constant->ToBinary());
        } else if (n.tag == BTOR2_TAG_read) {
            value = ReadValue(m_model.OriginalReads().at(current));
        } else if (auto it = m_model.Comparisons().find(current); it != m_model.Comparisons().end()) {
            const auto &q = it->second;
            if (q.lhs.uniform && q.rhs.uniform) {
                if (!m_scalars.count(q.lhs.id)) work.push_back(q.lhs.id);
                if (!m_scalars.count(q.rhs.id)) work.push_back(q.rhs.id);
                if (work.back() != current) continue;
            }
            value = Comparison(q);
            if (n.tag == BTOR2_TAG_neq) value = Not(value);
        } else {
            Formula f{};
            f.op = Op::Scalar;
            f.scalar = current;
            value = m_model.Intern(std::move(f));
        }
        m_scalars.emplace(current, value);
        work.pop_back();
    }
    return m_scalars.at(id);
}

Expr Formulas::Constant(std::string bits) {
    Formula f{};
    f.op = Op::Constant;
    f.bits = std::move(bits);
    return m_model.Intern(std::move(f));
}

Expr Formulas::Make(Op op, std::vector<Expr> args) {
    Formula f{};
    f.op = op;
    f.args = std::move(args);
    return m_model.Intern(std::move(f));
}

Expr Formulas::Combine(Op op, const std::vector<Expr> &terms) {
    const bool unit = op == Op::And;
    std::vector<Expr> result;
    std::map<Expr, bool> seen;
    auto add = [&](Expr e) {
        const auto &f = m_model.Expression(e);
        if (f.op == Op::Constant) return (f.bits == "1") == unit;
        const bool positive = f.op != Op::Not;
        auto [it, inserted] = seen.emplace(positive ? e : f.args.front(), positive);
        if (inserted) result.push_back(e);
        return it->second == positive;
    };
    for (Expr term : terms) {
        const auto &f = m_model.Expression(term);
        if (f.op == op) {
            for (Expr child : f.args)
                if (!add(child)) return Bool(!unit);
        } else if (!add(term))
            return Bool(!unit);
    }
    if (result.empty()) return Bool(unit);
    if (result.size() == 1) return result.front();
    return Make(op, std::move(result));
}

std::string PairName(const Pair &q) {
    auto name = [](Term term) { return (term.uniform ? "const " : "") + std::to_string(term.id); };
    return "(" + name(q.lhs) + "," + name(q.rhs) + ")";
}

std::string DescribeAddress(const Address &a) {
    if (a.kind == Address::Kind::Constant) return "0b" + a.bits;
    if (a.kind == Address::Kind::Witness) return "omega" + PairName(a.pair);
    return std::to_string(a.id);
}

// Print shared subterms once, with references to the stable source IDs.
std::string DescribeLemma(const ArrayAbstraction &model, const Lemma &lemma) {
    std::ostringstream out;
    for (Expr e : FormulaNodes(model, {lemma.premise})) {
        const auto &f = model.Expression(e);
        out << '%' << e << '=';
        switch (f.op) {
        case Op::First: out << "first"; break;
        case Op::Scalar: out << "node(" << f.scalar << ')'; break;
        case Op::Constant: out << "0b" << f.bits; break;
        case Op::Pair: out << "eq" << PairName(f.pair); break;
        case Op::Witness: out << "omega" << PairName(f.pair); break;
        case Op::Read:
            out << "read(" << f.read.array << ',' << DescribeAddress(f.read.address)
                << ",id=" << f.read.original << ')';
            break;
        case Op::Not: out << "not"; break;
        case Op::Equal: out << "eq"; break;
        case Op::Ite: out << "ite"; break;
        case Op::And: out << "and"; break;
        case Op::Or: out << "or"; break;
        }
        for (Expr child : f.args) out << " %" << child;
        out << "  ";
    }
    out << '%' << lemma.premise << " -> " << (lemma.step ? "next " : "") << (lemma.positive ? "eq" : "neq")
        << PairName(lemma.conclusion);
    return out.str();
}

} // namespace car::arrays
