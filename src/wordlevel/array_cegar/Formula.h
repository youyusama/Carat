#pragma once

#include "ArrayAbstraction.h"

#include <map>
#include <set>
#include <string>
#include <vector>

namespace car::arrays {

// Stable expression IDs are topological. Walk all branches for registration,
// validation and lowering. Evaluation may skip already computed subtrees.
inline std::set<Expr> FormulaNodes(const ArrayAbstraction &model, std::vector<Expr> work,
                                  const FormulaValues *known = nullptr) {
    std::set<Expr> nodes;
    while (!work.empty()) {
        const Expr e = work.back();
        work.pop_back();
        if ((known && known->count(e)) || !nodes.insert(e).second) continue;
        const auto &f = model.Expression(e);
        work.insert(work.end(), f.args.begin(), f.args.end());
    }
    return nodes;
}

class Formulas {
  public:
    explicit Formulas(ArrayAbstraction &model) : m_model(model) {}

    Expr First() { return Make(Op::First); }
    Expr Bool(bool value) { return Constant(value ? "1" : "0"); }
    Expr Not(Expr a);
    Expr Equal(Expr a, Expr b);
    Expr Ite(Expr g, Expr x, Expr y);
    Expr And(const std::vector<Expr> &terms) { return Combine(Op::And, terms); }
    Expr Or(const std::vector<Expr> &terms) { return Combine(Op::Or, terms); }
    Expr ReadValue(const Read &read);
    Expr Witness(const Pair &q);
    Expr Comparison(const Pair &q);
    Expr Scalar(Id id);

  private:
    Expr Constant(std::string bits);
    Expr Make(Op op, std::vector<Expr> args = {});
    Expr Combine(Op op, const std::vector<Expr> &terms);

    ArrayAbstraction &m_model;
    std::map<Id, Expr> m_scalars;
};

std::string PairName(const Pair &q);
std::string DescribeAddress(const Address &address);
std::string DescribeLemma(const ArrayAbstraction &model, const Lemma &lemma);

} // namespace car::arrays
