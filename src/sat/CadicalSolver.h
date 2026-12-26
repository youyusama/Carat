#pragma once

#include "ISolver.h"
#include "Model.h"
#include "cadical/src/cadical.hpp"
#include <memory>

namespace car {

class CadicalSolver : public ISolver, public CaDiCaL::Solver {
  public:
    CadicalSolver(Model &m);
    ~CadicalSolver();

    void AddClause(const Cube &cls) override;
    bool Solve() override;
    bool Solve(const Cube &assumption) override;
    std::pair<Cube, Cube> GetAssignment(bool prime) override;
    bool Failed(Lit assumption) override;
    Var MaxVar() const override { return m_maxId; }
    inline Var GetNewVar() override {
        return ++m_maxId;
    }
    void AddTempClause(const Cube &cls) override;
    void ReleaseTempClause() override;
    inline Tbool GetModel(Var id) override {
        if (val(id) > 0)
            return T_TRUE;
        else {
            assert(val(id) < 0);
            return T_FALSE;
        }
    }
  protected:
    Model &m_model;
    Var m_maxId;
    std::vector<Lit> m_tempClause;
};

} // namespace car
