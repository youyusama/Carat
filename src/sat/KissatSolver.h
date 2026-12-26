// created by Jianwen Li
// Kissat API for BMC
#pragma once

#include "ISolver.h"
#include "Model.h"
extern "C" {
#include "kissat/src/kissat.h"
}
#include <assert.h>
#include <memory>
#include <stdexcept>


namespace car {

class KissatSolver : public ISolver {
  public:
    KissatSolver(Model &m);
    ~KissatSolver() {
        if (m_solver != nullptr) {
            kissat_release(m_solver);
        }
    }

    void AddClause(const Cube &cls) override;
    bool Solve() override;
    bool Solve(const Cube &assumption) override;
    std::pair<Cube, Cube> GetAssignment(bool prime) override;
    bool Failed(Lit assumption) override;
    Var MaxVar() const override { return m_maxId; }
    Var GetNewVar() override;
    void AddTempClause(const Cube &cls) override;
    void ReleaseTempClause() override;

    inline Tbool GetModel(Var id) override {
        int val = kissat_value(m_solver, id);
        if (!val) return T_UNDEF; // unused port in this unrolling
        if (val < 0) {
            return T_FALSE;
        } else {
            return T_TRUE;
        }
    }
  protected:
    Model &m_model;
    Var m_maxId;

    [[noreturn]] static void Unsupported(const char *fn);
    void EnsureReserved(const Cube &cls);

    kissat *m_solver = nullptr;
};

} // namespace car
