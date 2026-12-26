#pragma once

extern "C" {
#include "aiger.h"
}

#include "CarTypes.h"
#include "CircuitGraph.h"
#include "Log.h"
#include "Settings.h"
#include "TernarySim.h"
#include "WitnessBuilder.h"
#include "minicore/src/solver.h"
#include <algorithm>
#include <assert.h>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <math.h>
#include <memory>
#include <queue>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace car {

class EquivalenceManager {
  public:
    EquivalenceManager() {}
    ~EquivalenceManager() {}

    Lit FindLit(Lit a); // update and get the equivalence of a

    void AddEquivalence(Lit a, Lit b);

    inline bool IsEquivalent(Lit a, Lit b) { return FindLit(a) == FindLit(b); }

    inline bool HasEquivalence(Var a) { return m_equivalenceMap.count(a) > 0; }
    inline bool HasEquivalence(Lit a) { return HasEquivalence(VarOf(a)); }

    inline int Size() { return m_equivalenceMap.size(); }

    const std::unordered_map<Var, Lit, std::hash<Var>> &GetEquivalenceMap() const { return m_equivalenceMap; }

    void PrintEquivalenceMap() {
        for (const auto &it : m_equivalenceMap) {
            std::cout << it.first << " -> " << ToSigned(it.second) << std::endl;
        }
    }

  private:
    std::unordered_map<Var, Lit, std::hash<Var>> m_equivalenceMap;

    Lit FindRootRecursive(Var key);
};


using DynamicSignature = std::vector<uint64_t>;

struct DynamicSignatureHash {
    std::size_t operator()(const DynamicSignature &s) const {
        std::size_t h = 0;
        std::hash<uint64_t> hasher;
        for (uint64_t chunk : s) {
            h ^= hasher(chunk) + 0x9e3779b9 + (h << 6) + (h >> 2);
        }
        return h;
    }
};

using DynamicSignatureMap = std::unordered_map<DynamicSignature, std::vector<Lit>, DynamicSignatureHash>;

class Model;

struct KLivenessCounter {
    unsigned int k = 0;
    int cur = 0;
    std::vector<Var> latches;
};

class Model {
  public:
    enum class PropKind {
        Safety,
        Liveness
    };

    Model(Settings settings, Log &log);
    Model(Settings settings, Log &log, std::shared_ptr<aiger> aig);

    // Checker-facing variables always use the final CNF numbering.
    Var TrueId() const { return m_cnfTrueVar; }
    Var NumVar() const { return static_cast<Var>(m_cnf.cnfToRaw.size() - 1); }

    bool IsTrue(Lit lit) const { return lit == LIT_TRUE || lit == MkLit(TrueId()); }
    bool IsFalse(Lit lit) const { return lit == LIT_FALSE || lit == ~MkLit(TrueId()); }
    bool IsConstant(Lit lit) const { return IsTrue(lit) || IsFalse(lit); }

    bool IsInput(Lit lit) const { return m_circuitGraph->IsInput(RawVar(lit)); }
    bool IsLatch(Lit lit) const { return m_circuitGraph->IsLatch(RawVar(lit)); }
    bool IsAnd(Lit lit) const { return m_circuitGraph->IsAnd(RawVar(lit)); }

    inline std::shared_ptr<aiger> GetAiger() { return m_aiger; }
    inline std::shared_ptr<const aiger> GetAiger() const { return m_aiger; }

    inline CircuitGraph *GetCircuitGraph() { return m_circuitGraph.get(); }
    inline const CircuitGraph *GetCircuitGraph() const { return m_circuitGraph.get(); }

    int GetNumInputs() const { return static_cast<int>(m_cnf.inputs.size()); }
    int GetNumLatches() const { return static_cast<int>(m_cnf.latches.size()); }
    inline Cube &GetInitialState() { return m_initialState; }

    const std::vector<Var> &GetModelInputs() const { return m_cnf.inputs; }
    const std::vector<Var> &GetModelLatches() const { return m_cnf.latches; }
    const std::vector<Var> &GetModelGates() const { return m_cnf.gates; }
    const std::vector<Var> &GetPropertyCOIInputs() const { return m_cnf.propertyInputs; }

    inline Lit GetBadRaw() const { return m_bad; }
    inline Lit GetBad() { return ToCNFLit(m_bad); }
    inline Lit GetProperty() { return ~ToCNFLit(m_bad); }

    int GetKLiveStep() { return m_kliveStep; }
    int KLivenessIncrement(Var solverMax);
    Lit GetKLiveSignal(int k) { return m_kliveSignals[k]; }
    const std::vector<Clause> &GetKLiveClauses(int k) const { return m_kliveTransClauses[k]; }

    inline PropKind GetPropKind() const { return m_propKind; }

    inline Lit LookupPrime(Lit lit) {
        size_t idx = PackedIndex(lit);
        assert(idx < m_lookupPrime.size());
        assert(m_lookupPrime[idx] != Lit{});
        return m_lookupPrime[idx];
    }

    Lit EnsurePrimeK(Lit id, int k);

    const std::vector<Clause> &GetClauses() const { return m_cnfClauses; }

    const std::vector<Clause> &GetSimpClauses() const {
        return m_settings.cadicalSimp ? m_simpClauses : m_cnfClauses;
    }

    const Cube &GetConstraints() { return m_constraints; };

    inline bool IsInnard(int id) {
        if (m_settings.internalSignals &&
            m_innards.find(AbsLit(id)) != m_innards.end()) {
            return true;
        } else {
            return false;
        }
    }

    std::vector<Var> &GetInnards() { return m_innardsVec; };

    int GetInnardslvl(Var id) {
        std::unordered_map<Var, int>::iterator it = m_innardsLvl.find(id);
        if (it == m_innardsLvl.end()) return 0;
        return it->second;
    }

    int GetInnardslvl(Lit lit) {
        return GetInnardslvl(VarOf(lit));
    }

    std::vector<Var> GetCOIDomain(const Cube &c);

    const std::vector<std::vector<Var>> &GetDependencyVec() const { return m_dependencyVec; }

    const std::unordered_map<Var, Lit, std::hash<Var>> &GetEquivalenceMap() const {
        return m_equivalenceManager->GetEquivalenceMap();
    }

    // Only export boundaries restore circuit IDs. Liveness checkers share CNF traces.
    void RestoreCube(Cube &cube) const;
    void RestoreTrace(std::vector<std::pair<Cube, Cube>> &trace) const;
    void RefineWitnessPropertyLit(WitnessBuilder &builder);

    Lit GetLatchResetLit(Var latch) const;
    Lit GetLatchNextLit(Var latch) const;
    void SetLatchReset(Var latch, Lit reset);
    void SetLatchNext(Var latch, Lit next);
    void SetBad(Lit bad);
    void Rebuild();
    Var NewInputVar();
    Var NewLatchVar();
    Var GetNewVar() { return ++m_maxId; }
    Lit MakeAND(Lit a, Lit b);
    Lit MakeOR(Lit a, Lit b);
    Lit MakeXOR(Lit a, Lit b);
    Lit MakeXNOR(Lit a, Lit b);
    Lit MakeITE(Lit i, Lit t, Lit e);

  private:
    void InitializeFromAiger();
    void BuildPreprocessingCNF();
    void BuildCNF();
    void BuildCNFMapping();
    void ExtendCNFMapping(Var latch);

    void SetTsimReachedStateCubes(const std::vector<Cube> &cubes);

    void ApplyEquivalence();

    void EliminateGateResets();

    void UpdateDependencyVecDAGCNF();

    void CollectConstraints();

    void CollectInitialState();

    void CollectNextValueMapping(const std::vector<Var> &latches);

    void CollectCNFClauses();

    void CollectClauses();

    int InnardsLogiclvlDFS(Var id);

    void CollectInnards();

    void SimplifyClauses();

    void SimplifyDAGClauses();

    Lit BuildLiveness();

    Lit BuildSingleFairness(const Cube &conds);

    bool SimplifyModelByTernarySimulation();

    void SimplifyModelByRandomSimulation();

    void SimplifyModelBySATSimulation();

    void EncodeStatesToSignatures(const std::vector<Cube> &states, DynamicSignatureMap &signatures);

    void EncodeTernaryValuesToBitSignatures(const std::vector<std::vector<Tbool>> &values, const Cube &vars, DynamicSignatureMap &signatures);

    bool CheckLatchEquivalenceBySAT(Lit a, Lit b);

    void ResetLatchEquivalenceSolvers();

    void EnsureLatchEqBaseSolver();

    void EnsureLatchEqIndSolver();

    bool CheckLatchEquivalenceBase(Lit a, Lit b);

    bool CheckLatchEquivalenceInd(Lit a, Lit b);

    bool TryGetConstInit(Lit lit, Lit &out) const;

    bool CheckGateEquivalenceBySAT(Lit a, Lit b);

    void BuildEquivalenceWitness();

    void BuildEquivalenceClauses(std::vector<Clause> &out);

    void NormalizeReachedStateRegion(EquivalenceWitness &witness);

    const EquivalenceWitness &GetEquivalenceWitness();

    // Constants, primed innards and unrolling variables have no circuit node.
    Var RawVar(Lit lit) const {
        const Var v = VarOf(lit);
        return v < m_cnf.cnfToRaw.size() ? m_cnf.cnfToRaw[v] : VAR_UNDEF;
    }

    Lit ToCNFLit(Lit lit) const;
    Lit FromCNFLit(Lit lit) const;
    Clause ToCNFClause(const Clause &cls) const;

    inline void SetPrimeMap0(Var v, Lit prime_lit) {
        m_primeMaps[0][v] = prime_lit;

        size_t pos = PackedIndex(MkLit(v));
        size_t neg = PackedIndex(~MkLit(v));
        if (neg >= m_lookupPrime.size()) {
            m_lookupPrime.resize(neg + 1, Lit{});
        }
        m_lookupPrime[pos] = prime_lit;
        m_lookupPrime[neg] = ~prime_lit;
    }

    Settings m_settings;
    Log &m_log;
    std::shared_ptr<aiger> m_aiger;
    std::shared_ptr<CircuitGraph> m_circuitGraph;

    // CircuitGraph and the preprocessing proof keep their original variable IDs.
    struct CNFMapping {
        std::vector<Var> rawToCnf;
        std::vector<Var> cnfToRaw{VAR_UNDEF};
        std::vector<Var> inputs, latches, gates, propertyInputs;
    };
    CNFMapping m_cnf;
    Var m_cnfTrueVar{0};
    Var m_maxId{0}; // Includes variables allocated by unrolling.
    Cube m_initialState;
    Cube m_constraints;
    Lit m_bad;
    KLivenessCounter m_kliveCounter;
    PropKind m_propKind{PropKind::Safety};
    std::vector<Clause> m_rawClauses;
    std::vector<Clause> m_cnfClauses; // CNF, e.g. (a|b|c) * (-a|c)
    std::vector<Clause> m_simpClauses;

    std::vector<std::unordered_map<Var, Lit, std::hash<Var>>> m_primeMaps;
    std::vector<Lit> m_lookupPrime;
    std::unordered_map<int, std::vector<int>> m_preValueOfLatchMap;

    std::vector<std::vector<Var>> m_dependencyVec;

    std::shared_ptr<EquivalenceManager> m_equivalenceManager;

    std::unique_ptr<minicore::Solver> m_gateEqSolver;
    ResetWitness m_resetWitness;
    std::unique_ptr<minicore::Solver> m_latchEqBaseSolver;
    std::unique_ptr<minicore::Solver> m_latchEqIndSolver;

    EquivalenceWitness m_equivalenceWitness;
    bool m_equivalenceWitnessReady{false};

    std::unordered_set<Var> m_innards;
    std::vector<Var> m_innardsVec;
    std::unordered_map<Var, int> m_innardsLvl;

    int m_kliveStep{0};
    Cube m_kliveSignals;
    std::vector<std::vector<Clause>> m_kliveTransClauses;
};
} // namespace car
