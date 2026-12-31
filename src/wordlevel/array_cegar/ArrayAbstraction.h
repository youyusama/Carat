#pragma once

#include "Settings.h"
#include "Types.h"
#include "model/Btor2IR.h"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>

namespace car {

struct ArrayOptions {
    CoverageMode coverage{CoverageMode::GC};
    EqualitySelection selection{EqualitySelection::Greedy};
    bool lemmas{true};
    bool earlyExpand{true};
    bool initialConstantSlots{true};
};

// One fixed PropertyIR and one append-only formula table per verification.
// A BuildResult owns the IR, precision and bindings of exactly one iteration.
class ArrayAbstraction {
    class Builder;

  public:
    using Precision = arrays::Precision;
    using RefinementBatch = arrays::RefinementBatch;
    using AnalysisResult = arrays::AnalysisResult;
    using TrackingTarget = arrays::Target;
    enum class ExpansionReason { Early, DCCapacity };
    using Expansions = std::map<int64_t, ExpansionReason>;

    class BuildResult {
      public:
        const Btor2IR &IR() const { return ir; }
        const Precision &Snapshot() const { return precision; }
        const arrays::Bindings &Ports() const { return bindings; }
        unsigned PrefixLength() const { return prefixLength; }

      private:
        friend class ArrayAbstraction;
        friend class Builder;
        BuildResult(const ArrayAbstraction &owner, Precision &&p) : owner(&owner), precision(std::move(p)) {}
        const ArrayAbstraction *owner;
        Precision precision;
        Btor2IR ir;
        arrays::Bindings bindings;
        unsigned prefixLength{0};
    };

    explicit ArrayAbstraction(const Btor2IR &ir, ArrayOptions options = {});
    ArrayAbstraction(Btor2IR &&, ArrayOptions = {}) = delete;
    const Btor2IR &IR() const { return m_ir; }
    const ArrayOptions &Options() const { return m_options; }
    Precision InitialPrecision() const;
    BuildResult Build(Precision precision) const;
    AnalysisResult AnalyzeCounterexample(const BuildResult &build, WLTrace choices, bool verbose = false);
    std::optional<Precision> ExtendPrecision(const BuildResult &build, const RefinementBatch &batch,
                                            Expansions *expanded = nullptr) const;

    int64_t ArrayGroup(int64_t id) const { return m_groups.at(id); }
    const std::vector<int64_t> &ArrayRoots(int64_t id) const { return m_roots.at(ArrayGroup(id)); }
    const auto &Groups() const { return m_roots; }
    const auto &Inits() const { return m_init; }
    const auto &Next() const { return m_next; }
    const auto &OriginalReads() const { return m_reads; }
    // Positive source ID -> canonical pair. Includes trivial self comparisons.
    const auto &Comparisons() const { return m_pairs; }
    uint32_t IndexWidth(int64_t group) const;
    arrays::Address OriginalAddress(int64_t signedId) const;
    arrays::Read RootRead(int64_t root, const arrays::Address &address) const;
    arrays::Initial InitialValue(const arrays::Pair &q) const;
    bool ExpandsInit(arrays::Term term) const;
    std::optional<BitVector> Constant(int64_t signedId) const;

    arrays::Expr Intern(arrays::Formula formula);
    const arrays::Formula &Expression(arrays::Expr id) const { return *m_formulas.byId.at(id - 1); }
    void CheckBuild(const BuildResult &build) const;
    void ValidatePrecision(const Precision &precision) const;
    unsigned MaxDelay(const BuildResult &build) const { return build.Snapshot().MaxDelay(); }
    size_t SelectorCount(const BuildResult &build) const { return build.Ports().selector.size(); }
    size_t SlotCount(const BuildResult &build) const;

  private:
    void IndexGroups();
    void IndexValues();
    void IndexInitialTerms();
    void ValidateAddress(int64_t group, const arrays::Address &address, const Precision &precision) const;
    void ValidateAuxiliaryPair(const arrays::Pair &pair) const;
    void ValidateSupportRead(const arrays::Read &read, const Precision &precision) const;
    void ValidateLemmas(const std::set<arrays::Lemma> &lemmas, const Precision &precision) const;
    const Btor2IR &m_ir;
    ArrayOptions m_options;
    std::vector<int64_t> m_valueOrder;
    std::set<arrays::Pair> m_initialPairs;
    std::unordered_map<int64_t, int64_t> m_groups;
    std::map<int64_t, std::vector<int64_t>> m_roots;
    std::map<int64_t, int64_t> m_init, m_next;
    std::map<int64_t, arrays::Read> m_reads;
    std::map<int64_t, arrays::Pair> m_pairs;
    std::map<std::pair<int64_t, arrays::Address>, int64_t> m_firstRead;
    std::set<std::pair<int64_t, int64_t>> m_native;
    struct InitialTerm {
        size_t identity;
        int64_t defaultValue;
        bool expanded;
    };
    std::unordered_map<int64_t, InitialTerm> m_initial;
    // Map keys own the formulas. Insertion and move preserve their addresses.
    // An independent copy must index its own keys.
    struct FormulaTable {
        std::map<arrays::Formula, arrays::Expr> symbols;
        std::vector<const arrays::Formula *> byId;
        FormulaTable() = default;
        FormulaTable(FormulaTable &&) = default;
        FormulaTable(const FormulaTable &other) : symbols(other.symbols), byId(symbols.size()) {
            for (const auto &[formula, id] : symbols) byId[id - 1] = &formula;
        }
    } m_formulas;
};

} // namespace car
