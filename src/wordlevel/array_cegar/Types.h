#pragma once

#include "WLTrace.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace car::arrays {

using Id = int64_t;

// Uniform terms use the signed scalar default. Their array type is fixed by
// the group of the containing pair, never by the scalar's identity.
struct Term {
    Id id{0};
    bool uniform{false};
    auto key() const { return std::tie(uniform, id); }
    bool operator<(const Term &b) const { return key() < b.key(); }
    bool operator==(const Term &b) const { return key() == b.key(); }
};

struct Pair {
    Id group{0};
    Term lhs, rhs;
    static Pair Make(Id group, Term a, Term b) { return {group, std::min(a, b), std::max(a, b)}; }
    auto key() const { return std::tie(group, lhs, rhs); }
    bool operator<(const Pair &b) const { return key() < b.key(); }
    bool operator==(const Pair &b) const { return key() == b.key(); }
};

using Conflict = std::pair<size_t, Pair>;

struct Address {
    enum class Kind { Native, Witness, Constant };
    Kind kind{Kind::Native};
    Id id{0}; // signed source reference
    Pair pair;
    std::string bits; // fixed-width MSB first
    static Address Native(Id id) { return {Kind::Native, id, {}, {}}; }
    static Address Witness(Pair q) { return {Kind::Witness, 0, q, {}}; }
    static Address Constant(const BitVector &v) { return {Kind::Constant, 0, {}, v.ToBinary()}; }
    BitVector ConstantValue() const { return BitVector::FromBinary(static_cast<uint32_t>(bits.size()), bits); }
    auto key() const { return std::tie(kind, id, pair, bits); }
    bool operator<(const Address &b) const { return key() < b.key(); }
    bool operator==(const Address &b) const { return key() == b.key(); }
};

struct Read {
    Id original{0}; // zero for an auxiliary root read
    Id array{0};
    Address address;
    auto key() const { return std::tie(original, array, address); }
    bool operator<(const Read &b) const { return key() < b.key(); }
    bool operator==(const Read &b) const { return key() == b.key(); }
};

struct Target {
    Id group{0};
    Address address;
    unsigned delay{0};
    auto key() const { return std::tie(group, address, delay); }
    bool operator<(const Target &b) const { return key() < b.key(); }
    bool operator==(const Target &b) const { return key() == b.key(); }
};

// Interned DAG. Child indices precede parents, zero is invalid.
using Expr = size_t;
using FormulaValues = std::map<Expr, BitVector>;
enum class Op { Scalar, Constant, Read, Pair, Witness, First, Not, And, Or, Equal, Ite };
struct Formula {
    Op op;
    Id scalar{0};
    std::string bits;
    Read read;
    Pair pair;
    std::vector<Expr> args;
    // Inferred once when interning, independent of the current precision.
    uint32_t width{0};
    Expr witness{0}; // Unique witness leaf, or zero for a witness-free formula.
    auto key() const { return std::tie(op, scalar, bits, read, pair, args); }
    bool operator<(const Formula &b) const { return key() < b.key(); }
};

struct Lemma {
    bool step{false};
    Expr premise{0};
    Pair conclusion;
    bool positive{true};
    std::optional<Pair> witness;
    auto key() const { return std::tie(step, premise, conclusion, positive); }
    bool operator<(const Lemma &b) const { return key() < b.key(); }
    bool operator==(const Lemma &b) const { return key() == b.key(); }
};

struct RefinementBatch {
    std::set<Target> targets;
    std::set<Read> reads;
    std::set<Pair> pairs;
    std::set<Lemma> lemmas;
};

struct Precision {
    // Physical order is append-only within each (group,address) sequence.
    std::vector<Target> targets;
    std::set<Id> full;
    std::set<Read> reads; // auxiliary only
    std::set<Pair> pairs;
    std::set<Lemma> lemmas;
    unsigned MaxDelay() const {
        unsigned delay = 0;
        for (const auto &target : targets)
            if (!full.count(target.group)) delay = std::max(delay, target.delay);
        return delay;
    }
};

struct Initial {
    enum class Kind { Free, Same, Defaults };
    Kind kind{Kind::Free};
    Id lhs{0}, rhs{0}; // signed scalar defaults
};
struct ReadBinding {
    Id value{0}, miss{0};
};
struct PairBinding {
    Id equal{0}, nextInput{0}, omega{0};
    Initial initial;
    ReadBinding left, right;
};
struct Monitor {
    Lemma lemma;
    Id signal{0}, premise{0}, history{0};
};
struct Point {
    // A point is either a frozen selector or a literal (also used by full groups).
    Id selector{0};
    BitVector fixed;
    std::map<Id, Id> cells; // root -> input/state
    const BitVector &Index(const WLTraceStep &initial) const {
        return selector ? initial.stateValues.at(selector) : fixed;
    }
};
struct Bindings {
    std::map<Id, Id> scalar; // positive source ID -> signed expression
    std::map<Target, Id> selector;
    std::map<Id, std::vector<Point>> points; // group -> points
    std::map<Read, ReadBinding> reads;
    std::map<Pair, PairBinding> pairs;
    std::map<Pair, std::vector<Monitor>> monitor;
    Id first{0}, bad{0}, guardedBad{0};
    size_t guardStates{0};
};

struct AnalysisResult {
    enum class Kind { ConcreteCandidate, Refined, Unknown };
    Kind kind{Kind::Unknown};
    WLTrace trace;
    RefinementBatch batch;
    std::string reason;
    size_t readCorrections{0}, comparisonCorrections{0}, trials{0}, retained{0}, simulations{0};
    double replayMs{0}, refineMs{0};
    std::vector<std::string> details;
    bool verbose{false};
};

inline bool EarlyExpand(size_t count, uint32_t width) {
    if (width == 1) return count >= 2;
    return width >= 2 && width <= std::numeric_limits<size_t>::digits && count >= (size_t{3} << (width - 2));
}

} // namespace car::arrays
