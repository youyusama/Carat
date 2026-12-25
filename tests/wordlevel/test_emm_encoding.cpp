// Inspect the private CNF encoder without exporting a production test API.
// The CMake target omits the separately compiled MemoryBMC.cpp object.
#include "../../src/wordlevel/MemoryBMC.cpp"

#include <iostream>
#include <set>

namespace car {
namespace {
struct Encoding {
    CnfFormula cnf;
    std::vector<int> sources;
    std::map<int64_t, std::vector<int>> bits;
    size_t aigGates;
    size_t rootReads;
};

struct EMMEncodingTestAccess {
    static std::set<int64_t> RequiredReads(const Btor2IR &ir,
                                         const std::vector<int64_t> &observations) {
        Log log(0, false);
        MemoryQuery query(ir, log);
        query.LowerRequiredValues(observations);
        query.DrainReadRequests();
        std::set<int64_t> result;
        for (const auto &request : query.m_readRequests) result.insert(request.nodeId);
        return result;
    }

    static Encoding Encode(const Btor2IR &ir, int64_t read,
                           const std::vector<int64_t> &observations) {
        Log log(0, false);
        MemoryQuery query(ir, log);
        auto *value = query.Evaluate(read);
        query.EncodeRead({read, value});
        // These fixtures have symbolic source conditions. Their final clause
        // is the explicit read-validity clause, exposing all exclusive selects.
        Encoding result;
        result.sources = query.m_cnf.Clauses().back();
        for (int64_t id : observations)
            result.bits.emplace(id, query.Bits(query.Evaluate(id)));
        result.bits.emplace(read, query.Bits(value));
        query.EncodeAigGates();
        result.cnf = query.m_cnf;
        result.aigGates = query.m_bitblastor.Gates().size();
        result.rootReads = query.m_rootReads.size();
        return result;
    }
};
} // namespace
} // namespace car

using namespace car;
static unsigned checks = 0;
static void Check(bool ok, const char *why) {
    ++checks;
    if (!ok) throw std::runtime_error(why);
}

// Boolean unit propagation only: no SAT decisions or algebraic knowledge of
// the encoder. This checks the propagation benefit required by the paper.
struct Propagation {
    std::unordered_map<int, bool> values;
    bool conflict{false};
    int Value(int literal) const {
        if (literal == CnfFormula::kTrue) return 1;
        if (literal == CnfFormula::kFalse) return 0;
        const int variable = literal > 0 ? literal : -literal;
        auto it = values.find(variable);
        if (it == values.end()) return -1;
        return literal > 0 ? it->second : !it->second;
    }
    void Assign(int literal) {
        const int old = Value(literal);
        if (old == 0) conflict = true;
        if (old < 0) values.emplace(literal > 0 ? literal : -literal, literal > 0);
    }
};

static Propagation Propagate(const CnfFormula &cnf, const std::vector<int> &assumptions) {
    Propagation result;
    for (int literal : assumptions) result.Assign(literal);
    bool changed = true;
    while (changed && !result.conflict) {
        changed = false;
        for (const auto &clause : cnf.Clauses()) {
            bool satisfied = false;
            unsigned unknown = 0;
            int unit = 0;
            for (int literal : clause) {
                const int value = result.Value(literal);
                if (value == 1) { satisfied = true; break; }
                if (value < 0) { ++unknown; unit = literal; }
            }
            if (satisfied) continue;
            if (!unknown) { result.conflict = true; break; }
            if (unknown == 1) { result.Assign(unit); changed = true; }
        }
    }
    return result;
}

static void AssignWord(std::vector<int> &assumptions, const std::vector<int> &bits,
                       unsigned value) {
    for (unsigned bit = 0; bit < bits.size(); ++bit)
        assumptions.push_back((value >> bit) & 1U ? bits[bit] : CnfFormula::Not(bits[bit]));
}

static void CheckExclusivity(const Encoding &encoding) {
    Check(encoding.sources.size() >= 2, "fixture exposes multiple source selections");
    for (size_t i = 0; i < encoding.sources.size(); ++i) {
        const auto selected = Propagate(encoding.cnf, {encoding.sources[i]});
        Check(!selected.conflict, "each candidate can be selected");
        for (size_t j = 0; j < encoding.sources.size(); ++j) {
            Check(selected.Value(encoding.sources[j]) == (i == j),
                  "one source decision immediately excludes every other source");
            if (j > i)
                Check(Propagate(encoding.cnf, {encoding.sources[i], encoding.sources[j]}).conflict,
                      "two selected sources conflict by unit propagation");
        }
        std::vector<int> rejected;
        for (size_t j = 0; j < encoding.sources.size(); ++j)
            if (i != j) rejected.push_back(CnfFormula::Not(encoding.sources[j]));
        const auto remaining = Propagate(encoding.cnf, rejected);
        Check(!remaining.conflict && remaining.Value(encoding.sources[i]) == 1,
              "read validity forces the remaining source");
    }
    Check(encoding.aigGates == 0,
          "memory forwarding is direct CNF and select gates, without a data ITE AIG");
}

struct Fixture {
    Btor2IR ir;
    int64_t bit, address, data, array;
    Fixture() {
        bit = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 1});
        address = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 2});
        data = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 4});
        array = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_array, 0, address, data});
        const auto zero = Add(BTOR2_TAG_zero, bit);
        Add(BTOR2_TAG_bad, 0, {zero});
    }
    int64_t Add(Btor2Tag tag, int64_t sort, std::initializer_list<int64_t> args = {}) {
        Btor2IRNode node;
        node.id = ir.FreshId(); node.tag = tag; node.sortId = sort; node.nargs = args.size();
        std::copy(args.begin(), args.end(), node.args.begin());
        ir.AddNode(node);
        return node.id;
    }
    int64_t Input(int64_t sort) { return Add(BTOR2_TAG_input, sort); }
    int64_t Write(int64_t base, int64_t index, int64_t value) {
        return Add(BTOR2_TAG_write, array, {base, index, value});
    }
    int64_t Choice(int64_t cond, int64_t lhs, int64_t rhs) {
        return Add(BTOR2_TAG_ite, array, {cond, lhs, rhs});
    }
    int64_t Read(int64_t base, int64_t index) {
        return Add(BTOR2_TAG_read, data, {base, index});
    }
};

static void AddressComparison() {
    CnfFormula cnf;
    const std::vector<int> lhs{cnf.NewVar(), cnf.NewVar()};
    const std::vector<int> rhs{cnf.NewVar(), cnf.NewVar()};
    const int equal = cnf.AddressEqual(lhs, rhs);
    Check(cnf.Clauses().size() == 9, "symbolic two-bit comparison uses 4m+1 clauses");
    for (unsigned a = 0; a < 4; ++a) for (unsigned b = 0; b < 4; ++b) {
        std::vector<int> assumptions;
        AssignWord(assumptions, lhs, a); AssignWord(assumptions, rhs, b);
        const auto p = Propagate(cnf, assumptions);
        Check(!p.conflict && p.Value(equal) == (a == b), "address equality propagates exactly");
    }
}

static void WriteChain() {
    Fixture f;
    const auto root = f.Input(f.array), q = f.Input(f.address);
    const auto a = f.Input(f.address), b = f.Input(f.address);
    const auto x = f.Input(f.data), y = f.Input(f.data);
    const auto read = f.Read(f.Write(f.Write(root, a, x), b, y), q);
    const auto e = EMMEncodingTestAccess::Encode(f.ir, read, {x, y});
    Check(e.sources.size() == 3 && e.rootReads == 1, "two writes and one initial root");
    CheckExclusivity(e);
    for (unsigned source = 0; source < 2; ++source) for (unsigned value = 0; value < 16; ++value) {
        std::vector<int> assumptions{e.sources[source]};
        AssignWord(assumptions, e.bits.at(source == 0 ? y : x), value);
        const auto p = Propagate(e.cnf, assumptions);
        Check(!p.conflict, "selected write assignment is consistent");
        for (unsigned bit = 0; bit < 4; ++bit)
            Check(p.Value(e.bits.at(read)[bit]) == int((value >> bit) & 1U),
                  "selected data propagates directly to final RD");
    }
}

static void SharedSources() {
    Fixture f;
    const auto root = f.Input(f.array), q = f.Input(f.address);
    const auto a = f.Input(f.address), b = f.Input(f.address);
    const auto x = f.Input(f.data), y = f.Input(f.data);
    const auto c = f.Input(f.bit), d = f.Input(f.bit);
    const auto shared = f.Write(root, a, x), other = f.Write(root, b, y);
    const auto read = f.Read(f.Choice(d, shared, f.Choice(c, shared, other)), q);
    const auto e = EMMEncodingTestAccess::Encode(f.ir, read, {});
    Check(e.sources.size() == 3 && e.rootReads == 1,
          "shared writes and roots merge their incoming paths");
    CheckExclusivity(e);

    Fixture diamond;
    auto left = diamond.Input(diamond.array), right = diamond.Input(diamond.array);
    for (unsigned level = 0; level < 64; ++level) {
        const auto condition = diamond.Input(diamond.bit);
        const auto a = diamond.Choice(condition, left, right);
        const auto b = diamond.Choice(condition, right, left);
        left = a; right = b;
    }
    const auto result = diamond.Read(left, diamond.Input(diamond.address));
    const auto dag = EMMEncodingTestAccess::Encode(diamond.ir, result, {});
    Check(dag.sources.size() == 2 && dag.rootReads == 2,
          "an exponential number of paths still has only two root candidates");
    Check(dag.cnf.Clauses().size() < 2500, "control encoding grows with DAG size, not path count");
    CheckExclusivity(dag);
}

static void RequiredDependencies() {
    Fixture f;
    const auto root = f.Input(f.array), index = f.Input(f.address);
    const auto zero = f.Add(BTOR2_TAG_zero, f.data);
    const auto unused = f.Read(root, index);
    const auto observed = f.Read(root, f.Input(f.address));
    const auto constrained = f.Read(root, f.Input(f.address));
    f.Add(BTOR2_TAG_constraint, 0, {f.Add(BTOR2_TAG_eq, f.bit, {constrained, zero})});
    const auto nestedData = f.Read(root, f.Input(f.address));
    const auto written = f.Read(f.Write(root, index, nestedData), index);
    const auto initializer = f.Read(root, f.Input(f.address));
    const auto uniform = f.Add(BTOR2_TAG_state, f.array);
    f.Add(BTOR2_TAG_init, f.array, {uniform, initializer});
    const auto reads = EMMEncodingTestAccess::RequiredReads(f.ir, {observed, written});
    Check(!reads.count(unused), "an unobserved dead read is not encoded");
    Check(reads == std::set<int64_t>{observed, constrained, nestedData, written, initializer},
          "observations, constraints, write data and uniform initializers keep their dependencies");
}

int main() {
    try {
        AddressComparison(); WriteChain(); SharedSources(); RequiredDependencies();
        std::cout << "PASS " << checks << " paper EMM encoding/propagation checks\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
