#include "Bitblastor.h"

#include "CircuitGraph.h"

#include <boolector/boolector.h>

#include <algorithm>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace car {
namespace {

using UnaryFn = BoolectorNode *(*)(Btor *, BoolectorNode *);
using BinaryFn = BoolectorNode *(*)(Btor *,
                                    BoolectorNode *,
                                    BoolectorNode *);

const std::unordered_map<Btor2Tag, UnaryFn> kUnaryOps{
    {BTOR2_TAG_dec, boolector_dec},
    {BTOR2_TAG_inc, boolector_inc},
    {BTOR2_TAG_neg, boolector_neg},
    {BTOR2_TAG_not, boolector_not},
    {BTOR2_TAG_redand, boolector_redand},
    {BTOR2_TAG_redor, boolector_redor},
    {BTOR2_TAG_redxor, boolector_redxor},
};

const std::unordered_map<Btor2Tag, BinaryFn> kBinaryOps{
    {BTOR2_TAG_add, boolector_add},       {BTOR2_TAG_and, boolector_and},
    {BTOR2_TAG_concat, boolector_concat}, {BTOR2_TAG_eq, boolector_eq},
    {BTOR2_TAG_iff, boolector_iff},       {BTOR2_TAG_implies, boolector_implies},
    {BTOR2_TAG_mul, boolector_mul},       {BTOR2_TAG_nand, boolector_nand},
    {BTOR2_TAG_neq, boolector_ne},        {BTOR2_TAG_nor, boolector_nor},
    {BTOR2_TAG_or, boolector_or},         {BTOR2_TAG_rol, boolector_rol},
    {BTOR2_TAG_ror, boolector_ror},       {BTOR2_TAG_saddo, boolector_saddo},
    {BTOR2_TAG_sdiv, boolector_sdiv},     {BTOR2_TAG_sdivo, boolector_sdivo},
    {BTOR2_TAG_sgt, boolector_sgt},       {BTOR2_TAG_sgte, boolector_sgte},
    {BTOR2_TAG_sll, boolector_sll},       {BTOR2_TAG_slt, boolector_slt},
    {BTOR2_TAG_slte, boolector_slte},     {BTOR2_TAG_smod, boolector_smod},
    {BTOR2_TAG_smulo, boolector_smulo},   {BTOR2_TAG_sra, boolector_sra},
    {BTOR2_TAG_srem, boolector_srem},     {BTOR2_TAG_srl, boolector_srl},
    {BTOR2_TAG_ssubo, boolector_ssubo},   {BTOR2_TAG_sub, boolector_sub},
    {BTOR2_TAG_uaddo, boolector_uaddo},   {BTOR2_TAG_udiv, boolector_udiv},
    {BTOR2_TAG_ugt, boolector_ugt},       {BTOR2_TAG_ugte, boolector_ugte},
    {BTOR2_TAG_ult, boolector_ult},       {BTOR2_TAG_ulte, boolector_ulte},
    {BTOR2_TAG_umulo, boolector_umulo},   {BTOR2_TAG_urem, boolector_urem},
    {BTOR2_TAG_usubo, boolector_usubo},   {BTOR2_TAG_xnor, boolector_xnor},
    {BTOR2_TAG_xor, boolector_xor},
};

struct AigGateCollector {
    std::vector<Bitblastor::AigGate> gates;
    std::unordered_set<uint64_t> visited;
};

void CollectAigGate(void *state,
                    bool isPost,
                    uint64_t node,
                    const char *,
                    uint64_t child0,
                    uint64_t child1) {
    if (!isPost || !child0) return;
    auto *collector = static_cast<AigGateCollector *>(state);
    const uint64_t normalized = node & ~UINT64_C(1);
    if (!collector->visited.insert(normalized).second) return;
    collector->gates.push_back({normalized, child0, child1});
}

} // namespace

class Bitblastor::Impl {
  public:
    explicit Impl(const Btor2IR &source)
        : ir(source),
          btor(boolector_new()),
          aigManager(boolector_aig_new(btor)) {}

    ~Impl() {
        boolector_aig_delete(aigManager);
        boolector_release_all(btor);
        boolector_delete(btor);
    }

    const Btor2IR &ir;
    Btor *btor;
    BoolectorAIGMgr *aigManager;
    std::unordered_map<int64_t, BoolectorSort> sorts;
    AigGateCollector gateCollector;
};

class Bitblastor::ScalarContext::Impl {
  public:
    Impl(Bitblastor &owner,
         const Btor2IR &source,
         LeafResolver resolver)
        : bitblastor(owner),
          ir(source),
          leafResolver(std::move(resolver)) {}

    BoolectorNode *Lower(int64_t signedId) {
        auto cached = values.find(signedId);
        if (cached != values.end()) return cached->second;

        Btor *btor = bitblastor.BtorInstance();
        if (signedId < 0) {
            BoolectorNode *result = boolector_not(btor, Lower(-signedId));
            values.emplace(signedId, result);
            return result;
        }

        const Btor2IRNode &node = ir.Node(signedId);
        if (!node.sortId ||
            ir.Sort(node.sortId).tag != BTOR2_TAG_SORT_bitvec) {
            throw std::runtime_error(
                "scalar bitblasting reached a non-bit-vector node");
        }

        BoolectorNode *result = nullptr;
        auto arg = [&](size_t index) { return Lower(node.args[index]); };
        switch (node.tag) {
        case BTOR2_TAG_input:
        case BTOR2_TAG_state:
        case BTOR2_TAG_read: result = leafResolver(node); break;
        case BTOR2_TAG_const:
            result = boolector_const(btor, node.constant.c_str());
            break;
        case BTOR2_TAG_constd:
            result = boolector_constd(
                btor, bitblastor.Sort(node.sortId), node.constant.c_str());
            break;
        case BTOR2_TAG_consth:
            result = boolector_consth(
                btor, bitblastor.Sort(node.sortId), node.constant.c_str());
            break;
        case BTOR2_TAG_zero:
            result = boolector_zero(btor, bitblastor.Sort(node.sortId));
            break;
        case BTOR2_TAG_one:
            result = boolector_one(btor, bitblastor.Sort(node.sortId));
            break;
        case BTOR2_TAG_ones:
            result = boolector_ones(btor, bitblastor.Sort(node.sortId));
            break;
        case BTOR2_TAG_slice:
            result = boolector_slice(
                btor, arg(0), node.args[1], node.args[2]);
            break;
        case BTOR2_TAG_uext:
            result = boolector_uext(btor, arg(0), node.args[1]);
            break;
        case BTOR2_TAG_sext:
            result = boolector_sext(btor, arg(0), node.args[1]);
            break;
        case BTOR2_TAG_ite:
            result = boolector_cond(btor, arg(0), arg(1), arg(2));
            break;
        default:
            if (node.nargs == 1) {
                auto operation = kUnaryOps.find(node.tag);
                if (operation != kUnaryOps.end())
                    result = operation->second(btor, arg(0));
            } else if (node.nargs == 2) {
                auto operation = kBinaryOps.find(node.tag);
                if (operation != kBinaryOps.end())
                    result = operation->second(btor, arg(0), arg(1));
            }
            break;
        }
        if (!result) {
            throw std::runtime_error(
                "unsupported scalar word-level node " +
                std::to_string(node.id));
        }
        values.emplace(signedId, result);
        return result;
    }

    Bitblastor &bitblastor;
    const Btor2IR &ir;
    LeafResolver leafResolver;
    std::unordered_map<int64_t, BoolectorNode *> values;
};

Bitblastor::Bitblastor(const Btor2IR &ir)
    : m_impl(std::make_unique<Impl>(ir)) {}

Bitblastor::~Bitblastor() = default;

Btor *Bitblastor::BtorInstance() const { return m_impl->btor; }

BoolectorSort Bitblastor::Sort(int64_t sortId) {
    auto found = m_impl->sorts.find(sortId);
    if (found != m_impl->sorts.end()) return found->second;
    const Btor2IRSort &sort = m_impl->ir.Sort(sortId);
    if (sort.tag != BTOR2_TAG_SORT_bitvec) {
        throw std::runtime_error(
            "scalar bitblasting encountered a non-bit-vector sort");
    }
    BoolectorSort result =
        boolector_bitvec_sort(m_impl->btor, sort.width);
    m_impl->sorts.emplace(sortId, result);
    return result;
}

BoolectorNode *Bitblastor::Variable(int64_t sortId,
                                      const char *symbol) {
    return boolector_var(m_impl->btor, Sort(sortId), symbol);
}

std::unique_ptr<Bitblastor::ScalarContext>
Bitblastor::CreateScalarContext(LeafResolver leafResolver) {
    return std::unique_ptr<ScalarContext>(
        new ScalarContext(*this, m_impl->ir, std::move(leafResolver)));
}

std::vector<uint64_t> Bitblastor::Bitblast(BoolectorNode *node) {
    boolector_aig_bitblast(m_impl->aigManager, node);
    boolector_aig_visit(m_impl->aigManager,
                       node,
                       CollectAigGate,
                       &m_impl->gateCollector);
    const size_t width = boolector_get_width(m_impl->btor, node);
    uint64_t *raw = boolector_aig_get_bits(m_impl->aigManager, node);
    std::vector<uint64_t> result(width);
    for (size_t bit = 0; bit < width; ++bit)
        result[bit] = raw[width - bit - 1];
    boolector_aig_free_bits(m_impl->aigManager, raw, width);
    for (auto lit : result)
        if (lit > std::numeric_limits<unsigned>::max())
            throw std::overflow_error("bitblasted literal exceeds AIGER capacity");
    return result;
}

const std::vector<Bitblastor::AigGate> &Bitblastor::Gates() const {
    return m_impl->gateCollector.gates;
}

const char *Bitblastor::Symbol(uint64_t literal) const {
    return boolector_aig_get_symbol(m_impl->aigManager, literal);
}

Bitblastor::ScalarContext::ScalarContext(
    Bitblastor &bitblastor,
    const Btor2IR &ir,
    LeafResolver leafResolver)
    : m_impl(std::make_unique<Impl>(bitblastor,
                                    ir,
                                    std::move(leafResolver))) {}

Bitblastor::ScalarContext::~ScalarContext() = default;

BoolectorNode *Bitblastor::ScalarContext::Lower(int64_t signedId) {
    return m_impl->Lower(signedId);
}

namespace {

class BoolectorModel {
  public:
    explicit BoolectorModel(const Btor2IR &ir) : bitblastor(ir) {}

    Bitblastor bitblastor;
    std::vector<BoolectorNode *> inputs;
    std::vector<std::pair<int64_t, BoolectorNode *>> states;
    std::unordered_map<BoolectorNode *, int64_t> portIds;
    std::unordered_map<int64_t, BoolectorNode *> init;
    std::unordered_map<int64_t, BoolectorNode *> next;
    BoolectorNode *bad{nullptr};
    std::vector<BoolectorNode *> constraints;
    std::unordered_map<int64_t, BoolectorNode *> variables;
};

class Lowering {
  public:
    explicit Lowering(const Btor2IR &ir)
        : m_ir(ir),
          m_model(ir) {
        if (m_ir.HasArrays()) {
            throw std::runtime_error(
                "standard word-level bitblasting requires array-free IR");
        }
        // Lower the optimized IR in dependency order into a Boolector transition system.
        CreateVariables();
        m_scalar = m_model.bitblastor.CreateScalarContext(
            [this](const Btor2IRNode &node) {
                auto variable = m_model.variables.find(node.id);
                if (variable == m_model.variables.end()) {
                    throw std::runtime_error(
                        "array read reached array-free bitblasting");
                }
                return variable->second;
            });
        BuildExpressions();
        BuildTransitionSystem();
    }

    BoolectorModel &Model() { return m_model; }

  private:
    void CreateVariables() {
        // Inputs and states are the only primary Boolector variables.
        for (const Btor2IRNode &node : m_ir.Nodes()) {
            if (node.tag != BTOR2_TAG_input && node.tag != BTOR2_TAG_state)
                continue;
            const char *symbol =
                node.symbol.empty() ? nullptr : node.symbol.c_str();
            BoolectorNode *var =
                m_model.bitblastor.Variable(node.sortId, symbol);
            if (!m_model.variables.emplace(node.id, var).second)
                throw std::runtime_error("duplicate word-level node id");
            m_model.portIds.emplace(var, node.id);
            if (node.tag == BTOR2_TAG_input)
                m_model.inputs.push_back(var);
            else
                m_model.states.emplace_back(node.id, var);
        }
    }

    void BuildExpressions() {
        // Force construction of all combinational nodes before transition metadata.
        for (const Btor2IRNode &node : m_ir.Nodes()) {
            switch (node.tag) {
            case BTOR2_TAG_input:
            case BTOR2_TAG_state:
            case BTOR2_TAG_init:
            case BTOR2_TAG_next:
            case BTOR2_TAG_bad:
            case BTOR2_TAG_constraint:
            case BTOR2_TAG_output:
            case BTOR2_TAG_fair:
            case BTOR2_TAG_justice:
                continue;
            default: m_scalar->Lower(node.id); break;
            }
        }
    }

    void BuildTransitionSystem() {
        // Attach init/next functions, bad properties, and constraints to variables.
        for (const Btor2IRNode &node : m_ir.Nodes()) {
            switch (node.tag) {
            case BTOR2_TAG_init:
                m_model.init[node.args[0]] = m_scalar->Lower(node.args[1]);
                break;
            case BTOR2_TAG_next:
                m_model.next[node.args[0]] = m_scalar->Lower(node.args[1]);
                break;
            case BTOR2_TAG_bad:
                m_model.bad = m_scalar->Lower(node.args[0]);
                break;
            case BTOR2_TAG_constraint:
                m_model.constraints.push_back(m_scalar->Lower(node.args[0]));
                break;
            default: break;
            }
        }
    }

    const Btor2IR &m_ir;
    BoolectorModel m_model;
    std::unique_ptr<Bitblastor::ScalarContext> m_scalar;
};

struct PendingTraceSpan {
    int64_t nodeId;
    uint32_t firstInterfaceIndex{0};
    uint32_t width{0};
};

void RecordTraceSpan(
    BoolectorNode *node,
    uint32_t firstInterfaceIndex,
    uint32_t width,
    const std::unordered_map<BoolectorNode *, int64_t> &portIds,
    std::vector<PendingTraceSpan> &spans) {
    spans.push_back({portIds.at(node), firstInterfaceIndex, width});
}

void AddInput(
    Bitblastor &bitblastor,
    aiger *aig,
    BoolectorNode *input,
    std::vector<PendingTraceSpan> &inputSpans,
    const std::unordered_map<BoolectorNode *, int64_t> &portIds) {
    // Emit each word-level input contiguously from logical LSB to MSB.
    const size_t width =
        boolector_get_width(bitblastor.BtorInstance(), input);
    const uint32_t firstInput = aig->num_inputs;
    std::vector<uint64_t> bits = bitblastor.Bitblast(input);
    for (size_t bit = 0; bit < width; ++bit) {
        aiger_add_input(aig,
                        bits[bit],
                        bitblastor.Symbol(bits[bit])
                            ? bitblastor.Symbol(bits[bit])
                            : "");
    }
    RecordTraceSpan(input,
                    firstInput,
                    static_cast<uint32_t>(width),
                    portIds,
                    inputSpans);
}

std::vector<WordSpan>
FinalizeTraceSpans(const aiger_symbol *symbols,
                   uint32_t symbolCount,
                   const std::vector<PendingTraceSpan> &pending) {
    // Resolve interface offsets after AIGER reencoding and verify contiguity.
    std::vector<WordSpan> result;
    result.reserve(pending.size());
    for (const PendingTraceSpan &span : pending) {
        if (!span.width ||
            uint64_t(span.firstInterfaceIndex) + span.width > symbolCount) {
            throw std::runtime_error("invalid AIGER trace span");
        }
        const uint32_t firstVar =
            symbols[span.firstInterfaceIndex].lit / 2;
        for (uint32_t bit = 0; bit < span.width; ++bit) {
            const uint32_t var =
                symbols[span.firstInterfaceIndex + bit].lit / 2;
            if (var != firstVar + bit) {
                throw std::runtime_error(
                    "AIGER trace span is not contiguous in LSB-first order");
            }
        }
        result.push_back({span.nodeId, firstVar, span.width});
    }
    return result;
}

unsigned FreshLiteral(const aiger *aig) {
    if (aig->maxvar >= std::numeric_limits<unsigned>::max() / 2)
        throw std::overflow_error("AIGER variable space exhausted");
    return (aig->maxvar + 1) * 2;
}

unsigned MakeAnd(aiger *aig, unsigned lhs, unsigned rhs) {
    unsigned result = FreshLiteral(aig);
    aiger_add_and(aig, result, lhs, rhs);
    return result;
}

unsigned MakeEq(aiger *aig, unsigned lhs, unsigned rhs) {
    unsigned bothTrue = MakeAnd(aig, lhs, rhs);
    unsigned bothFalse = MakeAnd(aig, aiger_not(lhs), aiger_not(rhs));
    return aiger_not(
        MakeAnd(aig, aiger_not(bothTrue), aiger_not(bothFalse)));
}

std::shared_ptr<aiger> Bitblast(BoolectorModel &model,
                               WordLayout &traceMap, int64_t firstState) {
    // Bitblast the complete Boolector transition system into one in-memory AIGER.
    std::shared_ptr<aiger> result(aiger_init(), AigerDeleter);
    aiger *aig = result.get();
    Bitblastor &bitblastor = model.bitblastor;
    Btor *btor = bitblastor.BtorInstance();
    std::vector<std::pair<uint64_t, uint64_t>> symbolicInits;
    std::vector<PendingTraceSpan> inputSpans;
    std::vector<PendingTraceSpan> latchSpans;
    unsigned initialStep = 0;

    // Emit primary input bits before latches to establish stable CNF variable order.
    for (BoolectorNode *input : model.inputs) {
        AddInput(bitblastor,
                 aig,
                 input,
                 inputSpans,
                 model.portIds);
    }
    // Emit state bits as latches, or as inputs when no next function is defined.
    for (const auto &[id, state] : model.states) {
        (void)id;
        bitblastor.Bitblast(state);
    }
    for (const auto &[id, init] : model.init) {
        (void)id;
        bitblastor.Bitblast(init);
    }
    for (const auto &[id, next] : model.next) {
        (void)id;
        bitblastor.Bitblast(next);
    }

    for (const auto &[id, state] : model.states) {
        BoolectorNode *next =
            model.next.count(id) ? model.next.at(id) : nullptr;
        BoolectorNode *init =
            model.init.count(id) ? model.init.at(id) : nullptr;
        const size_t width = boolector_get_width(btor, state);
        std::vector<uint64_t> stateBits = bitblastor.Bitblast(state);
        std::vector<uint64_t> nextBits =
            next ? bitblastor.Bitblast(next) : std::vector<uint64_t>{};
        std::vector<uint64_t> initBits =
            init ? bitblastor.Bitblast(init) : std::vector<uint64_t>{};
        const uint32_t firstInput = aig->num_inputs;
        const uint32_t firstLatch = aig->num_latches;
        if (id == firstState) {
            if (width != 1 || !init || !next || initBits.front() != 1 || nextBits.front() != 0)
                throw std::runtime_error("invalid shared initial-step state");
            initialStep = stateBits.front();
        }
        for (size_t bit = 0; bit < width; ++bit) {
            const char *name = bitblastor.Symbol(stateBits[bit]);
            if (nextBits.empty()) {
                aiger_add_input(aig, stateBits[bit], name ? name : "");
                // A state without next is a per-step nondeterministic input;
                // its optional init still constrains the initial step.
                if (!initBits.empty())
                    symbolicInits.emplace_back(stateBits[bit], initBits[bit]);
                continue;
            }
            aiger_add_latch(aig,
                            stateBits[bit],
                            nextBits[bit],
                            name ? name : "");
            if (initBits.empty() ||
                initBits[bit] == 0 || initBits[bit] == 1) {
                aiger_add_reset(
                    aig,
                    stateBits[bit],
                    initBits.empty() ? stateBits[bit] : initBits[bit]);
            } else {
                aiger_add_reset(aig, stateBits[bit], stateBits[bit]);
                symbolicInits.emplace_back(stateBits[bit], initBits[bit]);
            }
        }
        RecordTraceSpan(state,
                        next ? firstLatch : firstInput,
                        static_cast<uint32_t>(width),
                        model.portIds,
                        next ? latchSpans : inputSpans);
    }

    // Properties and constraints are single-bit Boolector expressions.
    for (BoolectorNode *constraint : model.constraints) {
        std::vector<uint64_t> bits = bitblastor.Bitblast(constraint);
        aiger_add_constraint(aig, bits.front(), "");
    }
    std::vector<uint64_t> badBits = bitblastor.Bitblast(model.bad);
    aiger_add_bad(aig, badBits.front(), "");

    // Materialize Boolector's shared AIG before allocating local reset gates.
    for (const Bitblastor::AigGate &gate : bitblastor.Gates()) {
        if (std::max({gate.node, gate.child0, gate.child1}) > std::numeric_limits<unsigned>::max())
            throw std::overflow_error("bitblasted gate exceeds AIGER capacity");
        aiger_add_and(aig, gate.node, gate.child0, gate.child1);
    }

    // Encode symbolic resets as constraints active only in the initial step.
    if (firstState && !initialStep) throw std::runtime_error("missing shared initial-step state");
    if (!symbolicInits.empty()) {
        if (!initialStep) {
            initialStep = FreshLiteral(aig);
            aiger_add_latch(aig, initialStep, 0, "btor2.initial_step");
            aiger_add_reset(aig, initialStep, 1);
        }
        for (const auto &[stateBit, initBit] : symbolicInits) {
            unsigned equal = MakeEq(aig, stateBit, initBit);
            unsigned constraint =
                aiger_not(MakeAnd(aig, initialStep, aiger_not(equal)));
            aiger_add_constraint(aig, constraint, "");
        }
    }

    if (const char *error = aiger_check(aig)) {
        throw std::runtime_error(std::string("generated AIG is invalid: ") +
                                 error);
    }
    if (!aiger_is_reencoded(aig)) aiger_reencode(aig);

    // Store one final AIGER range for each word-level input/state node.
    traceMap.inputSpans = FinalizeTraceSpans(
        aig->inputs, aig->num_inputs, inputSpans);
    traceMap.latchSpans = FinalizeTraceSpans(
        aig->latches, aig->num_latches, latchSpans);
    return result;
}

} // namespace

std::shared_ptr<aiger> GenerateWLAig(const Btor2IR &ir,
                                   WordLayout &traceMap, int64_t firstState) {
    Lowering lowering(ir);
    return Bitblast(lowering.Model(), traceMap, firstState);
}

namespace {

std::unordered_map<Var, bool> CubeValues(const Cube &cube) {
    std::unordered_map<Var, bool> values;
    for (Lit literal : cube) {
        const bool value = !Sign(literal);
        auto [it, inserted] = values.emplace(VarOf(literal), value);
        if (!inserted && it->second != value)
            throw std::runtime_error(
                "checker trace contains contradictory literals");
    }
    return values;
}

template<class WordValues>
void DecodeWordStep(const std::pair<Cube, Cube> &bitStep,
                      const WordLayout &traceMap,
                      WordValues wordValues,
                      bool loadLatches) {
    const auto inputValues = CubeValues(bitStep.first);
    const auto latchValues = CubeValues(bitStep.second);

    auto decode = [&](const std::vector<WordSpan> &spans,
                      const auto &bitValues) {
        for (const WordSpan &span : spans) {
            if (!span.width)
                throw std::runtime_error("empty word-level port span");
            BitVector value = BitVector::Zero(span.width);
            for (uint32_t bit = 0; bit < span.width; ++bit) {
                auto found = bitValues.find(span.firstAigVar + bit);
                if (found == bitValues.end())
                    throw std::runtime_error("decoder requires complete port bits");
                value.SetBit(bit, found->second);
            }
            if (!wordValues(span.nodeId).emplace(span.nodeId, std::move(value)).second)
                throw std::runtime_error("duplicate word-level port span");
        }
    };

    decode(traceMap.inputSpans, inputValues);
    if (loadLatches) decode(traceMap.latchSpans, latchValues);
}

} // namespace

WLTrace RecoverWLCheckerChoices(
    const Btor2IR &ir, const aiger &aig,
    const std::unordered_map<Var, Lit> &equivalences, Var trueId,
    const WordLayout &layout,
    const std::vector<std::pair<Cube, Cube>> &partial, bool validateAig) {
    if (partial.empty())
        throw std::runtime_error("checker returned an empty bit-level trace");
    if (validateAig && (aig.num_bad != 1 || aig.num_justice || aig.num_fairness ||
                       !aiger_is_reencoded(&aig)))
        throw std::runtime_error("AIG trace validation requires a reencoded safety AIG");
    std::unordered_map<Var, unsigned> latches;
    std::unordered_set<Var> inputs, gates;
    Var maxChoiceVar = 0;
    for (unsigned i = 0; i < aig.num_inputs; ++i) {
        const Var var = aig.inputs[i].lit / 2;
        inputs.insert(var);
        maxChoiceVar = std::max(maxChoiceVar, var);
    }
    for (unsigned i = 0; i < aig.num_latches; ++i) {
        const Var var = aig.latches[i].lit / 2;
        latches.emplace(var, i);
        maxChoiceVar = std::max(maxChoiceVar, var);
    }
    if (validateAig)
        for (unsigned i = 0; i < aig.num_ands; ++i) gates.insert(aig.ands[i].lhs / 2);
    // GenerateWLAig validates the layout at construction. Recovery needs only
    // primary port storage; allocate gate values and next-state storage for replay.
    std::vector<bool> values((validateAig ? aig.maxvar : maxChoiceVar) + 1);
    std::vector<bool> next(validateAig ? aig.num_latches : 0);
    auto value = [&](unsigned lit) {
        if (lit / 2 > aig.maxvar) throw std::runtime_error("invalid AIG literal");
        return bool(values[lit / 2]) != bool(lit & 1);
    };
    WLTrace result;
    result.steps.resize(partial.size());
    for (size_t time = 0; time < partial.size(); ++time) {
        try {
            std::unordered_map<Var, bool> pins;
            auto collect = [&](const Cube &cube, bool inputCube) {
                for (Lit literal : cube) {
                    const Var var = VarOf(literal);
                    const bool val = !Sign(literal);
                    if (var == trueId) {
                        if (!val) throw std::runtime_error("checker trace contradicts CNF true");
                        continue;
                    }
                    if (!var) {
                        // AIG/car constant true is literal 1, hence !Sign == false.
                        if (val) throw std::runtime_error("checker trace contains false");
                        continue;
                    }
                    if (inputCube) {
                        if (!inputs.count(var))
                            throw std::runtime_error("checker trace variable is outside the original AIG interface");
                    } else if (!latches.count(var)) {
                        if (!validateAig) continue;
                        if (!gates.count(var))
                            throw std::runtime_error("checker trace variable is outside the original AIG interface");
                    }
                    auto [it, added] = pins.emplace(var, val);
                    if (!added && it->second != val) throw std::runtime_error("contradictory checker trace pins");
                }
            };
            collect(partial[time].first, true);
            if (validateAig || !time) collect(partial[time].second, false);
            // Only primary choices may be filled arbitrarily. No successor or
            // gate value is taken from a sparse cube as an independent choice.
            for (auto var : inputs) {
                auto pin = pins.find(var);
                values[var] = pin != pins.end() && pin->second;
            }
            if (!time) {
                std::unordered_set<Var> active, done;
                std::function<bool(Var)> initial = [&](Var var) -> bool {
                    if (done.count(var)) return values[var];
                    if (!active.insert(var).second) throw std::runtime_error("cyclic initial equivalence");
                    auto latch = latches.find(var);
                    if (latch == latches.end()) throw std::runtime_error("initial equivalence is not a latch");
                    const auto reset = aig.latches[latch->second].reset;
                    bool bit = false;
                    if (reset <= 1) bit = reset == 1;
                    else if (reset != 2 * var) throw std::runtime_error("unsupported AIG reset");
                    else if (auto pin = pins.find(var); pin != pins.end()) bit = pin->second;
                    else if (auto eq = equivalences.find(var); eq != equivalences.end()) {
                        const Lit rep = eq->second;
                        bit = IsConst(rep) ? IsConstTrue(rep) : initial(VarOf(rep)) != Sign(rep);
                    }
                    values[var] = bit;
                    active.erase(var); done.insert(var);
                    return bit;
                };
                for (const auto &[var, index] : latches) initial(var);
            } else if (validateAig) {
                for (const auto &[var, index] : latches) values[var] = next[index];
            }
            // The original reencoded AIG is topologically ordered, so this
            // replay uses linear work and no recursive gate traversal or SAT.
            if (validateAig) {
                for (unsigned i = 0; i < aig.num_ands; ++i) {
                    const auto &g = aig.ands[i];
                    values[g.lhs / 2] = value(g.rhs0) && value(g.rhs1);
                }
                for (const auto &[var, pin] : pins)
                    if (bool(values[var]) != pin)
                        throw std::runtime_error("checker pin disagrees with simulated AIG variable " + std::to_string(var));
                for (unsigned i = 0; i < aig.num_constraints; ++i)
                    if (!value(aig.constraints[i].lit)) throw std::runtime_error("recovered choices violate an AIG constraint");
                if (time + 1 == partial.size() && !value(aig.bad[0].lit))
                    throw std::runtime_error("recovered choices do not reach final AIG bad");
            }
            std::pair<Cube, Cube> ports;
            for (auto var : inputs) ports.first.push_back(MkLit(var, !values[var]));
            if (!time)
                for (const auto &[var, index] : latches) ports.second.push_back(MkLit(var, !values[var]));
            DecodeWordStep(ports, layout, [&](int64_t word) -> auto & {
                const auto &node = ir.Node(word);
                if (ir.Sort(node.sortId).tag != BTOR2_TAG_SORT_bitvec)
                    throw std::runtime_error("decoded execution choice is not a bit-vector");
                if (node.tag == BTOR2_TAG_input) return result.steps[time].inputValues;
                if (node.tag == BTOR2_TAG_state) return result.steps[time].stateValues;
                throw std::runtime_error("decoded execution choice is not an input or state");
            }, !time);
            if (validateAig && time + 1 < partial.size())
                for (unsigned i = 0; i < aig.num_latches; ++i) next[i] = value(aig.latches[i].next);
        } catch (const std::exception &error) {
            throw std::runtime_error("checker trace recovery at frame " + std::to_string(time) + ": " + error.what());
        }
    }
    return result;
}

} // namespace car
