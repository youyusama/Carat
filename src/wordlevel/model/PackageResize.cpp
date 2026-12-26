#include "PackageResize.h"
#include "BitVector.h"

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iterator>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace car {
namespace {

bool IsConstant(Btor2Tag tag) {
    return tag == BTOR2_TAG_const || tag == BTOR2_TAG_constd ||
           tag == BTOR2_TAG_consth || tag == BTOR2_TAG_zero ||
           tag == BTOR2_TAG_one || tag == BTOR2_TAG_ones;
}

bool IsValueNode(Btor2Tag tag) {
    return tag != BTOR2_TAG_bad && tag != BTOR2_TAG_constraint &&
           tag != BTOR2_TAG_init && tag != BTOR2_TAG_next &&
           tag != BTOR2_TAG_output && tag != BTOR2_TAG_fair &&
           tag != BTOR2_TAG_justice;
}

bool IsUnaryFixedWidth(Btor2Tag tag) {
    switch (tag) {
    case BTOR2_TAG_dec:
    case BTOR2_TAG_inc:
    case BTOR2_TAG_neg:
    case BTOR2_TAG_not:
    case BTOR2_TAG_redand:
    case BTOR2_TAG_redor:
    case BTOR2_TAG_redxor: return true;
    default: return false;
    }
}

bool IsBinaryFixedWidth(Btor2Tag tag) {
    switch (tag) {
    case BTOR2_TAG_add:
    case BTOR2_TAG_and:
    case BTOR2_TAG_iff:
    case BTOR2_TAG_implies:
    case BTOR2_TAG_mul:
    case BTOR2_TAG_nand:
    case BTOR2_TAG_nor:
    case BTOR2_TAG_or:
    case BTOR2_TAG_rol:
    case BTOR2_TAG_ror:
    case BTOR2_TAG_saddo:
    case BTOR2_TAG_sdiv:
    case BTOR2_TAG_sdivo:
    case BTOR2_TAG_sgt:
    case BTOR2_TAG_sgte:
    case BTOR2_TAG_sll:
    case BTOR2_TAG_slt:
    case BTOR2_TAG_slte:
    case BTOR2_TAG_smod:
    case BTOR2_TAG_smulo:
    case BTOR2_TAG_sra:
    case BTOR2_TAG_srem:
    case BTOR2_TAG_srl:
    case BTOR2_TAG_ssubo:
    case BTOR2_TAG_sub:
    case BTOR2_TAG_uaddo:
    case BTOR2_TAG_udiv:
    case BTOR2_TAG_ugt:
    case BTOR2_TAG_ugte:
    case BTOR2_TAG_ult:
    case BTOR2_TAG_ulte:
    case BTOR2_TAG_umulo:
    case BTOR2_TAG_urem:
    case BTOR2_TAG_usubo:
    case BTOR2_TAG_xnor:
    case BTOR2_TAG_xor: return true;
    default: return false;
    }
}

bool IsUnsignedOrder(Btor2Tag tag) {
    return tag == BTOR2_TAG_ult || tag == BTOR2_TAG_ulte ||
           tag == BTOR2_TAG_ugt || tag == BTOR2_TAG_ugte;
}

uint32_t DataOperandCount(Btor2Tag tag) {
    switch (tag) {
    case BTOR2_TAG_const:
    case BTOR2_TAG_constd:
    case BTOR2_TAG_consth:
    case BTOR2_TAG_zero:
    case BTOR2_TAG_one:
    case BTOR2_TAG_ones:
    case BTOR2_TAG_input:
    case BTOR2_TAG_state: return 0;
    case BTOR2_TAG_slice:
    case BTOR2_TAG_uext:
    case BTOR2_TAG_sext:
    case BTOR2_TAG_bad:
    case BTOR2_TAG_constraint:
    case BTOR2_TAG_output:
    case BTOR2_TAG_fair: return 1;
    case BTOR2_TAG_ite: return 3;
    case BTOR2_TAG_init:
    case BTOR2_TAG_next: return 2;
    case BTOR2_TAG_justice:
        throw std::runtime_error(
            "word-level resizing does not support justice metadata");
    default: return IsUnaryFixedWidth(tag) ? 1 : 2;
    }
}

uint32_t CeilLog2(uint64_t value) {
    uint32_t result = 0;
    uint64_t capacity = 1;
    while (capacity < value) {
        if (capacity > std::numeric_limits<uint64_t>::max() / 2)
            return 64;
        capacity <<= 1;
        ++result;
    }
    return std::max<uint32_t>(1, result);
}

std::vector<bool> ConstantBits(const Btor2IR &ir,
                               const Btor2IRNode &node) {
    const uint32_t width = ir.Sort(node.sortId).width;
    BitVector value = BitVector::Zero(width);
    if (node.tag == BTOR2_TAG_one) {
        value = BitVector::One(width);
    } else if (node.tag == BTOR2_TAG_ones) {
        value = BitVector::Ones(width);
    } else if (node.tag == BTOR2_TAG_const) {
        value = BitVector::FromBinary(width, node.constant);
    } else if (node.tag == BTOR2_TAG_consth) {
        value = BitVector::FromHex(width, node.constant);
    } else if (node.tag == BTOR2_TAG_constd) {
        value = BitVector::FromDecimal(width, node.constant);
    }
    std::vector<bool> bits(width);
    for (uint32_t bit = 0; bit < width; ++bit)
        bits[bit] = value.GetBit(bit);
    return bits;
}

// Normalize operand uses before package analysis: explicit inversions replace
// negative references, and every multi-bit constant use gets a private node.
Btor2IR NormalizeForPackageAnalysis(const Btor2IR &input) {
    Btor2IR output;
    output.CopySortsFrom(input);
    output.ReserveNodes(input.Nodes().size());
    for (const Btor2IRNode &node : input.Nodes()) {
        Btor2IRNode copy = node;
        const uint32_t operands = DataOperandCount(node.tag);
        for (uint32_t i = 0; i < operands; ++i) {
            const int64_t signedArg = copy.args[i];
            const Btor2IRNode &argument = input.Node(signedArg);
            int64_t argumentId = std::abs(signedArg);
            if (IsConstant(argument.tag) &&
                input.Sort(argument.sortId).width > 1) {
                Btor2IRNode proxy = argument;
                proxy.id = output.FreshId();
                proxy.symbol.clear();
                output.AddNode(proxy);
                argumentId = proxy.id;
            }
            // Turn BTOR2's signed-ID inversion into an ordinary bitwise node.
            if (signedArg < 0) {
                Btor2IRNode inversion;
                inversion.id = output.FreshId();
                inversion.tag = BTOR2_TAG_not;
                inversion.sortId = argument.sortId;
                inversion.nargs = 1;
                inversion.args[0] = argumentId;
                output.AddNode(inversion);
                argumentId = inversion.id;
            }
            copy.args[i] = argumentId;
        }
        output.AddNode(std::move(copy));
    }
    output.SetHasArrays(false);
    // All later package passes may assume an array-free IR with positive data
    // references and no shared multi-bit constant operand nodes.
    return output;
}

struct SegmentView {
    uint32_t lo{0};
    uint32_t hi{0};
    size_t classId{0};
};

class SegmentAnalyzer {
  public:
    static constexpr size_t kInvalidMember =
        std::numeric_limits<size_t>::max();

    struct ConcatPart {
        int64_t id;
        uint32_t offset;
    };

    explicit SegmentAnalyzer(const Btor2IR &ir) : m_ir(ir) {
        m_segments.reserve(ir.Nodes().size());
        m_classes.reserve(ir.Nodes().size());
        m_memberRecords.reserve(ir.Nodes().size());
        // Concatenation is just wiring. Materializing every prefix of a
        // long chain would create quadratically many segments and pieces.
        for (const auto &node : ir.Nodes()) {
            if (node.tag == BTOR2_TAG_concat) continue;
            for (uint32_t i = 0; i < DataOperandCount(node.tag); ++i) {
                const auto &arg = ir.Node(node.args[i]);
                if (arg.tag == BTOR2_TAG_concat) m_concats.try_emplace(arg.id);
            }
        }
    }

    bool NeedsSegments(const Btor2IRNode &node) const {
        return node.sortId && IsValueNode(node.tag) &&
               (node.tag != BTOR2_TAG_concat || m_concats.count(node.id));
    }

    const std::vector<ConcatPart> &ConcatParts(int64_t id) const {
        return m_concats.at(id);
    }

    void Run() {
        // Btor2IR preserves the source/generator topological insertion order.
        for (const Btor2IRNode &node : m_ir.Nodes()) {
            if (!NeedsSegments(node)) continue;
            if (node.tag != BTOR2_TAG_slice && node.tag != BTOR2_TAG_concat)
                RegisterNode(node.id, m_ir.Sort(node.sortId).width);
            ProcessNode(node);
        }

        // Sequential boundaries use exactly the same segmentation and package encoding.
        for (const Btor2IRNode &node : m_ir.Nodes()) {
            if (node.tag != BTOR2_TAG_init && node.tag != BTOR2_TAG_next)
                continue;
            UnionNodes(node.args[0], node.args[1]);
            if (node.tag == BTOR2_TAG_next)
                m_next[node.args[0]] = node.args[1];
            else
                m_init[node.args[0]] = node.args[1];
        }

        // Freeze the class IDs and count variables for package sizing.
        FinalizeClasses();
    }

    const std::map<uint32_t, SegmentView> &Ranges(int64_t id) const {
        return m_segments.at(id);
    }

    struct Member {
        int64_t nodeId{0};
        uint32_t lo{0};
    };

    struct Class {
        bool active{true};
        bool fixedWidth{false};
        size_t parent{0};
        size_t memberCount{0};
        uint32_t width{0};
        size_t memberHead{kInvalidMember};
        size_t memberTail{kInvalidMember};
        size_t variables{0};
    };

    const std::vector<Class> &Classes() const { return m_classes; }
    bool IsFixedWidth(const SegmentView &segment) const {
        return m_classes.at(segment.classId).fixedWidth;
    }
    const std::vector<std::pair<int64_t, int64_t>> &Comparisons() const {
        return m_comparisons;
    }
    const std::unordered_map<int64_t, int64_t> &Next() const { return m_next; }
    const std::unordered_map<int64_t, int64_t> &Init() const { return m_init; }

  private:
    struct MemberRecord {
        Member member;
        size_t next{kInvalidMember};
    };

    size_t NewClass(uint32_t width) {
        const size_t id = m_classes.size();
        Class cls;
        cls.parent = id;
        cls.width = width;
        m_classes.push_back(std::move(cls));
        return id;
    }

    size_t NewMember(Member member) {
        const size_t id = m_memberRecords.size();
        m_memberRecords.push_back({member, kInvalidMember});
        return id;
    }

    void AppendMember(size_t classId, size_t memberId) {
        Class &cls = m_classes.at(classId);
        if (cls.memberTail == kInvalidMember) {
            cls.memberHead = memberId;
        } else {
            m_memberRecords.at(cls.memberTail).next = memberId;
        }
        cls.memberTail = memberId;
        m_memberRecords.at(memberId).next = kInvalidMember;
        ++cls.memberCount;
    }

    size_t FindClass(size_t id) {
        Class &cls = m_classes.at(id);
        if (cls.parent != id) cls.parent = FindClass(cls.parent);
        return cls.parent;
    }

    void RegisterNode(int64_t id, uint32_t width) {
        const size_t classId = NewClass(width);
        AppendMember(classId, NewMember({id, 0}));
        m_segments[id].emplace(0, SegmentView{0, width, classId});
    }

    void ProcessNode(const Btor2IRNode &node) {
        const int64_t id = node.id;
        const uint32_t operands = DataOperandCount(node.tag);
        if (IsConstant(node.tag)) {
            const std::vector<bool> bits = ConstantBits(m_ir, node);
            // Every resulting constant segment is a maximal uniform bit run;
            // later analysis may only split it further, never make it non-uniform.
            for (uint32_t bit = 1; bit < bits.size(); ++bit) {
                if (bits[bit] != bits[bit - 1]) Split(id, bit);
            }
            return;
        }
        switch (node.tag) {
        case BTOR2_TAG_input:
        case BTOR2_TAG_state: return;
        case BTOR2_TAG_eq:
        case BTOR2_TAG_neq:
            UnionNodes(node.args[0], node.args[1]);
            m_comparisons.emplace_back(node.args[0], node.args[1]);
            return;
        case BTOR2_TAG_ite:
            MarkFixedWidth(node.args[0]);
            UnionNodes(id, node.args[1]);
            UnionNodes(id, node.args[2]);
            return;
        case BTOR2_TAG_slice: ProcessSlice(node); return;
        case BTOR2_TAG_concat: ProcessConcat(node); return;
        case BTOR2_TAG_uext:
        case BTOR2_TAG_sext:
            // Extensions require their original widths until the final bitblast.
            MarkFixedWidth(id);
            MarkFixedWidth(node.args[0]);
            return;
        default: break;
        }

        // Section 5 permits unsigned ordering against zero/one-run constants:
        // each segment comparison can be rewritten using equality only.
        if (IsUnsignedOrder(node.tag) &&
            (IsConstant(m_ir.Node(node.args[0]).tag) ||
             IsConstant(m_ir.Node(node.args[1]).tag))) {
            UnionNodes(node.args[0], node.args[1]);
            m_comparisons.emplace_back(node.args[0], node.args[1]);
            return;
        }

        if (IsUnaryFixedWidth(node.tag) || IsBinaryFixedWidth(node.tag)) {
            MarkFixedWidth(id);
            for (uint32_t i = 0; i < operands; ++i)
                MarkFixedWidth(node.args[i]);
            return;
        }
        throw std::runtime_error("unclassified word-level BTOR2 operator at id " +
                                 std::to_string(node.id));
    }

    uint32_t Width(int64_t id) const {
        return m_ir.Sort(m_ir.Node(id).sortId).width;
    }

    // Slices and concatenations are aliases. Attach their segments directly
    // to the source classes so subsequent splits propagate to every view.
    void AppendAlias(int64_t id, uint32_t lo, size_t source) {
        const size_t root = FindClass(source);
        auto &segments = m_segments.at(id);
        segments.emplace_hint(segments.end(), lo,
                              SegmentView{lo, lo + m_classes[root].width, root});
        AppendMember(root, NewMember({id, lo}));
    }

    void ProcessSlice(const Btor2IRNode &node) {
        const int64_t source = node.args[0];
        const uint32_t end = static_cast<uint32_t>(node.args[1]) + 1;
        const uint32_t lower = static_cast<uint32_t>(node.args[2]);
        Split(source, lower);
        Split(source, end);
        m_segments.try_emplace(node.id);
        const auto &ranges = Ranges(source);
        for (auto it = ranges.find(lower); it != ranges.end() && it->first < end; ++it)
            AppendAlias(node.id, it->first - lower, it->second.classId);
    }

    void ProcessConcat(const Btor2IRNode &node) {
        m_segments.try_emplace(node.id);
        auto &parts = m_concats.at(node.id);
        std::vector<int64_t> stack{node.id};
        uint32_t offset = 0;
        while (!stack.empty()) {
            const auto &part = m_ir.Node(stack.back());
            stack.pop_back();
            if (part.tag == BTOR2_TAG_concat) {
                stack.push_back(part.args[0]);
                stack.push_back(part.args[1]); // low operand first
                continue;
            }
            parts.push_back({part.id, offset});
            for (const auto &[lo, segment] : Ranges(part.id))
                AppendAlias(node.id, offset + lo, segment.classId);
            offset += m_ir.Sort(part.sortId).width;
        }
    }

    void UnionNodes(int64_t lhs, int64_t rhs) {
        if (lhs == rhs) return;
        const auto &left = Ranges(lhs);
        const auto &right = Ranges(rhs);
        auto a = left.begin();
        auto b = right.begin();
        // Align and merge each common prefix immediately. Later cuts (even
        // via overlapping slices) then split both sides of that prefix.
        // Split keeps the low map entry in place, preserving both iterators.
        while (a != left.end() && b != right.end()) {
            if (a->second.hi > b->second.hi) Split(lhs, b->second.hi);
            else if (b->second.hi > a->second.hi) Split(rhs, a->second.hi);
            MergeClasses(a->second.classId, b->second.classId);
            ++a;
            ++b;
        }
        if (a != left.end() || b != right.end())
            throw std::runtime_error("incompatible package widths");
    }

    void MarkFixedWidth(int64_t id) {
        for (const auto &[lo, segment] : Ranges(id))
            m_classes[FindClass(segment.classId)].fixedWidth = true;
    }

    void Split(int64_t id, uint32_t cut) {
        if (cut == 0 || cut >= Width(id)) return;
        auto &nodeSegments = m_segments.at(id);
        auto it = nodeSegments.upper_bound(cut);
        if (it == nodeSegments.begin()) return;
        --it;
        if (it->second.lo == cut || cut >= it->second.hi) return;
        const size_t oldId = FindClass(it->second.classId);
        Class &old = m_classes.at(oldId);
        if (!old.active) throw std::runtime_error("split inactive segment class");
        const uint32_t offset = cut - it->second.lo;
        const uint32_t oldWidth = old.width;
        const bool fixedWidth = old.fixedWidth;
        size_t memberId = old.memberHead;
        old.active = false;
        old.memberHead = kInvalidMember;
        old.memberTail = kInvalidMember;
        old.memberCount = 0;

        const size_t lowId = NewClass(offset);
        const size_t highId = NewClass(oldWidth - offset);
        m_classes[lowId].fixedWidth = fixedWidth;
        m_classes[highId].fixedWidth = fixedWidth;

        // A union-find set cannot be split directly. Rebind every segment in
        // the old root while reusing its member record for the low half.
        while (memberId != kInvalidMember) {
            const Member member = m_memberRecords.at(memberId).member;
            const size_t nextMember = m_memberRecords.at(memberId).next;
            auto &segments = m_segments.at(member.nodeId);
            auto current = segments.find(member.lo);
            if (current == segments.end() ||
                FindClass(current->second.classId) != oldId)
                throw std::runtime_error("corrupt segment equivalence class");
            const uint32_t hi = current->second.hi;
            const uint32_t mid = member.lo + offset;
            current->second = {member.lo, mid, lowId};
            segments.emplace_hint(std::next(current), mid,
                                  SegmentView{mid, hi, highId});
            AppendMember(lowId, memberId);
            AppendMember(
                highId,
                NewMember({member.nodeId, member.lo + offset}));
            memberId = nextMember;
        }
    }

    void MergeClasses(size_t lhsId, size_t rhsId) {
        lhsId = FindClass(lhsId);
        rhsId = FindClass(rhsId);
        if (lhsId == rhsId) return;
        if (m_classes[lhsId].width != m_classes[rhsId].width)
            throw std::runtime_error("cannot merge different segment widths");
        if (!m_classes[lhsId].active || !m_classes[rhsId].active)
            throw std::runtime_error("cannot merge inactive segment class");
        if (m_classes[lhsId].memberCount < m_classes[rhsId].memberCount)
            std::swap(lhsId, rhsId);
        Class &lhs = m_classes[lhsId];
        Class &rhs = m_classes[rhsId];

        // Union by size bounds tree depth; the intrusive member chains make
        // the corresponding equivalence-class merge constant time.
        rhs.parent = lhsId;
        rhs.active = false;
        lhs.fixedWidth = lhs.fixedWidth || rhs.fixedWidth;
        if (rhs.memberHead != kInvalidMember) {
            if (lhs.memberTail == kInvalidMember)
                lhs.memberHead = rhs.memberHead;
            else
                m_memberRecords.at(lhs.memberTail).next = rhs.memberHead;
            lhs.memberTail = rhs.memberTail;
        }
        lhs.memberCount += rhs.memberCount;
        rhs.memberHead = kInvalidMember;
        rhs.memberTail = kInvalidMember;
        rhs.memberCount = 0;
    }

    void FinalizeClasses() {
        for (size_t id = 0; id < m_classes.size(); ++id) {
            Class &cls = m_classes[id];
            if (!cls.active) continue;
            if (FindClass(id) != id)
                throw std::runtime_error("active segment class is not a root");
            size_t count = 0;

            size_t memberId = cls.memberHead;
            while (memberId != kInvalidMember) {
                const MemberRecord &record = m_memberRecords.at(memberId);
                const auto node = m_segments.find(record.member.nodeId);
                if (node == m_segments.end())
                    throw std::runtime_error("missing segment class member");
                const auto segment = node->second.find(record.member.lo);
                if (segment == node->second.end() ||
                    FindClass(segment->second.classId) != id ||
                    segment->second.hi - segment->second.lo != cls.width)
                    throw std::runtime_error("corrupt finalized segment class");
                segment->second.classId = id;
                if (!cls.fixedWidth && cls.width > 1) {
                    const auto tag = m_ir.Node(record.member.nodeId).tag;
                    if (tag == BTOR2_TAG_input || tag == BTOR2_TAG_state)
                        ++cls.variables;
                }
                ++count;
                memberId = record.next;
            }
            if (count != cls.memberCount)
                throw std::runtime_error("segment class member count mismatch");
            cls.memberHead = kInvalidMember;
            cls.memberTail = kInvalidMember;
        }

        // All segment lookups now return the canonical class directly.
        std::vector<MemberRecord>().swap(m_memberRecords);
    }

    const Btor2IR &m_ir;
    std::unordered_map<int64_t, std::map<uint32_t, SegmentView>> m_segments;
    std::unordered_map<int64_t, std::vector<ConcatPart>> m_concats;
    std::vector<Class> m_classes;
    std::vector<MemberRecord> m_memberRecords;
    std::vector<std::pair<int64_t, int64_t>> m_comparisons;
    std::unordered_map<int64_t, int64_t> m_next;
    std::unordered_map<int64_t, int64_t> m_init;
};

class PackageSizer {
  public:
    PackageSizer(const Btor2IR &ir, const SegmentAnalyzer &analysis)
        : m_ir(ir), m_analysis(analysis) {}

    std::vector<uint32_t> Run() {
        const auto &classes = m_analysis.Classes();
        std::vector<uint32_t> widths(classes.size());
        for (size_t id = 0; id < classes.size(); ++id) {
            const auto &cls = classes[id];
            if (!cls.active) continue;
            widths[id] = cls.fixedWidth || cls.width == 1
                             ? cls.width
                             : std::min(cls.width, CeilLog2(cls.variables + 2));
        }

        // Only a comparison can improve the general bound. Feeder edges
        // cannot leave a class, so ignore all other classes entirely.
        for (const auto &[lhs, rhs] : m_analysis.Comparisons()) {
            for (const auto &[lo, segment] : m_analysis.Ranges(lhs)) {
                if (widths[segment.classId] > 1 && !m_analysis.IsFixedWidth(segment))
                    m_graphs.try_emplace(segment.classId);
            }
        }
        if (m_graphs.empty()) return widths;

        BuildFeederGraph();
        Propagate(&Feeder::sources, &Feeder::users);
        AnalyzeComparisons();
        Propagate(&Feeder::compared, &Feeder::inputs);

        // In a simple graph every edge touches a constant. Zero and
        // all-ones have distinct preassigned colors, and free vertices
        // never touch one another. A third color is needed exactly when
        // one individual free source is compared with both constants.
        for (const auto &[segment, feeder] : m_feeders) {
            auto &graph = m_graphs.at(segment->classId);
            if (!feeder.sources) graph.simple = false;
            if (feeder.free && feeder.compared == kConstants)
                graph.needsThirdColor = true;
        }
        for (const auto &[id, graph] : m_graphs) {
            if (graph.simple && graph.hasEdge)
                widths[id] = graph.needsThirdColor ? 2 : 1;
        }
        return widths;
    }

  private:
    static constexpr uint8_t kZero = 1, kOnes = 2, kFree = 4;
    static constexpr uint8_t kConstants = kZero | kOnes;

    struct ComparisonGraph {
        bool simple{true};
        bool hasEdge{false};
        bool needsThirdColor{false};
    };

    struct Feeder {
        bool free{false}; // A local choice, distinct from an inherited one.
        uint8_t sources{0};
        uint8_t compared{0};
        std::vector<Feeder *> inputs;
        std::vector<Feeder *> users;
    };

    void BuildFeederGraph() {
        for (const auto &node : m_ir.Nodes()) {
            if (!m_analysis.NeedsSegments(node)) continue;
            std::vector<bool> bits;
            for (const auto &[lo, segment] : m_analysis.Ranges(node.id)) {
                if (!m_graphs.count(segment.classId)) continue;
                auto &from = m_feeders[&segment];
                auto connect = [&](int64_t id, uint32_t bit) {
                    // The segment boundaries were aligned before sizing.
                    const auto &source = m_analysis.Ranges(id).at(bit);
                    assert(source.classId == segment.classId);
                    auto &input = m_feeders[&source];
                    from.inputs.push_back(&input);
                    input.users.push_back(&from);
                };
                switch (node.tag) {
                case BTOR2_TAG_input:
                    from.free = true;
                    break;
                case BTOR2_TAG_state:
                    for (const auto *assignments :
                         {&m_analysis.Init(), &m_analysis.Next()}) {
                        const auto it = assignments->find(node.id);
                        if (it == assignments->end()) from.free = true;
                        else if (it->second != node.id) connect(it->second, lo);
                    }
                    break;
                case BTOR2_TAG_ite:
                    connect(node.args[1], lo);
                    connect(node.args[2], lo);
                    break;
                case BTOR2_TAG_slice:
                    connect(node.args[0], static_cast<uint32_t>(node.args[2]) + lo);
                    break;
                case BTOR2_TAG_concat: {
                    const auto &parts = m_analysis.ConcatParts(node.id);
                    auto it = std::upper_bound(parts.begin(), parts.end(), lo,
                        [](uint32_t bit, const auto &part) { return bit < part.offset; });
                    const auto &part = *std::prev(it);
                    connect(part.id, lo - part.offset);
                    break;
                }
                default:
                    if (IsConstant(node.tag)) {
                        if (bits.empty()) bits = ConstantBits(m_ir, node);
                        from.sources = bits[lo] ? kOnes : kZero;
                    }
                    break;
                }
                if (from.free) from.sources = kFree;
            }
        }
    }

    // Monotone propagation over copies, including sequential cycles. Each
    // mask changes at most three times, independent of the number of sources.
    void Propagate(uint8_t Feeder::*mask, std::vector<Feeder *> Feeder::*edges) {
        std::vector<Feeder *> work;
        for (auto &[segment, feeder] : m_feeders)
            if (feeder.*mask) work.push_back(&feeder);
        while (!work.empty()) {
            auto *from = work.back();
            work.pop_back();
            for (auto *to : from->*edges) {
                const uint8_t updated = to->*mask | from->*mask;
                if (updated == to->*mask) continue;
                to->*mask = updated;
                work.push_back(to);
            }
        }
    }

    void AnalyzeComparisons() {
        for (const auto &[lhs, rhs] : m_analysis.Comparisons()) {
            for (const auto &[lo, segment] : m_analysis.Ranges(lhs)) {
                auto found = m_graphs.find(segment.classId);
                if (found == m_graphs.end()) continue;
                auto &graph = found->second;
                auto &a = m_feeders.at(&segment);
                auto &b = m_feeders.at(&m_analysis.Ranges(rhs).at(lo));
                if ((a.sources & b.sources) & kFree) {
                    graph.simple = false;
                    continue;
                }
                // Equal constant vertices have no self-edge. Propagate
                // opposite constants back to the actual free choices.
                if ((a.sources | b.sources) == kConstants ||
                    ((a.sources | b.sources) & kFree))
                    graph.hasEdge = true;
                a.compared |= b.sources & kConstants;
                b.compared |= a.sources & kConstants;
            }
        }
    }

    const Btor2IR &m_ir;
    const SegmentAnalyzer &m_analysis;
    // Finalized segment maps are immutable. References to unordered_map
    // elements also remain stable across rehashes while connecting edges.
    std::unordered_map<const SegmentView *, Feeder> m_feeders;
    std::unordered_map<size_t, ComparisonGraph> m_graphs;
};

} // namespace

class PackageResize::Rewriter {
  public:
    Rewriter(PackageResize &resize,
             const Btor2IR &input,
             const SegmentAnalyzer &analysis,
             const std::vector<uint32_t> &widths)
        : m_resize(resize), m_input(input),
          m_analysis(analysis),
          m_widths(widths) {}

    Btor2IR Run() {
        m_output.ReserveNodes(m_input.Nodes().size());
        m_pieces.reserve(m_input.Nodes().size());
        // Rewrite in source topological order so very deep bit-level cones do not
        // consume the C++ call stack. Constant proxies are inserted before use.
        for (const Btor2IRNode &node : m_input.Nodes()) {
            if (m_analysis.NeedsSegments(node)) Build(node.id);
        }
        for (const Btor2IRNode &node : m_input.Nodes()) {
            switch (node.tag) {
            case BTOR2_TAG_init:
            case BTOR2_TAG_next: RewriteTransition(node); break;
            case BTOR2_TAG_bad:
            case BTOR2_TAG_constraint:
            case BTOR2_TAG_fair: RewriteMetadata(node); break;
            case BTOR2_TAG_output:
                // BTOR2 outputs are observability metadata and are not consumed
                // by the safety transition system emitted by this backend.
                break;
            case BTOR2_TAG_justice:
                throw std::runtime_error(
                    "word-level resizing does not support justice metadata");
            default: break;
            }
        }
        m_output.SetHasArrays(false);
        return std::move(m_output);
    }

  private:
    struct Piece {
        uint32_t lo{0};
        uint32_t hi{0};
        uint32_t width{0};
        int64_t nodeId{0};
    };

    int64_t EnsureSort(uint32_t width) {
        auto found = m_sorts.find(width);
        if (found != m_sorts.end()) return found->second;
        const int64_t id = m_output.AddSort(
            {m_output.FreshId(), BTOR2_TAG_SORT_bitvec, width, 0, 0});
        m_sorts[width] = id;
        return id;
    }

    int64_t AddNode(Btor2Tag tag,
                    uint32_t width,
                    std::array<int64_t, 3> args = {},
                    uint32_t nargs = 0,
                    std::string symbol = {},
                    std::string constant = {}) {
        const int64_t sortId = EnsureSort(width);
        Btor2IRNode node;
        node.id = m_output.FreshId();
        node.tag = tag;
        node.sortId = sortId;
        node.nargs = nargs;
        node.args = args;
        node.symbol = std::move(symbol);
        node.constant = std::move(constant);
        const int64_t id = node.id;
        m_output.AddNode(std::move(node));
        return id;
    }

    uint32_t TargetWidth(const SegmentView &segment) const {
        return m_widths.at(segment.classId);
    }

    const std::vector<Piece> &Build(int64_t id) {
        auto cached = m_pieces.find(id);
        if (cached != m_pieces.end()) return cached->second;
        const Btor2IRNode &node = m_input.Node(id);
        std::vector<Piece> pieces;
        if (node.tag == BTOR2_TAG_input || node.tag == BTOR2_TAG_state) {
            pieces = BuildVariable(node);
        } else if (IsConstant(node.tag)) {
            pieces = BuildConstant(node);
        } else if (node.tag == BTOR2_TAG_eq || node.tag == BTOR2_TAG_neq) {
            pieces = BuildEquality(node);
        } else if (IsUnsignedOrder(node.tag) &&
                   (IsConstant(m_input.Node(node.args[0]).tag) ||
                    IsConstant(m_input.Node(node.args[1]).tag))) {
            pieces = BuildConstantOrder(node);
        } else if (node.tag == BTOR2_TAG_ite) {
            pieces = BuildIte(node);
        } else if (node.tag == BTOR2_TAG_slice) {
            pieces = BuildSlice(node);
        } else if (node.tag == BTOR2_TAG_concat) {
            pieces = BuildConcat(node);
        } else {
            pieces = BuildFixedWidthOperator(node);
        }
        auto [it, inserted] = m_pieces.emplace(id, std::move(pieces));
        if (!inserted) throw std::runtime_error("duplicate segment rewrite");
        return it->second;
    }

    std::vector<Piece> BuildVariable(const Btor2IRNode &node) {
        std::vector<Piece> result;
        Port port{node.id, m_input.Sort(node.sortId).width, {}};
        for (const auto &[lo, segment] : m_analysis.Ranges(node.id)) {
            const uint32_t originalWidth = segment.hi - segment.lo;
            const uint32_t width = TargetWidth(segment);
            const std::string symbol =
                node.symbol.empty()
                    ? std::string{}
                    : node.symbol + ".seg." + std::to_string(segment.lo) +
                          "." + std::to_string(segment.hi - 1);
            const int64_t id = AddNode(
                node.tag, width, {}, 0, symbol);
            result.push_back(
                {segment.lo, segment.hi, width, id});
            port.segments.push_back({id, segment.lo, originalWidth});
        }
        auto &ports = node.tag == BTOR2_TAG_input ? m_resize.m_inputs : m_resize.m_states;
        ports.push_back(std::move(port));
        return result;
    }

    std::vector<Piece> BuildConstant(const Btor2IRNode &node) {
        const std::vector<bool> bits = ConstantBits(m_input, node);
        std::vector<Piece> result;
        for (const auto &[lo, segment] : m_analysis.Ranges(node.id)) {
            const uint32_t width = TargetWidth(segment);
            const bool first = bits[segment.lo];
            const bool uniform = std::all_of(
                bits.begin() + segment.lo,
                bits.begin() + segment.hi,
                [first](bool bit) { return bit == first; });
            if (!uniform)
                throw std::runtime_error(
                    "constant segment analysis produced a non-uniform range");
            const int64_t id =
                AddNode(first ? BTOR2_TAG_ones : BTOR2_TAG_zero, width);
            result.push_back(
                {segment.lo, segment.hi, width, id});
        }
        return result;
    }

    const Piece &PieceAt(const std::vector<Piece> &pieces,
                         uint32_t bit) const {
        auto it = std::lower_bound(pieces.begin(), pieces.end(), bit,
            [](const Piece &p, uint32_t bit) { return p.lo < bit; });
        if (it == pieces.end() || it->lo != bit)
            throw std::runtime_error("missing rewritten segment");
        return *it;
    }

    std::vector<Piece> BuildEquality(const Btor2IRNode &node) {
        const auto &lhs = Build(node.args[0]);
        const auto &rhs = Build(node.args[1]);
        std::vector<int64_t> comparisons;
        for (const Piece &left : lhs) {
            const Piece &right = PieceAt(rhs, left.lo);
            if (left.lo != right.lo || left.hi != right.hi ||
                left.width != right.width)
                throw std::runtime_error(
                    "incompatible equality segments at node " +
                    std::to_string(node.id) + ": lhs [" +
                    std::to_string(left.lo) + "," +
                    std::to_string(left.hi) + ")/" +
                    std::to_string(left.width) + ", rhs [" +
                    std::to_string(right.lo) + "," +
                    std::to_string(right.hi) + ")/" +
                    std::to_string(right.width));
            comparisons.push_back(AddNode(
                node.tag, 1, {left.nodeId, right.nodeId, 0}, 2));
        }
        int64_t result = comparisons.front();
        const Btor2Tag combine = node.tag == BTOR2_TAG_eq ? BTOR2_TAG_and
                                                          : BTOR2_TAG_or;
        for (size_t i = 1; i < comparisons.size(); ++i)
            result = AddNode(combine, 1, {result, comparisons[i], 0}, 2);
        return {{0, 1, 1, result}};
    }

    int64_t BoolConstant(bool value) {
        return AddNode(value ? BTOR2_TAG_one : BTOR2_TAG_zero, 1);
    }

    int64_t BoolAnd(int64_t lhs, int64_t rhs) {
        return AddNode(BTOR2_TAG_and, 1, {lhs, rhs, 0}, 2);
    }

    int64_t BoolOr(int64_t lhs, int64_t rhs) {
        return AddNode(BTOR2_TAG_or, 1, {lhs, rhs, 0}, 2);
    }

    std::vector<Piece> BuildConstantOrder(const Btor2IRNode &node) {
        bool constantOnLeft = IsConstant(m_input.Node(node.args[0]).tag);
        const int64_t valueId = constantOnLeft ? node.args[1] : node.args[0];
        const int64_t constantId = constantOnLeft ? node.args[0] : node.args[1];
        const auto &values = Build(valueId);
        const auto &constants = Build(constantId);
        const std::vector<bool> constantBits =
            ConstantBits(m_input, m_input.Node(constantId));

        bool less = node.tag == BTOR2_TAG_ult || node.tag == BTOR2_TAG_ulte;
        const bool inclusive =
            node.tag == BTOR2_TAG_ulte || node.tag == BTOR2_TAG_ugte;
        if (constantOnLeft) less = !less;

        int64_t prefixEqual = BoolConstant(true);
        int64_t result = BoolConstant(false);
        for (size_t index = values.size(); index-- > 0;) {
            const Piece &value = values[index];
            const Piece &constant = PieceAt(constants, value.lo);
            if (value.lo != constant.lo || value.hi != constant.hi ||
                value.width != constant.width)
                throw std::runtime_error(
                    "incompatible constant-order segments");
            const int64_t equal = AddNode(
                BTOR2_TAG_eq, 1, {value.nodeId, constant.nodeId, 0}, 2);
            const bool constantOne = constantBits[value.lo];
            int64_t strict = BoolConstant(false);
            if ((less && constantOne) || (!less && !constantOne)) {
                strict = AddNode(BTOR2_TAG_neq,
                                 1,
                                 {value.nodeId, constant.nodeId, 0},
                                 2);
            }
            result = BoolOr(result, BoolAnd(prefixEqual, strict));
            prefixEqual = BoolAnd(prefixEqual, equal);
        }
        if (inclusive) result = BoolOr(result, prefixEqual);
        return {{0, 1, 1, result}};
    }

    std::vector<Piece> BuildIte(const Btor2IRNode &node) {
        const int64_t selector = Whole(node.args[0]);
        const auto &onTrue = Build(node.args[1]);
        const auto &onFalse = Build(node.args[2]);
        std::vector<Piece> result;
        for (const auto &[lo, segment] : m_analysis.Ranges(node.id)) {
            const Piece &lhs = PieceAt(onTrue, segment.lo);
            const Piece &rhs = PieceAt(onFalse, segment.lo);
            const uint32_t width = TargetWidth(segment);
            if (lhs.lo != segment.lo || rhs.lo != segment.lo ||
                lhs.width != width || rhs.width != width)
                throw std::runtime_error("incompatible ITE segments");
            const int64_t id = AddNode(
                BTOR2_TAG_ite, width, {selector, lhs.nodeId, rhs.nodeId}, 3);
            result.push_back(
                {segment.lo, segment.hi, width, id});
        }
        return result;
    }

    std::vector<Piece> BuildSlice(const Btor2IRNode &node) {
        const auto &source = Build(node.args[0]);
        const uint32_t lower = static_cast<uint32_t>(node.args[2]);
        std::vector<Piece> result;
        for (const auto &[lo, segment] : m_analysis.Ranges(node.id)) {
            const Piece &input = PieceAt(source, lower + segment.lo);
            result.push_back({segment.lo,
                              segment.hi,
                              input.width,
                              input.nodeId});
        }
        return result;
    }

    std::vector<Piece> BuildConcat(const Btor2IRNode &node) {
        std::vector<Piece> result;
        result.reserve(m_analysis.Ranges(node.id).size());
        for (const auto &part : m_analysis.ConcatParts(node.id)) {
            for (auto piece : Build(part.id)) {
                piece.lo += part.offset;
                piece.hi += part.offset;
                result.push_back(piece);
            }
        }
        return result;
    }

    std::vector<Piece> BuildFixedWidthOperator(const Btor2IRNode &node) {
        const uint32_t resultWidth = m_input.Sort(node.sortId).width;
        std::array<int64_t, 3> args = node.args;
        const uint32_t operands = DataOperandCount(node.tag);
        for (uint32_t i = 0; i < operands; ++i) args[i] = Whole(node.args[i]);
        const int64_t full = AddNode(node.tag, resultWidth, args, node.nargs);
        std::vector<Piece> result;
        for (const auto &[lo, segment] : m_analysis.Ranges(node.id)) {
            const uint32_t width = segment.hi - segment.lo;
            if (!m_analysis.IsFixedWidth(segment) ||
                TargetWidth(segment) != width)
                throw std::runtime_error(
                    "fixed-width operator retained a resizable segment");
            int64_t piece = full;
            if (segment.lo != 0 || segment.hi != resultWidth) {
                piece = AddNode(BTOR2_TAG_slice,
                                width,
                                {full,
                                 static_cast<int64_t>(segment.hi - 1),
                                 static_cast<int64_t>(segment.lo)},
                                1); // Slice bounds are immediates, not node operands.
            }
            result.push_back(
                {segment.lo, segment.hi, width, piece});
        }
        return result;
    }

    int64_t Whole(int64_t id) {
        auto cached = m_whole.find(id);
        if (cached != m_whole.end()) return cached->second;
        const auto &pieces = Build(id);
        for (const Piece &piece : pieces) {
            if (piece.width != piece.hi - piece.lo)
                throw std::runtime_error(
                    "width-sensitive operator consumes a resized package");
        }
        int64_t result = pieces.back().nodeId;
        uint32_t width = pieces.back().width;
        for (size_t index = pieces.size() - 1; index-- > 0;) {
            result = AddNode(BTOR2_TAG_concat,
                             width + pieces[index].width,
                             {result, pieces[index].nodeId, 0},
                             2);
            width += pieces[index].width;
        }
        m_whole[id] = result;
        return result;
    }

    void RewriteTransition(const Btor2IRNode &node) {
        const auto &states = Build(node.args[0]);
        const auto &values = Build(node.args[1]);
        for (const Piece &state : states) {
            const Piece &value = PieceAt(values, state.lo);
            if (state.lo != value.lo || state.hi != value.hi ||
                state.width != value.width)
                throw std::runtime_error("incompatible transition segments");
            AddNode(node.tag,
                    state.width,
                    {state.nodeId, value.nodeId, 0},
                    2);
        }
    }

    void RewriteMetadata(const Btor2IRNode &node) {
        const int64_t expression = Whole(node.args[0]);
        AddNode(node.tag, 1, {expression, 0, 0}, 1, node.symbol);
    }

    PackageResize &m_resize;
    const Btor2IR &m_input;
    const SegmentAnalyzer &m_analysis;
    const std::vector<uint32_t> &m_widths;
    Btor2IR m_output;
    std::unordered_map<uint32_t, int64_t> m_sorts;
    std::unordered_map<int64_t, std::vector<Piece>> m_pieces;
    std::unordered_map<int64_t, int64_t> m_whole;
};

PackageResize::PackageResize(const Btor2IR &ir) {
    if (ir.HasArrays()) {
        throw std::runtime_error(
            "segment-level word reduction requires array-free IR");
    }

    // Establish the normalized operand invariants used by all later passes.
    const auto normalized = NormalizeForPackageAnalysis(ir);
    SegmentAnalyzer analyzer(normalized);
    analyzer.Run();

    const auto widths = PackageSizer(normalized, analyzer).Run();

    Rewriter rewriter(*this, normalized, analyzer, widths);
    m_ir = rewriter.Run();
}

int64_t PackageResize::BooleanState(int64_t sourceId) const {
    for (const auto &port : m_states)
        if (port.nodeId == sourceId && port.width == 1 && port.segments.size() == 1)
            return port.segments.front().nodeId;
    throw std::runtime_error("missing one-bit state after package resizing");
}

void PackageResize::RestorePorts(
    const std::vector<Port> &ports,
    const std::unordered_map<int64_t, BitVector> &values,
    std::unordered_map<int64_t, BitVector> &restored) const {
    if (values.empty()) return;
    size_t consumed = 0;
    for (const auto &port : ports) {
        size_t present = 0;
        for (const auto &segment : port.segments)
            present += values.count(segment.nodeId);
        if (!present) continue;
        if (present != port.segments.size())
            throw std::runtime_error("resize trace contains an incomplete split port");

        auto value = BitVector::Zero(port.width);
        for (const auto &segment : port.segments) {
            const auto &encoded = values.at(segment.nodeId);
            const auto width = m_ir.Sort(m_ir.Node(segment.nodeId).sortId).width;
            if (encoded.Width() != width)
                throw std::runtime_error("resize trace port width does not match output IR");
            // Compact all-ones denotes the original segment's all-ones value.
            // Other finite-domain representatives are zero-extended.
            const bool ones = width < segment.originalWidth && encoded.IsOnes();
            for (uint32_t bit = 0; bit < segment.originalWidth; ++bit)
                value.SetBit(segment.offset + bit,
                             ones || (bit < width && encoded.GetBit(bit)));
        }
        restored.emplace(port.nodeId, std::move(value));
        consumed += present;
    }
    if (consumed != values.size())
        throw std::runtime_error("resize trace contains a foreign or misclassified port");
}

WLTrace PackageResize::RestoreTrace(const WLTrace &trace) const {
    WLTrace result;
    result.steps.resize(trace.steps.size());
    for (size_t time = 0; time < trace.steps.size(); ++time) {
        const auto &step = trace.steps[time];
        if (!step.arrayInputValues.empty() || !step.arrayStateValues.empty())
            throw std::runtime_error("resize trace requires array-free execution choices");
        RestorePorts(m_inputs, step.inputValues, result.steps[time].inputValues);
        RestorePorts(m_states, step.stateValues, result.steps[time].stateValues);
    }
    return result;
}

} // namespace car
