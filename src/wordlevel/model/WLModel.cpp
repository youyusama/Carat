#include "WLModel.h"

#include "ArraySimplifier.h"
#include "Bitblastor.h"
#include "Btor2Frontend.h"
#include "Log.h"
#include "PackageResize.h"
#include "WLSimulator.h"

#include <algorithm>
#include <cstdlib>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace car {
namespace {

Btor2IR ReduceToPropertyCoi(const Btor2IR &ir) {
    std::unordered_map<int64_t, int64_t> initNodes;
    std::unordered_map<int64_t, int64_t> nextNodes;
    std::vector<int64_t> worklist;
    std::vector<bool> live(ir.Nodes().size());
    size_t liveCount = 0;

    // Constraints are roots because dropping assumptions changes reachability.
    for (const Btor2IRNode &node : ir.Nodes()) {
        switch (node.tag) {
        case BTOR2_TAG_init:
            initNodes[std::abs(node.args[0])] = node.id;
            break;
        case BTOR2_TAG_next:
            nextNodes[std::abs(node.args[0])] = node.id;
            break;
        case BTOR2_TAG_bad:
        case BTOR2_TAG_constraint:
            worklist.push_back(node.id);
            break;
        default: break;
        }
    }

    // Traverse iteratively so deep BTOR2 expression DAGs do not use the call stack.
    while (!worklist.empty()) {
        const int64_t id = std::abs(worklist.back());
        worklist.pop_back();
        const size_t index = ir.NodeIndex(id);
        if (live[index]) continue;
        live[index] = true;
        ++liveCount;

        const Btor2IRNode &node = ir.Nodes()[index];
        for (uint32_t i = 0; i < node.nargs; ++i)
            worklist.push_back(node.args[i]);

        if (node.tag != BTOR2_TAG_state) continue;
        auto init = initNodes.find(id);
        if (init != initNodes.end()) worklist.push_back(init->second);
        auto next = nextNodes.find(id);
        if (next != nextNodes.end()) worklist.push_back(next->second);
    }

    Btor2IR output;
    output.ReserveNodes(liveCount);
    output.ReserveFreshIdsAfter(ir);
    std::unordered_set<int64_t> copiedSorts;
    const auto copySort = [&](auto &&self, int64_t sortId) -> void {
        if (!sortId || !copiedSorts.insert(sortId).second) return;
        const Btor2IRSort &sort = ir.Sort(sortId);
        if (sort.tag == BTOR2_TAG_SORT_array) {
            self(self, sort.indexSort);
            self(self, sort.elementSort);
        }
        output.AddSort(sort);
    };

    // Original order preserves the BTOR2 topological definition order and IDs.
    for (size_t index = 0; index < live.size(); ++index) {
        if (!live[index]) continue;
        const auto &node = ir.Nodes()[index];
        copySort(copySort, node.sortId);
        output.AddNode(node);
    }
    return output;
}

} // namespace

WLModel::WLModel(const Settings &settings, Log &log)
    : m_sourceIr(Btor2Frontend::LoadIR(settings.aigFilePath)),
      m_disableCoi(settings.wlDisableCoi),
      m_disableArraySimplify(settings.wlDisableArraySimplify),
      m_log(log) {
    if (m_sourceIr.HasArrays()) m_sourceIr.ValidateSupportedArrays();
}

WLModel::~WLModel() = default;

const Btor2IR &WLModel::PropertyIR() const {
    if (!m_propertyIr) {
        auto property = m_disableCoi ? m_sourceIr : ReduceToPropertyCoi(m_sourceIr);
        if (!m_disableArraySimplify && property.HasArrays()) {
            m_arraySimplifier = std::make_unique<ArraySimplifier>(property);
            const auto &stats = m_arraySimplifier->Stats();
            LOG_L(m_log, 1, "word-level array simplification: comparisons=", stats.comparisonsBefore,
                  " -> ", stats.comparisonsAfter, " defined_inputs=", stats.definedInputs,
                  " context=", stats.context);
            for (const auto &reason : stats.skippedRules)
                LOG_L(m_log, 2, "word-level array simplification skipped rule: ", reason);
            property = m_arraySimplifier->IR();
            if (!m_disableCoi) property = ReduceToPropertyCoi(property);
        }
        m_propertyIr = std::make_unique<Btor2IR>(std::move(property));
    }
    return *m_propertyIr;
}

void WLModel::RestoreSourceTrace(WLTrace &trace) const {
    const auto &property = PropertyIR();
    if (m_arraySimplifier) m_arraySimplifier->RestoreTrace(trace, property);
    WLSimulator::CompleteCoiChoices(m_sourceIr, property, trace);
}

void WLModel::WriteScalarAig(const std::string &path, bool resize) const {
    if (SourceHasArrays())
        throw std::runtime_error("--wl-bitblast-only accepts only array-free BTOR2 input");
    std::unique_ptr<PackageResize> resized;
    if (resize) resized = std::make_unique<PackageResize>(PropertyIR());
    const auto &ir = resized ? resized->IR() : PropertyIR();
    WordLayout layout;
    auto aig = GenerateWLAig(ir, layout);
    if (path.empty() || !aiger_open_and_write_to_file(aig.get(), path.c_str()))
        throw std::runtime_error("failed to write AIGER output: " + path);
}

} // namespace car
