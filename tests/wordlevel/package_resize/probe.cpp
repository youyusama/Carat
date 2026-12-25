#include "Log.h"
#include "array_cegar/ArrayAbstraction.h"
#include "model/PackageResize.h"
#include "model/WLModel.h"
#include <filesystem>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using namespace car;
using namespace car::arrays;
using namespace std;

static bool variable(const Btor2IRNode &n) {
    return n.tag == BTOR2_TAG_input || n.tag == BTOR2_TAG_state;
}

static void inspectArray(const Btor2IR &ir, CoverageMode mode, const char *name, bool full) {
    ArrayOptions opts;
    opts.coverage = mode;
    opts.earlyExpand = false;
    ArrayAbstraction a(ir, opts);
    auto p = a.InitialPrecision();
    if (full) {
        for (const auto &[g, roots] : a.Groups()) p.full.insert(g);
    } else {
        auto initial = a.Build(p);
        RefinementBatch batch;
        for (const auto &[id, r] : a.OriginalReads()) batch.targets.insert({a.ArrayGroup(r.array), r.address, 0});
        p = a.ExtendPrecision(initial, batch).value();
    }
    auto m = a.Build(p);
    const auto &before = m.IR();
    PackageResize resize(before);
    const auto &after = resize.IR();
    // The fixtures have no split ports, and the pass preserves declaration order.
    vector<int64_t> ids;
    for (const auto &n : before.Nodes())
        if (variable(n)) ids.push_back(n.id);
    map<int64_t, unsigned> result;
    for (const auto &n : after.Nodes())
        if (variable(n)) {
            auto id = ids.at(result.size());
            if (before.Node(id).tag != n.tag) throw runtime_error("port tag");
            result[id] = after.Sort(n.sortId).width;
        }
    if (result.size() != ids.size()) throw runtime_error("port count");
    cout << " " << name;
    auto show = [&](const char *kind, int64_t id) {
        cout << " " << kind << "=" << before.Sort(before.Node(id).sortId).width << "->" << result.at(id);
    };
    for (const auto &[target, id] : m.Ports().selector) {
        bool frozen = false;
        for (const auto &n : before.Nodes()) {
            if (n.tag == BTOR2_TAG_init && n.args[0] == id) throw runtime_error("initialized selector");
            if (n.tag == BTOR2_TAG_next && n.args[0] == id && n.args[1] == id) frozen = true;
        }
        if (!frozen) throw runtime_error("non-frozen selector");
        show("selector", id);
    }
    for (const auto &[g, points] : m.Ports().points)
        for (const auto &point : points)
            for (const auto &[root, id] : point.cells) show("cell", id);
    cout << endl;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    for (int i = 1; i < argc; i++) {
        Settings settings;
        settings.aigFilePath = argv[i];
        Log log(0, false);
        WLModel model(settings, log);
        const auto &ir = model.PropertyIR();
        auto name = filesystem::path(argv[i]).stem().string();
        if (ir.HasArrays()) {
            for (auto [mode, label] : {pair{CoverageMode::DC, "dc"}, pair{CoverageMode::GC, "gc"},
                                       pair{CoverageMode::UC, "uc"}, pair{CoverageMode::OC, "oc"}}) {
                cout << name;
                inspectArray(ir, mode, label, name == "three-array");
            }
            continue;
        }
        PackageResize resize(ir);
        cout << name;
        for (const auto &n : resize.IR().Nodes())
            if (variable(n)) cout << " " << n.symbol << "=" << resize.IR().Sort(n.sortId).width;
        cout << endl;
    }
}
