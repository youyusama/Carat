// Direct IR and source-choice checks from the COI / simplification regression.
#include "Log.h"
#include "WLSimulator.h"
#include "array_cegar/ArrayAbstraction.h"
#include "model/WLModel.h"

#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <stdexcept>

using namespace car;

static size_t CountComparisons(const Btor2IR &ir) {
    size_t count = 0;
    for (const auto &n : ir.Nodes())
        if ((n.tag == BTOR2_TAG_eq || n.tag == BTOR2_TAG_neq) &&
            ir.Sort(ir.Node(std::abs(n.args[0])).sortId).tag == BTOR2_TAG_SORT_array)
            ++count;
    return count;
}

static void CheckCollision(const std::filesystem::path &path, int64_t unused, size_t frames) {
    Settings settings;
    settings.aigFilePath = path.string();
    Log log(0, false);
    WLModel model(settings, log);
    const auto &source = model.SourceIR();
    const auto &property = model.PropertyIR();
    if (&property != &model.PropertyIR()) throw std::runtime_error("property IR was not cached");
    if (CountComparisons(property) != ArrayAbstraction(property).Comparisons().size())
        throw std::runtime_error("comparison was lost during abstraction");

    const auto &input = source.Node(unused);
    if (input.tag != BTOR2_TAG_input || source.Sort(input.sortId).tag != BTOR2_TAG_SORT_array)
        throw std::runtime_error("expected unused source array input");
    for (const auto &n : property.Nodes())
        if (n.id == unused) throw std::runtime_error("a property node reused the removed source input ID");

    // These fixtures admit the all-zero choices. Leave the removed inputs
    // entirely unspecified so RestoreSourceTrace has to recover them.
    WLTrace choices;
    choices.steps.resize(frames);
    model.RestoreSourceTrace(choices);
    for (const auto &step : choices.steps)
        if (!step.arrayInputValues.count(unused)) throw std::runtime_error("missing recovered array input");
    auto result = WLSimulator(source).Verify(choices);
    if (result.kind != WLSimulator::VerificationKind::Confirmed)
        throw std::runtime_error("source replay failed: " + result.reason);
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const std::filesystem::path models(argv[1]);
    try {
        CheckCollision(models / "minimal-id-collision.btor2", 9, 1);
        CheckCollision(models / "id-collision.btor2", 22, 2);
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
