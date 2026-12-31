#include "WLCEGAR.h"
#include "CheckerFactory.h"

#include "Log.h"
#include "Model.h"
#include "model/WLModel.h"
#include "MemoryBMC.h"
#include "WLSimulator.h"
#include "array_cegar/Formula.h"
#include "model/Bitblastor.h"
#include "model/PackageResize.h"

#include <chrono>
#include <cstddef>
#include <exception>
#include <ratio>
#include <stdexcept>
#include <string>
#include <vector>

namespace car {

namespace {
using Clock = std::chrono::steady_clock;
double ElapsedMs(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}
} // namespace

struct WLCEGAR::AbstractionContext {
    explicit AbstractionContext(ArrayAbstraction::BuildResult &&build) : build(std::move(build)) {}
    WordLayout layout;
    ArrayAbstraction::BuildResult build;
    std::unique_ptr<PackageResize> resize;
    // Destroy checker before Model, which owns the AIG; metadata outlives both.
    std::unique_ptr<Model> model;
    std::unique_ptr<BaseAlg> checker;
};

WLCEGAR::WLCEGAR(const Settings &settings, Log &log, WLModel &model)
    : m_settings(settings), m_log(log), m_model(model),
      m_abstraction(model.PropertyIR(), {settings.wlCoverage, settings.wlEqualitySelection,
                                         !settings.wlNoArrayLemmas, !settings.wlNoEarlyExpand,
                                         !settings.wlNoInitialConstantSlots}) {
    if (GetMCAlgorithmProperty(m_settings.alg) != MCAlgorithmProperty::Safety)
        throw std::runtime_error("shared-array CEGAR requires a safety checker");
    if (!m_settings.wlBitblastOutputPath.empty())
        throw std::runtime_error("checking build cannot be used for AIG export");
    m_abstractionContext = BuildAbstractionContext(m_abstraction.InitialPrecision());
}

std::unique_ptr<WLCEGAR::AbstractionContext>
WLCEGAR::BuildAbstractionContext(ArrayAbstraction::Precision precision) {
    const auto start = Clock::now();
    auto context = std::make_unique<AbstractionContext>(m_abstraction.Build(std::move(precision)));
    if (context->build.IR().HasArrays())
        throw std::runtime_error("array abstraction produced an array-valued word-level model");
    if (!m_settings.wlDisablePackageResize)
        context->resize = std::make_unique<PackageResize>(context->build.IR());
    const auto &bitblastIR = context->resize ? context->resize->IR() : context->build.IR();
    auto first = context->build.Ports().first;
    if (first && context->resize) first = context->resize->BooleanState(first);
    auto aig = GenerateWLAig(bitblastIR, context->layout, first);
    if (m_log.Verbosity() >= 1) {
        const auto &snapshot = context->build.Snapshot();
        size_t active = 0;
        for (const auto &[pair, monitors] : context->build.Ports().monitor) active += monitors.size();
        const auto &options = m_abstraction.Options();
        const char *coverage[] = {"dc", "gc", "uc", "oc"};
        m_log.L("word-level abstraction: coverage=", coverage[static_cast<size_t>(options.coverage)],
                " lemmas=", (options.lemmas ? "on" : "off"),
                " selection=", (options.selection == EqualitySelection::Greedy ? "greedy" : "earliest"),
                " early_expand=", (options.earlyExpand ? "on" : "off"), " full_groups=", snapshot.full.size(),
                " registered_lemmas=", snapshot.lemmas.size(), " active_lemmas=", active,
                " prefix_length=", context->build.PrefixLength(), " max_delay=", snapshot.MaxDelay(),
                " guard_states=", context->build.Ports().guardStates, " pairs=", snapshot.pairs.size(),
                " inputs=", aig->num_inputs, " latches=", aig->num_latches, " ands=", aig->num_ands,
                " constraints=", aig->num_constraints,
                " initial_constant_slots=", (options.initialConstantSlots ? "on" : "off"));
    }
    context->model = std::make_unique<Model>(m_settings, m_log, std::move(aig));
    LOG_L(m_log, 1, "word-level model build: ms=", ElapsedMs(start),
          " selectors=", m_abstraction.SelectorCount(context->build),
          " slots=", m_abstraction.SlotCount(context->build));
    context->checker = CreateBitLevelChecker(m_settings, *context->model, m_log);
    if (!context->checker) throw std::runtime_error("word-level CEGAR requires a bit-level checker.");
    return context;
}

WLTrace WLCEGAR::RecoverChoices(const std::vector<std::pair<Cube, Cube>> &trace) const {
    const auto &context = *m_abstractionContext;
    const auto &bitblastIR = context.resize ? context.resize->IR() : context.build.IR();
    auto choices = RecoverWLCheckerChoices(bitblastIR, *context.model->GetAiger(),
                                           context.model->GetEquivalenceMap(),
                                           context.layout, trace, m_settings.wlValidateAigTrace);
    if (context.resize) choices = context.resize->RestoreTrace(choices);
    return choices;
}

WLCEGAR::~WLCEGAR() = default;

unsigned WLCEGAR::MaxDelay() const { return m_abstraction.MaxDelay(m_abstractionContext->build); }

bool WLCEGAR::ReloadModel(const ArrayAbstraction::RefinementBatch &batch) {
    try {
        ArrayAbstraction::Expansions expanded;
        auto precision = m_abstraction.ExtendPrecision(m_abstractionContext->build, batch,
                                                       m_log.Verbosity() >= 1 ? &expanded : nullptr);
        if (!precision) {
            LOG_L(m_log, 0, "word-level refinement failed to add a target, lemma or full group");
            return false;
        }
        auto replacement = BuildAbstractionContext(std::move(*precision));
        if (m_log.Verbosity() >= 2) {
            const auto &next = replacement->build.Snapshot();
            const auto &old = m_abstractionContext->build.Snapshot();
            for (size_t i = old.targets.size(); i < next.targets.size(); ++i) {
                const auto &t = next.targets[i];
                m_log.L("word-level new target group=", t.group, " address=", arrays::DescribeAddress(t.address),
                        " delay=", t.delay);
            }
            for (const auto &lemma : batch.lemmas)
                if (!old.lemmas.count(lemma))
                    m_log.L("word-level lemma group=", lemma.conclusion.group, " ",
                            arrays::DescribeLemma(m_abstraction, lemma));
        }
        for (const auto &[group, reason] : expanded)
            LOG_L(m_log, 1, "word-level full expansion group=", group,
                  " reason=", reason == ArrayAbstraction::ExpansionReason::DCCapacity ? "dc_capacity" : "early_expand");
        m_abstractionContext.swap(replacement);
    } catch (const std::exception &error) {
        LOG_L(m_log, 0, "word-level refinement reload failed: ", error.what());
        return false;
    }
    return true;
}

CheckResult WLCEGAR::Run() {
    using Kind = ArrayAbstraction::AnalysisResult::Kind;
    m_trace = {};
    size_t refinements = 0;
    const char *stage = "checker";
    try {
        while (true) {
            stage = "checker";
            const auto checkerStart = Clock::now();
            const auto res = m_abstractionContext->checker->Run();
            LOG_L(m_log, 1, "word-level checker: ms=", ElapsedMs(checkerStart), " round=", refinements,
                  " result=", res == CheckResult::Unsafe ? "unsafe" : res == CheckResult::Safe ? "safe" : "unknown");
            if (res == CheckResult::Safe) {
                stage = "memory BMC";
                return FinishSafe(m_abstractionContext->build.PrefixLength());
            }
            if (res != CheckResult::Unsafe) return CheckResult::Unknown;

            stage = "simulation/analysis";
            auto trace = m_abstractionContext->checker->GetCexTrace();
            const auto simulationStart = Clock::now();
            m_abstractionContext->model->RestoreTrace(trace);
            const double restoreMs = ElapsedMs(simulationStart);
            const auto recoverStart = Clock::now();
            auto choices = RecoverChoices(trace);
            const double recoverMs = ElapsedMs(recoverStart);
            const auto length = choices.steps.size();
            auto analysis = m_abstraction.AnalyzeCounterexample(
                m_abstractionContext->build, std::move(choices), m_log.Verbosity() >= 2);
            LOG_L(m_log, 1, "word-level greedy: ms=", ElapsedMs(simulationStart),
                  " restore_ms=", restoreMs, " recover_ms=", recoverMs,
                  " replay_ms=", analysis.replayMs, " refine_ms=", analysis.refineMs,
                  " read_corrections=", analysis.readCorrections,
                  " comparison_corrections=", analysis.comparisonCorrections,
                  " retained=", analysis.retained, " trials=", analysis.trials,
                  " simulations=", analysis.simulations, " bad_depth=", length ? std::to_string(length - 1) : "none",
                  " branch=", analysis.kind == Kind::Unknown             ? "unknown"
                              : analysis.kind == Kind::ConcreteCandidate ? "confirmation"
                              : analysis.comparisonCorrections           ? "equality"
                                                                         : "reads");
            for (const auto &detail : analysis.details)
                LOG_L(m_log, 2, "word-level refinement: ", detail);
            if (analysis.kind == Kind::Unknown) {
                LOG_L(m_log, 0, "word-level greedy Unknown: ", analysis.reason);
                return CheckResult::Unknown;
            }
            if (analysis.kind == Kind::ConcreteCandidate) {
                m_model.RestoreSourceTrace(analysis.trace);
                const auto verified = WLSimulator(m_model.SourceIR()).Verify(analysis.trace);
                if (verified.kind != WLSimulator::VerificationKind::Confirmed) {
                    LOG_L(m_log, 0, "word-level SourceIR verification Unknown at frame ", verified.time,
                          " node ", verified.nodeId, ": ", verified.reason);
                    return CheckResult::Unknown;
                }
                m_trace = std::move(analysis.trace);
                LOG_L(m_log, 1, "word-level concrete counterexample confirmed by SourceIR Verify at depth ",
                      m_trace.steps.size() - 1);
                return CheckResult::Unsafe;
            }

            const size_t oldTargets = m_abstractionContext->build.Snapshot().targets.size();
            const size_t oldLemmas = m_abstractionContext->build.Snapshot().lemmas.size();
            if (!ReloadModel(analysis.batch)) return CheckResult::Unknown;
            ++refinements;
            const auto &build = m_abstractionContext->build;
            LOG_L(m_log, 1, "word-level array refinement ", refinements,
                  " targets=", build.Snapshot().targets.size() - oldTargets,
                  " new_lemmas=", build.Snapshot().lemmas.size() - oldLemmas,
                  " selectors=", m_abstraction.SelectorCount(build),
                  " slots=", m_abstraction.SlotCount(build), " max_delay=", MaxDelay());
        }
    } catch (const std::exception &error) {
        LOG_L(m_log, 0, "word-level ", stage, " failed: ", error.what());
        return CheckResult::Unknown;
    }
}

CheckResult WLCEGAR::FinishSafe(unsigned n) {
    if (!n) return CheckResult::Safe;
    // Only DC masks short endpoints. A bounded result can close that gap
    // only after an unbounded proof for the remaining suffix.
    MemoryBMC checker(m_model, m_log);
    LOG_L(m_log, 1, "word-level guard prefix check through ", n - 1);
    const auto start = Clock::now();
    const auto result = checker.CheckThrough(n - 1, n);
    LOG_L(m_log, 1, "word-level guard prefix: ms=", ElapsedMs(start),
          " checked_through=", result.checkedThrough ? std::to_string(*result.checkedThrough) : "none",
          " bad_depth=", result.badDepth ? std::to_string(*result.badDepth) : "none");
    if (result.status == MemoryBMC::Status::Counterexample) {
        // MemoryBMC restores and verifies this trace on SourceIR.
        m_trace = checker.GetTrace();
        return CheckResult::Unsafe;
    }
    if (result.status == MemoryBMC::Status::PrefixSafe && result.checkedThrough &&
        *result.checkedThrough >= n - 1)
        return CheckResult::Safe;
    LOG_L(m_log, 0, "WL memory BMC incomplete: ", result.reason);
    return CheckResult::Unknown;
}

} // namespace car
