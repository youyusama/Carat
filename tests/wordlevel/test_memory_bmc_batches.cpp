#include "MemoryBMC.h"
#include "model/WLModel.h"
#include "WLSimulator.h"
#include "Settings.h"
#include "Log.h"

#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unistd.h>

using namespace car;
static unsigned checks = 0;
static void Check(bool condition, const char *message) {
    ++checks;
    if (!condition) throw std::runtime_error(message);
}
struct File {
    std::string path;
    explicit File(const std::string &body) {
        char name[] = "/tmp/wlbmc-batch-XXXXXX.btor2";
        int fd = mkstemps(name, 6);
        if (fd < 0) throw std::runtime_error("mkstemps");
        close(fd);
        path = name;
        std::ofstream(path) << body;
    }
    ~File() { unlink(path.c_str()); }
};

// A unique bad depth in [0,7]. Reads and array equality exercise both encoders.
static std::string Counter(unsigned target, unsigned kind, unsigned legalThrough) {
    std::string body = R"(1 sort bitvec 1
2 sort bitvec 3
3 sort array 2 1
4 zero 1
5 one 1
6 zero 2
7 one 2
8 state 2
9 init 2 8 6
10 add 2 8 7
11 next 2 8 10
12 constd 2 )" + std::to_string(target) + R"(
13 eq 1 8 12
14 state 3
15 init 3 14 4
16 next 3 14 14
17 input 3
18 eq 1 17 14
19 read 1 14 6
20 eq 1 19 4
21 and 1 13 )" + std::to_string(kind == 2 ? 18 : kind == 1 ? 20 : 5) + R"(
22 constd 2 )" + std::to_string(legalThrough) + R"(
23 ulte 1 8 22
24 constraint 23
25 bad 21
)";
    return body;
}

static void Batches() {
    for (unsigned kind : {0u, 1u, 2u})
    for (bool noCoi : {false, true})
    for (unsigned target : {0u, 1u, 2u, 3u, 5u})
    for (unsigned step : {1u, 2u, 3u, 4u, 9u, std::numeric_limits<unsigned>::max()}) {
        // The bad prefix cannot extend legally past target. A whole-batch
        // constraint conjunction would miss it whenever a batch ends later.
        File file(Counter(target, kind, target));
        Settings settings; settings.aigFilePath = file.path;
        settings.wlDisableCoi = noCoi;
        Log log(0, false); WLModel model(settings, log); MemoryBMC bmc(model, log);
        auto result = bmc.CheckThrough(5, step);
        Check(result.status == MemoryBMC::Status::Counterexample, "batch finds nonextendible bad prefix");
        Check(result.badDepth == target, "SAT endpoint is the real bad depth");
        const unsigned batchFirst = target / step * step;
        Check(result.checkedThrough == (batchFirst ? std::optional<unsigned>(batchFirst - 1) : std::nullopt),
              "only completed UNSAT batches contribute to checkedThrough");
        Check(bmc.GetTrace().steps.size() == target + 1, "trace is truncated before invalid suffix constraints");
        Check(WLSimulator(model.SourceIR()).Verify(bmc.GetTrace()).kind == WLSimulator::VerificationKind::Confirmed,
              "selected prefix verifies against SourceIR");

        result = bmc.CheckThrough(5, 0);
        Check(result.status == MemoryBMC::Status::Unknown && !result.checkedThrough && !result.badDepth,
              "invalid step cannot publish a proof or endpoint");
        Check(bmc.GetTrace().steps.empty(), "a new unsuccessful check clears the old witness");
        if (target) {
            result = bmc.CheckThrough(target - 1, step);
            Check(result.status == MemoryBMC::Status::PrefixSafe && result.checkedThrough == target - 1,
                  "bounds below bad are covered including the final partial batch");
            Check(!result.badDepth && bmc.GetTrace().steps.empty(), "UNSAT has no witness");
        }
    }
    for (unsigned kind : {0u, 1u, 2u})
    for (unsigned step : {1u, 2u, 4u, 16u}) {
        // The constraints fail at the only bad endpoint, which must be excluded.
        File file(Counter(3, kind, 2));
        Settings settings; settings.aigFilePath = file.path;
        Log log(0, false); WLModel model(settings, log); MemoryBMC bmc(model, log);
        const auto result = bmc.CheckThrough(5, step);
        Check(result.status == MemoryBMC::Status::PrefixSafe && result.checkedThrough == 5,
              "constraints must hold at the bad frame itself");
    }
}
int main() {
    try {
        Batches();
        std::cout << "PASS " << checks << " memory BMC batch/endpoint checks\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
