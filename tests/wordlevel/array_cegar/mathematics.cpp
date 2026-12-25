// Independent finite checks of the design's Appendix C. A concrete array
// with one-bit elements is a bit mask. No Carat code or solver is linked.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {

void check(bool ok, const char *what) {
    if (!ok) throw std::runtime_error(what);
}

bool bit(int value, int i) { return (value & (1 << i)) != 0; }

struct Store {
    int address;
    bool data;

    int apply(int array) const {
        int mask = 1 << address;
        return data ? array | mask : array & ~mask;
    }
};

using Writes = std::vector<Store>;

int execute(int root, const Writes &writes) {
    for (auto w : writes) root = w.apply(root);
    return root;
}

// Interpret a symbolic read over a write chain from the outside in.
bool read(int root, const Writes &writes, int i) {
    for (auto it = writes.rbegin(); it != writes.rend(); ++it)
        if (it->address == i) return it->data;
    return bit(root, i);
}

void decomposition() {
    std::vector<Writes> sequences(1);
    for (int i = 0; i < 8; ++i) {
        Store first{i / 2, bool(i % 2)};
        sequences.push_back({first});
        for (int j = 0; j < 8; ++j) sequences.push_back({first, {j / 2, bool(j % 2)}});
    }
    int cases = 0, witnesses = 0, inconclusive = 0;
    std::array<int, 5> rows{};
    for (int r = 0; r < 16; ++r)
        for (int s = 0; s < 16; ++s)
            for (const Writes &x : sequences)
                for (const Writes &y : sequences) {
                    ++cases;
                    int left = execute(r, x), right = execute(s, y);
                    int written = 0;
                    bool chi = true;
                    auto strip = [&](const Writes &side, int other, const Writes &rest) {
                        for (auto it = side.rbegin(); it != side.rend(); ++it) {
                            chi &= bit(written, it->address) || it->data == read(other, rest, it->address);
                            written |= 1 << it->address;
                        }
                    };
                    strip(x, s, y);
                    strip(y, r, {});
                    check(chi == (((left ^ right) & written) == 0), "write aliases");
                    bool outside = ((r ^ s) & ~written) == 0;
                    check((left == right) == (chi && outside), "decomposition");

                    // A conflicting abstraction has e opposite to the actual outcome.
                    bool e = left != right;
                    int row = r == s ? (e ? 1 : 0) : (!e ? 2 : !chi ? 3 : 4);
                    ++rows[row];
                    for (int w = 0; w < 4; ++w) {
                        if (r != s && !bit(r ^ s, w)) continue;
                        ++witnesses;
                        bool equal = r == s && chi;
                        bool unequal = !chi || (r != s && !bit(written, w));
                        check(!equal || left == right, "root equality implication");
                        check(!unequal || left != right, "root disequality implication");
                        if (!equal && !unequal) {
                            ++inconclusive;
                            check(r != s && chi && bit(written, w), "lost witness");
                        }
                    }
                }
    check(std::all_of(rows.begin(), rows.end(), [](int n) { return n > 0; }),
          "some conflict rows were never exercised");
    check(cases == 1364224 && witnesses == 3069504 && inconclusive == 285696, "rewrite enumeration");
    std::cout << cases << " write pairs, " << witnesses << " witnesses, " << inconclusive
              << " inconclusive\n";
}

void constants() {
    int cases = 0, protectedBySize = 0, counterexamples = 0;
    for (int size : {2, 4}) {
        int choices = size * 4; // side, address and value of each fresh write
        int allOnes = (1 << size) - 1;
        int sequences = 1;
        for (int k = 0; k <= 4; ++k, sequences *= choices) {
            for (int code = 0; code < sequences; ++code)
                for (int defaults = 0; defaults < 4; ++defaults) {
                    ++cases;
                    int arrays[2] = {bit(defaults, 0) ? allOnes : 0, bit(defaults, 1) ? allOnes : 0};
                    int rest = code;
                    for (int j = 0; j < k; ++j, rest /= choices) {
                        int &target = arrays[rest % 2];
                        target = Store{(rest / 4) % size, bit(rest, 1)}.apply(target);
                    }
                    if (bit(defaults, 0) == bit(defaults, 1)) continue;
                    if (k < size) {
                        ++protectedBySize;
                        check(arrays[0] != arrays[1], "unwritten constant address");
                    } else if (k == size && arrays[0] == arrays[1]) {
                        ++counterexamples;
                    }
                }
        }
    }
    check(cases == 298344 && protectedBySize == 8756 && counterexamples == 784, "constant array enumeration");
    std::cout << cases << " constant cases, " << protectedBySize << " protected by domain size, "
              << counterexamples << " boundary examples\n";
}

// Two-element arrays. A write code 0..3 encodes an address and a bit.
// -1 denotes the unchanged root. The address can occur at either end of
// an edge, even when the write has moved away by the time the arrays differ.
int update(int root, int code) { return code < 0 ? root : Store{code / 2, bool(code % 2)}.apply(root); }

void differenceOrigins() {
    int initial = 0, step = 0, combinational = 0, mixed = 0, inputs = 0;
    int current = 0, previous = 0, fallback = 0;
    for (int z : {0, 1}) {
        auto same = [=](int a, int b) { return bit(a, z) == bit(b, z); };
        auto select = [&](int &cases, std::array<int, 2> now, std::array<int, 2> before, bool mustFindWrite) {
            ++cases;
            int selected = -1;
            for (int t : {1, 0}) {
                for (int code : (t ? now : before)) {
                    if (code < 0 || code / 2 != z) continue;
                    selected = code / 2;
                    (t ? current : previous)++;
                    break;
                }
                if (selected >= 0) break;
            }
            if (selected < 0) {
                check(!mustFindWrite, "difference without a matching write");
                ++fallback;
                selected = z;
            }
            check(selected == z, "difference address mismatch");
        };
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b) {
                for (int i = -1; i < 4; ++i)
                    for (int j = -1; j < 4; ++j) {
                        if (same(update(a, i), update(b, j))) continue;
                        select(initial, {i, j}, {-1, -1}, false);
                        if (same(a, b)) select(step, {-1, -1}, {i, j}, true);
                        // One or two combinational writes on fixed roots.
                        if (j < 0) continue;
                        for (int q = 0; q < 4; ++q) {
                            if (i < 0) {
                                if (same(a, update(b, q))) select(combinational, {i, j}, {-1, q}, true);
                                continue;
                            }
                            for (int p = 0; p < 4; ++p)
                                if (same(update(a, p), update(b, q)))
                                    select(combinational, {i, j}, {p, q}, true);
                            // State update vs. combinational write, both orientations.
                            if (same(a, update(b, q))) select(mixed, {-1, j}, {i, q}, true);
                            if (same(update(a, q), b)) select(mixed, {i, -1}, {q, j}, true);
                        }
                    }
                if (!same(a, b)) continue;
                for (int c = 0; c < 4; ++c)
                    for (int d = 0; d < 4; ++d)
                        if (!same(c, d)) select(inputs, {-1, -1}, {-1, -1}, false);
            }
    }
    check(initial == 400 && step == 128 && combinational == 2016 && mixed == 896 && inputs == 128 &&
              current && previous && fallback,
          "difference origin enumeration");
    std::cout << current + previous + fallback << " difference origins\n";
}

// A set of active corrections is a bit mask. The highest index is tried first.
template <class Replay> int minimize(int active, int n, Replay bad) {
    int trials = 0, old;
    do {
        old = active;
        for (int i = n - 1; i >= 0; --i) {
            if (!bit(active, i)) continue;
            ++trials;
            int trial = active ^ (1 << i);
            if (!bad(trial)) active = trial;
        }
    } while (active != old);
    check(trials <= n * (n + 1) / 2, "trial count");
    check(active && !bad(active), "no progress");
    for (int i = 0; i < n; ++i)
        if (bit(active, i)) check(bad(active ^ (1 << i)), "redundant correction");
    return active;
}

void deletion() {
    int tables = 0;
    for (int n = 1; n <= 4; ++n) {
        int all = (1 << n) - 1;
        // Fix F(0) = 1 and F(all) = 0. Include non-monotone functions.
        for (int table = 1; table < (1 << all); table += 2) {
            ++tables;
            minimize(all, n, [=](int set) { return bit(table, set); });
        }
    }
    check(tables == 16453, "trial truth table enumeration");

    // Section 8.3. Assign indices in two orders to exercise both local minima.
    for (int rs : {0, 2}) {
        int ab = 2 - rs, cd = 1;
        auto bad = [&](int set) {
            bool root = !bit(set, rs);
            bool tentative = !bit(set, ab);
            bool signal = root || !tentative;
            return (tentative && signal) || !bit(set, cd);
        };
        check(minimize(7, 3, bad) == 3, "propagation and independent conflict");
    }
    // Section 8.5. A[0]=0, B[r]=r and both uncorrected ports return 1.
    auto nested = [](int set) {
        bool first = !bit(set, 1);
        bool second = bit(set, 0) ? first : true;
        return first && second;
    };
    check(minimize(3, 2, nested) == 2, "dynamic read address");
    std::cout << tables << " deletion truth tables\n";
}

void initialization() {
    int cases = 0, excluded = 0;
    for (int r = 0; r < 16; ++r)
        for (int s = 0; s < 16; ++s)
            for (int i = 0; i < 4; ++i)
                for (bool u : {false, true})
                    for (bool e : {false, true}) {
                        ++cases;
                        auto signal = [&](bool first, bool equal) {
                            return !first || u == bit(s, i) || !equal;
                        };
                        bool actual = Store{i, u}.apply(r) == s;
                        check(signal(true, actual), "excluded a valid initialization");
                        if (!signal(true, e)) {
                            ++excluded;
                            check(e && !actual, "invalid initial exclusion");
                        }
                        check(signal(false, true), "initial constraint leaked into next frame");
                    }
    check(cases == 4096 && excluded == 1024, "initialization enumeration");
    std::cout << cases << " initialized comparisons, " << excluded << " excluded\n";
}

void alarm() {
    int cases = 0;
    for (int t = 1; t <= 8; ++t)
        for (int values = 1; values < (1 << (t + 1)); values += 2)
            for (bool learned : {false, true}) {
                bool legal = true;
                for (int i = 0; i < t; ++i)
                    if (learned && bit(values, i) && !bit(values, i + 1)) legal = false;
                if (!legal) continue;
                auto bad = [&](int set) {
                    int visible = (1 << t) - 1;
                    return ((values | set) & visible) != visible;
                };
                if (!bad(0)) continue;
                ++cases;
                check(!learned, "alarm possible with persistence");
                int conflicts = (~values) & ((1 << (t + 1)) - 1);
                int chosen = minimize(conflicts, t + 1, bad);
                check(chosen == (conflicts & ((1 << t) - 1)), "alarm correction");
                // Each retained conflict refers to the same symbolic transition.
                check(!bit(chosen, 0), "incorrect initial comparison");
            }
    check(cases == 494, "alarm enumeration");
    std::cout << cases << " alarm traces\n";
}

void signals() {
    enum Kind { Same, Initial, Step };
    enum Witness { None, Valid, Invalid };
    struct Clause {
        Kind kind;
        bool conclusion, now, before;
        Witness witness;
    };
    std::vector<Clause> clauses;
    for (auto kind : {Same, Initial, Step})
        for (bool conclusion : {false, true})
            for (bool now : {false, true})
                for (bool before : {false, true})
                    for (auto w : {None, Valid, Invalid})
                        clauses.push_back({kind, conclusion, now, before, w});

    int cases = 0;
    int count = static_cast<int>(clauses.size());
    for (bool first : {false, true})
        for (bool tentative : {false, true})
            for (bool actual : {false, true})
                for (int a = -1; a < count; ++a)
                    for (int b = -1; b < (a < 0 ? 0 : count); ++b) {
                        ++cases;
                        bool monitors = tentative;
                        bool reference = tentative;
                        for (int index : {a, b}) {
                            if (index < 0) continue;
                            const auto &l = clauses[index];
                            bool h = !first && l.before;
                            bool p = l.now && (l.kind != Initial || first);
                            bool signal = !(l.kind == Step ? h : p) || (l.conclusion == tentative);
                            if (!signal && l.witness != Invalid) monitors = actual;

                            if (l.witness == Invalid || l.conclusion != actual) continue;
                            if (l.kind == Same && l.now) reference = actual;
                            if (l.kind == Initial && first && l.now) reference = actual;
                            if (l.kind == Step && !first && l.before) reference = actual;
                        }
                        check(reference == monitors, "constraint signal propagation");
                    }
    check(cases == 42056, "signal enumeration");
    std::cout << cases << " local monitor assignments\n";
}

} // namespace

int main() {
    try {
        decomposition();
        constants();
        differenceOrigins();
        deletion();
        initialization();
        alarm();
        signals();
    } catch (const std::exception &e) {
        std::cerr << "Finite check failed at " << e.what() << '\n';
        return 1;
    }
}
