#include "array_cegar/ArrayAbstraction.h"

#include <iostream>

int main() {
    using namespace car;
    Btor2IR ir;
    ir.AddSort({1, BTOR2_TAG_SORT_bitvec, 1});
    ir.AddSort({2, BTOR2_TAG_SORT_array, 0, 1, 1});
    ir.AddNode({3, 0, BTOR2_TAG_input, 2});
    ir.AddNode({4, 0, BTOR2_TAG_input, 1});
    ir.AddNode({5, 0, BTOR2_TAG_read, 1, 2, {3, 4}});
    ir.AddNode({6, 0, BTOR2_TAG_bad, 0, 1, {5}});

    ArrayAbstraction model(ir);
    auto build = model.Build(model.InitialPrecision());
    if (build.IR().HasArrays() || !build.Ports().bad || build.Ports().reads.size() != 1) return 1;
    std::cout << "PASS standalone static array build\n";
}
