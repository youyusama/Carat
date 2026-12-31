# Each entry point builds its own prerequisites before running the matching tests.
function(carat_suite target label)
    add_custom_target(${target}
        COMMAND "${CMAKE_CTEST_COMMAND}" -C "$<CONFIG>" --output-on-failure -L "^${label}$"
        WORKING_DIRECTORY "${PROJECT_BINARY_DIR}"
        USES_TERMINAL
        VERBATIM
    )
    if(ARGN)
        add_dependencies(${target} ${ARGN})
    endif()
endfunction()

function(carat_test label name timeout)
    add_test(NAME ${name} COMMAND ${ARGN})
    set_tests_properties(${name} PROPERTIES LABELS ${label} TIMEOUT ${timeout})
endfunction()

function(carat_module_test name source)
    add_executable(${name} ${source})
    if(ARGN)
        target_link_libraries(${name} PRIVATE ${ARGN})
    endif()
    carat_test(module ${name} 120 ${name})
    add_dependencies(check ${name})
endfunction()

carat_suite(check module)
carat_module_test(test_minicore_hints test_minicore_hints.cpp minicore_lib)
target_include_directories(test_minicore_hints PRIVATE ../src/sat/minicore/src)

set(wl ../src/wordlevel)
set(btor ../deps/btor2tools/src)
set(cegar wordlevel/array_cegar)

# Pass all seven objects directly to the link check. Archive extraction, LTO
# or section GC could otherwise hide a dependency on replay or a SAT solver.
add_library(test_array_model OBJECT
    ${wl}/model/Btor2IR.cpp
    ${wl}/BitVector.cpp
    ${btor}/btorsim/btorsimbv.c
    ${btor}/btorsim/btorsimrng.c
    ${wl}/array_cegar/ArrayAbstraction.cpp
    ${wl}/array_cegar/Builder.cpp
    ${wl}/array_cegar/Formula.cpp
)
target_include_directories(test_array_model PUBLIC ${DIRS})
carat_module_test(test_array_static_build ${cegar}/static_build.cpp test_array_model)
foreach(target test_array_model test_array_static_build)
    set_target_properties(${target} PROPERTIES INTERPROCEDURAL_OPTIMIZATION_RELEASE OFF)
    target_compile_options(${target} PRIVATE -fno-lto)
endforeach()
target_link_options(test_array_static_build PRIVATE -fno-lto)
if(NOT APPLE)
    target_link_options(test_array_static_build PRIVATE -Wl,--no-gc-sections)
endif()

add_library(test_wordlevel STATIC
    ${wl}/model/WLBoundedUnroller.cpp
    ${wl}/model/ArrayEqualityEncoder.cpp
    ${wl}/WLSimulator.cpp
    ${wl}/array_cegar/Replay.cpp
    ${wl}/array_cegar/FormulaEvaluation.cpp
    ${wl}/array_cegar/Rewrite.cpp
    ${wl}/array_cegar/Equality.cpp
    ${wl}/array_cegar/ReadReplay.cpp
)
target_link_libraries(test_wordlevel PUBLIC test_array_model)

foreach(name wl_simulator bounded_unroller array_equality_ir array_simplifier)
    carat_module_test(test_${name} wordlevel/test_${name}.cpp test_wordlevel)
endforeach()
# test_array_simplifier includes ArraySimplifier.cpp directly for its dump mode.
target_sources(test_array_simplifier PRIVATE
    ../src/frontend/btor2/Btor2Frontend.cpp ${btor}/btor2parser/btor2parser.c)

carat_module_test(test_array_mathematics ${cegar}/mathematics.cpp)
set(cegar_modules test_array_static_build test_array_mathematics)
foreach(name coverage replay representative rewrite selection)
    carat_module_test(test_array_${name} ${cegar}/${name}.cpp test_wordlevel)
    list(APPEND cegar_modules test_array_${name})
endforeach()

# Integration fixtures use the checker from this build, including the CLI.
add_executable(test_ic3_invariant test_ic3_invariant.cpp)
target_compile_options(test_ic3_invariant PRIVATE -fno-access-control)
target_link_libraries(test_ic3_invariant PRIVATE carat_core)
add_executable(test_stabilizer test_stabilizer.cpp)
target_compile_options(test_stabilizer PRIVATE -fno-access-control)
target_link_libraries(test_stabilizer PRIVATE carat_core)
add_executable(test_memory_bmc_batches wordlevel/test_memory_bmc_batches.cpp)
target_link_libraries(test_memory_bmc_batches PRIVATE carat_core)
# The EMM fixture includes MemoryBMC.cpp to inspect its private CNF encoder.
add_executable(test_emm_encoding wordlevel/test_emm_encoding.cpp
    "$<FILTER:$<TARGET_OBJECTS:carat_core>,EXCLUDE,/MemoryBMC[.]cpp[.]>")
target_link_libraries(test_emm_encoding PRIVATE ${LIBS} minicore_lib)

add_executable(test_array_precision ${cegar}/precision.cpp)
target_compile_options(test_array_precision PRIVATE -fno-access-control)
target_link_libraries(test_array_precision PRIVATE carat_core)
add_executable(test_array_simplify_ir wordlevel/array_simplify/check_ir.cpp)
target_link_libraries(test_array_simplify_ir PRIVATE carat_core)
set(resize "${CMAKE_CURRENT_SOURCE_DIR}/wordlevel/package_resize")
add_executable(test_resize_restore ${resize}/restore.cpp)
add_executable(test_resize_probe ${resize}/probe.cpp)
target_link_libraries(test_resize_restore PRIVATE carat_core)
target_link_libraries(test_resize_probe PRIVATE carat_core)

carat_suite(check-integration integration carat test_stabilizer test_array_precision test_array_simplify_ir
    test_resize_restore test_resize_probe test_ic3_invariant test_memory_bmc_batches test_emm_encoding)
carat_test(integration test_stabilizer 120 test_stabilizer)
carat_test(integration test_memory_bmc_batches 120 test_memory_bmc_batches)
carat_test(integration test_emm_encoding 120 test_emm_encoding)
carat_test(integration test_array_precision 120 test_array_precision
    "${CMAKE_CURRENT_SOURCE_DIR}/${cegar}/models/deadend.btor2")
carat_test(integration test_array_simplify_ir 120 test_array_simplify_ir
    "${CMAKE_CURRENT_SOURCE_DIR}/wordlevel/array_simplify/models")
carat_test(integration test_resize_restore 120 test_resize_restore
    ${resize}/extra/split-copy.btor2 ${resize}/extra/no-next-transfer.btor2 ${resize}/extra/wide-general.btor2)

# Resolve the interpreter only when these suites run. Ignore PYTHONOPTIMIZE so
# that the existing Python assertions stay active, including in Release builds.
set(python python3 -E -B)
set(bin "$<TARGET_FILE:carat>")
carat_test(integration test_bitblast 120 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/wordlevel/test_bitblast.py" ${bin})
carat_test(integration test_ic3_invariant 180 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/test_ic3_invariant.py" ${bin} "$<TARGET_FILE:test_ic3_invariant>")
foreach(alg ic3 fcar)
    carat_test(integration test_${alg}_abstraction 120 ${python}
        "${CMAKE_CURRENT_SOURCE_DIR}/test_local_abstraction.py" ${bin} ${alg})
endforeach()
carat_test(integration test_package_resize 300 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/wordlevel/test_package_resize.py" ${bin} "$<TARGET_FILE:test_resize_probe>")
carat_test(integration test_array_simplify_flags 300 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/wordlevel/test_array_simplify_flags.py" ${bin})
carat_test(integration test_btor2_smoke 120 bash "${CMAKE_CURRENT_SOURCE_DIR}/run_btor2_smoke.sh" ${bin})
carat_test(integration test_wl_memory_bmc 600 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/test_wl_memory_bmc.py" --binary ${bin} --memory-only --random 40)

carat_suite(check-extended extended carat test_resize_probe)
carat_test(extended test_array_differential 900 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/${cegar}/differential.py" ${bin})
carat_test(extended test_array_backends 600 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/${cegar}/backend_fuzz.py" ${bin} --suite mixed --start 320 --stop 325)
carat_test(extended test_multibit_arrays 300 ${python}
    "${CMAKE_CURRENT_SOURCE_DIR}/wordlevel/test_multibit_arrays.py" ${bin})
carat_test(extended test_resize_scalar_fuzz 900 ${python} ${resize}/scalar_fuzz.py ${bin}
    --seeds 640 --probe "$<TARGET_FILE:test_resize_probe>")

# Preserve the original array CEGAR entry point across the three tiers.
set_property(TEST ${cegar_modules} test_array_precision test_array_differential test_array_backends
    APPEND PROPERTY LABELS array-cegar)
carat_suite(check-array-cegar array-cegar ${cegar_modules} test_array_precision carat)
