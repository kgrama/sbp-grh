#!/usr/bin/env bash
# Entrypoint for sbp-universal-bench (FROM stillwater/universal:latest)
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail

MODE="${1:-all}"
if [ "$#" -gt 0 ]; then
    shift
fi

OPT_ROOT="/opt/sbp-bench"
ARCH="${SBP_ARCH:-native}"
BIN_DIR="${OPT_ROOT}/bin"
SDK_C="${OPT_ROOT}/sdk/c"
BENCH_SRC="${OPT_ROOT}/bench"

# Hot-recompile from live host mount (/work/sdk/c) or when SBP_REBUILD=1
REBUILD=0
if [ -f /work/sdk/c/sbp.c ]; then
    SDK_C="/work/sdk/c"
    REBUILD=1
elif [ "${SBP_REBUILD:-0}" = "1" ]; then
    REBUILD=1
fi
if [ -f /work/sdk/bench/export_universal_plots.cpp ] || [ -f /work/sdk/bench/export_triad_benchmarks.cpp ] || [ -f /work/sdk/bench/export_complex_and_l96.cpp ]; then
    BENCH_SRC="/work/sdk/bench"
    REBUILD=1
fi

if [ "$REBUILD" = "1" ]; then
    BIN_DIR="/tmp/sbp-bench-bin"
    mkdir -p "$BIN_DIR"
    echo "[sbp-universal-bench] Recompiling from ${SDK_C} (-O3 -march=${ARCH})..." >&2
    gcc -std=c11 -O3 -march="${ARCH}" -c "${SDK_C}/sbp.c" -o "${BIN_DIR}/sbp.o"
    gcc -std=c11 -O3 -march="${ARCH}" -c "${SDK_C}/sbp_ieee.c" -o "${BIN_DIR}/sbp_ieee.o"
    gcc -std=c11 -O3 -march="${ARCH}" -c "${SDK_C}/sbp_layers23.c" -o "${BIN_DIR}/sbp_layers23.o"
fi

build_if_needed() {
    local target="$1"
    if [ "$REBUILD" != "1" ]; then
        return 0
    fi
    local objs=("${BIN_DIR}/sbp.o" "${BIN_DIR}/sbp_ieee.o" "${BIN_DIR}/sbp_layers23.o")
    case "$target" in
        test_sbp_simd)
            gcc -std=c11 -O3 -march="${ARCH}" -Wall -Wextra -Werror -I"${SDK_C}" \
                "${objs[@]}" "${SDK_C}/test_sbp_simd.c" -o "${BIN_DIR}/test_sbp_simd" -lm
            ;;
        test_sbp_cpp)
            g++ -std=c++17 -O3 -march="${ARCH}" -Wall -Wextra -Werror -I"${SDK_C}" \
                "${objs[@]}" "${SDK_C}/test_sbp.cpp" -o "${BIN_DIR}/test_sbp_cpp" -lm
            ;;
        bench_sbp_universal)
            g++ -std=c++20 -O3 -march="${ARCH}" -I"${SDK_C}" \
                "${objs[@]}" "${BENCH_SRC}/bench_sbp_universal.cpp" -o "${BIN_DIR}/bench_sbp_universal" -lm
            ;;
        bench_sbp_simd_universal)
            g++ -std=c++20 -O3 -march="${ARCH}" -I"${SDK_C}" \
                "${objs[@]}" "${BENCH_SRC}/bench_sbp_simd_universal.cpp" -o "${BIN_DIR}/bench_sbp_simd_universal" -lm
            ;;
        export_universal_plots)
            g++ -std=c++20 -fext-numeric-literals -O3 -march="${ARCH}" -I"${SDK_C}" \
                "${objs[@]}" "${BENCH_SRC}/export_universal_plots.cpp" -o "${BIN_DIR}/export_universal_plots" -lm -lquadmath
            ;;
        export_triad_benchmarks)
            g++ -std=c++20 -fext-numeric-literals -O3 -march="${ARCH}" -I"${SDK_C}" \
                "${objs[@]}" "${BENCH_SRC}/export_triad_benchmarks.cpp" -o "${BIN_DIR}/export_triad_benchmarks" -lm -lquadmath
            ;;
        export_complex_and_l96)
            g++ -std=c++20 -fext-numeric-literals -O3 -march="${ARCH}" -I"${SDK_C}" \
                "${objs[@]}" "${BENCH_SRC}/export_complex_and_l96.cpp" -o "${BIN_DIR}/export_complex_and_l96" -lm -lquadmath
            ;;
    esac
}

run_test() {
    build_if_needed test_sbp_simd
    build_if_needed test_sbp_cpp
    "${BIN_DIR}/test_sbp_simd"
    "${BIN_DIR}/test_sbp_cpp"
}

run_scalar() {
    build_if_needed bench_sbp_universal
    "${BIN_DIR}/bench_sbp_universal"
}

run_simd() {
    build_if_needed bench_sbp_simd_universal
    "${BIN_DIR}/bench_sbp_simd_universal"
}

run_plots() {
    build_if_needed export_universal_plots
    "${BIN_DIR}/export_universal_plots"
}

run_triad() {
    build_if_needed export_triad_benchmarks
    "${BIN_DIR}/export_triad_benchmarks"
}

run_complex_l96() {
    build_if_needed export_complex_and_l96
    "${BIN_DIR}/export_complex_and_l96"
}

case "$MODE" in
    all)
        run_test
        echo
        run_scalar
        echo
        run_simd
        ;;
    test)
        run_test
        ;;
    scalar)
        run_scalar
        ;;
    simd)
        run_simd
        ;;
    plots)
        run_plots
        ;;
    triad)
        run_triad
        ;;
    complex_l96)
        run_complex_l96
        ;;
    shell|bash)
        exec /bin/bash "$@"
        ;;
    *)
        echo "Usage: sbp-universal-bench [all|test|scalar|simd|plots|triad|complex_l96|shell]" >&2
        exit 2
        ;;
esac
