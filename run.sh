#!/usr/bin/env bash
# Build and run the sbp-universal-bench Docker extension (FROM stillwater/universal:latest).
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IMAGE="${SBP_BENCH_IMAGE:-sbp-universal-bench}"
ARCH="${SBP_ARCH:-native}"
UNIVERSAL_REF="${UNIVERSAL_REF:-main}"
FORCE_BUILD=0
LIVE=0

usage() {
    cat <<'EOF'
Usage: ./run.sh [OPTIONS] [MODE] [ARGS...]

Build (if missing) and run the sbp-universal-bench Docker image extending
stillwater/universal:latest.

Modes (default: all):
  all         Run C11 SIMD + C++17 tests, scalar benchmark, and SIMD benchmark
  test        Run test_sbp_simd and test_sbp_cpp
  scalar      Run scalar throughput, range, accuracy, P00F.vadd drift, overflow
  simd        Run pure-integer AVX2/SSE2 SIMD vs float/double/complex/lns/posit
  plots       Emit precision-profile and 8-bit 256x256 closure JSON to stdout
  triad       Emit 8/16/32/64-bit sqrt/exp/log triad JSON to stdout
  complex_l96 Emit complex-ops (CORDIC/Polar) & forced Lorenz-96 JSON to stdout
  shell       Start an interactive bash shell inside the container (alias: bash)
  build       Build the Docker image only and exit

Options:
  -b, --build         Force rebuilding the Docker image before running
  -l, --live          Mount sdk/c read-only at /work/sdk/c for hot-recompile
      --arch ARCH     Set SBP_ARCH build/compile target (default: native)
      --ref REF       Set stillwater-sc/universal ref for include/sw/math (default: main)
  -h, --help          Show this help message and exit

Environment overrides:
  SBP_BENCH_IMAGE       Docker image tag (default: sbp-universal-bench)
  SBP_ARCH              Target -march value (default: native)
  UNIVERSAL_REF         Upstream universal ref (default: main)
  DOCKER_BUILD_NETWORK  Docker build --network mode (default: host on Linux)
EOF
}

while [ "$#" -gt 0 ]; do
    case "$1" in
        -b|--build)
            FORCE_BUILD=1
            shift
            ;;
        -l|--live)
            LIVE=1
            shift
            ;;
        --arch)
            if [ "$#" -lt 2 ]; then
                echo "Error: --arch requires a value." >&2
                exit 2
            fi
            ARCH="$2"
            shift 2
            ;;
        --ref)
            if [ "$#" -lt 2 ]; then
                echo "Error: --ref requires a value." >&2
                exit 2
            fi
            UNIVERSAL_REF="$2"
            shift 2
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        --)
            shift
            break
            ;;
        -*)
            echo "Error: unknown option: $1" >&2
            usage >&2
            exit 2
            ;;
        *)
            break
            ;;
    esac
done

MODE="${1:-all}"
if [ "$#" -gt 0 ]; then
    shift
fi

case "$MODE" in
    all|test|scalar|simd|plots|triad|complex_l96|shell|bash|build)
        ;;
    *)
        echo "Error: unknown mode: ${MODE}" >&2
        usage >&2
        exit 2
        ;;
esac

build_image() {
    local build_args=(
        -t "${IMAGE}"
        -f "${REPO_ROOT}/sdk/bench/Dockerfile"
        --build-arg "SBP_ARCH=${ARCH}"
        --build-arg "UNIVERSAL_REF=${UNIVERSAL_REF}"
    )
    if [ -n "${DOCKER_BUILD_NETWORK:-}" ]; then
        build_args+=(--network="${DOCKER_BUILD_NETWORK}")
    elif [ "$(uname -s)" = "Linux" ]; then
        build_args+=(--network=host)
    fi
    echo "[run.sh] Building ${IMAGE} (SBP_ARCH=${ARCH}, UNIVERSAL_REF=${UNIVERSAL_REF})..." >&2
    docker build "${build_args[@]}" "${REPO_ROOT}" >&2
}

if [ "$MODE" = "build" ]; then
    build_image
    exit 0
fi

if [ "$FORCE_BUILD" = "1" ] || ! docker image inspect "${IMAGE}" >/dev/null 2>&1; then
    build_image
fi

run_args=(--rm)
if [ "$MODE" = "shell" ] || [ "$MODE" = "bash" ]; then
    if [ -t 0 ] && [ -t 1 ]; then
        run_args+=(-it)
    else
        run_args+=(-i)
    fi
fi

if [ "$LIVE" = "1" ]; then
    run_args+=(-v "${REPO_ROOT}/sdk/c:/work/sdk/c:ro" -v "${REPO_ROOT}/sdk/bench:/work/sdk/bench:ro" -e "SBP_ARCH=${ARCH}")
fi

exec docker run "${run_args[@]}" "${IMAGE}" "${MODE}" "$@"
