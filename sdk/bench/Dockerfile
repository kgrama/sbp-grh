# SBP vs Stillwater Universal Benchmark Extension Image
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
#
# Build from repository root:
#   docker build -t sbp-universal-bench -f sdk/bench/Dockerfile .
#
# Run:
#   docker run --rm sbp-universal-bench          # test + scalar + simd
#   docker run --rm sbp-universal-bench simd     # AVX2/SSE2 pure-integer SIMD suite
#   docker run --rm sbp-universal-bench scalar   # scalar throughput, range, accuracy, drift
#   docker run --rm sbp-universal-bench test     # C11 SIMD + C++17 wrapper tests
#   docker run --rm sbp-universal-bench plots    # export precision/closure JSON to stdout
#   docker run --rm -it sbp-universal-bench shell
#
# Live-mount local edits without rebuilding:
#   docker run --rm -v "$PWD/sdk/c:/work/sdk/c:ro" sbp-universal-bench simd

# Stage 1: Fetch authentic upstream include/sw/math headers omitted from stillwater/universal:latest
FROM alpine/git:latest AS universal-math
ARG UNIVERSAL_REF=main
RUN git clone --depth 1 --branch "${UNIVERSAL_REF}" --filter=blob:none --sparse \
        https://github.com/stillwater-sc/universal.git /src && \
    git -C /src sparse-checkout set include/sw/math

# Stage 2: Extend official stillwater/universal container with SBP benchmark & test suite
FROM stillwater/universal:latest

ARG SBP_ARCH=native
LABEL org.opencontainers.image.title="sbp-universal-bench" \
      org.opencontainers.image.description="SBP vs Stillwater Universal benchmark extension (zero-float P00F.vadd & pure-integer SIMD)" \
      org.opencontainers.image.licenses="PolyForm-Noncommercial-1.0.0"

USER root

# Supply upstream math headers required by mathlib.hpp, lns, and takum
COPY --from=universal-math /src/include/sw/math /usr/local/include/math

# Copy SBP C/C++17/SIMD SDK and benchmark harness sources
COPY sdk/c/ /opt/sbp-bench/sdk/c/
COPY sdk/bench/ /opt/sbp-bench/bench/

# Pre-build all benchmark and test binaries
RUN set -e; \
    mkdir -p /opt/sbp-bench/bin; \
    chmod +x /opt/sbp-bench/bench/entrypoint.sh; \
    gcc -std=c11 -O3 -march="${SBP_ARCH}" -c /opt/sbp-bench/sdk/c/sbp.c -o /tmp/sbp.o; \
    gcc -std=c11 -O3 -march="${SBP_ARCH}" -c /opt/sbp-bench/sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o; \
    gcc -std=c11 -O3 -march="${SBP_ARCH}" -c /opt/sbp-bench/sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o; \
    gcc -std=c11 -O3 -march="${SBP_ARCH}" -Wall -Wextra -Werror \
        /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /opt/sbp-bench/sdk/c/test_sbp_simd.c -o /opt/sbp-bench/bin/test_sbp_simd -lm; \
    g++ -std=c++17 -O3 -march="${SBP_ARCH}" -Wall -Wextra -Werror -I/opt/sbp-bench/sdk/c \
        /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /opt/sbp-bench/sdk/c/test_sbp.cpp -o /opt/sbp-bench/bin/test_sbp_cpp -lm; \
    g++ -std=c++20 -O3 -march="${SBP_ARCH}" -I/opt/sbp-bench/sdk/c \
        /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /opt/sbp-bench/bench/bench_sbp_universal.cpp -o /opt/sbp-bench/bin/bench_sbp_universal -lm; \
    g++ -std=c++20 -O3 -march="${SBP_ARCH}" -I/opt/sbp-bench/sdk/c \
        /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /opt/sbp-bench/bench/bench_sbp_simd_universal.cpp -o /opt/sbp-bench/bin/bench_sbp_simd_universal -lm; \
    g++ -std=c++20 -fext-numeric-literals -O3 -march="${SBP_ARCH}" -I/opt/sbp-bench/sdk/c \
        /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /opt/sbp-bench/bench/export_universal_plots.cpp -o /opt/sbp-bench/bin/export_universal_plots -lm -lquadmath; \
    g++ -std=c++20 -fext-numeric-literals -O3 -march="${SBP_ARCH}" -I/opt/sbp-bench/sdk/c \
        /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /opt/sbp-bench/bench/export_triad_benchmarks.cpp -o /opt/sbp-bench/bin/export_triad_benchmarks -lm -lquadmath; \
    g++ -std=c++20 -fext-numeric-literals -O3 -march="${SBP_ARCH}" -I/opt/sbp-bench/sdk/c \
        /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /opt/sbp-bench/bench/export_complex_and_l96.cpp -o /opt/sbp-bench/bin/export_complex_and_l96 -lm -lquadmath; \
    rm -f /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o; \
    chown -R stillwater:stillwater /opt/sbp-bench

ENV SBP_ARCH="${SBP_ARCH}"
USER stillwater
WORKDIR /opt/sbp-bench

ENTRYPOINT ["/opt/sbp-bench/bench/entrypoint.sh"]
CMD ["all"]
