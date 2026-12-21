# SBP vs Stillwater Universal — Docker Benchmark Extension

Self-contained container extending **`stillwater/universal:latest`** so anyone can verify and benchmark SBP (scalar C11/C++17 + pure-integer SIMD [`sdk/c/sbp_simd.h`](../c/sbp_simd.h)) against `posit`, `lns`, `takum_log`, `cfloat` (`FP8`/`half`/`cfloat<32,8>`), `bfloat16`, and hardware IEEE `float`/`double`.

> The upstream `stillwater/universal:latest` image omits `/usr/local/include/math` (`include/sw/math` from `stillwater-sc/universal`), which `mathlib.hpp`, `lns`, and `takum` require. Stage 1 of [`Dockerfile`](Dockerfile) fetches those exact upstream headers cleanly with a shallow sparse-checkout.

## Quick Start (`./run.sh`)

From the repository root, use [`../../run.sh`](../../run.sh) (auto-builds the image if missing and uses `--network=host` on Linux so `alpine/git` never stalls on bridge DNS):

```bash
./run.sh                         # build (if needed) + test + scalar + simd
./run.sh test                    # test_sbp_simd + test_sbp_cpp
./run.sh scalar                  # throughput, range, accuracy, P00F.vadd drift, overflow
./run.sh simd                    # AVX2/SSE2 pure-integer SIMD vs float/double/complex/lns/posit
./run.sh plots > plot_data.json  # 16/32-bit profiles + 8-bit 256×256 closures
./run.sh shell                   # interactive bash shell inside the container
./run.sh --live simd             # mount sdk/c read-only for zero-rebuild hot-recompile
./run.sh --build --arch x86-64-v3  # force rebuild for portable AVX2 redistribution
```

## Raw Docker Build (from repository root)

```bash
docker build -t sbp-universal-bench -f sdk/bench/Dockerfile .
```

Optional build args:
- `--build-arg SBP_ARCH=x86-64-v3` — build a portable AVX2 image for redistribution (default: `native`).
- `--build-arg UNIVERSAL_REF=main` — pin the `stillwater-sc/universal` tag/branch for `include/sw/math`.

## Run Modes

```bash
# Default: run C11 SIMD + C++17 tests, scalar benchmark, and SIMD benchmark
docker run --rm sbp-universal-bench

# Individual suites
docker run --rm sbp-universal-bench test     # test_sbp_simd + test_sbp_cpp
docker run --rm sbp-universal-bench scalar   # throughput, range, accuracy, P00F.vadd drift, overflow
docker run --rm sbp-universal-bench simd     # AVX2/SSE2 pure-integer SIMD vs float/double/complex/lns/posit
docker run --rm sbp-universal-bench plots > plot_data.json  # 16/32-bit profiles + 8-bit 256×256 closures

# Interactive shell with ucalc, ieee, Universal headers, and /opt/sbp-bench/sdk/c ready
docker run --rm -it sbp-universal-bench shell
```

## Live-Mount Local Edits (Zero Rebuild)

Mount your host `sdk/c` read-only at `/work/sdk/c`; the entrypoint automatically recompiles only the requested suite into `/tmp/sbp-bench-bin/` before running:

```bash
docker run --rm -v "$PWD/sdk/c:/work/sdk/c:ro" sbp-universal-bench simd
docker run --rm -v "$PWD/sdk/c:/work/sdk/c:ro" sbp-universal-bench test
```

If running a pre-built portable image on a newer CPU and you want native tuning without rebuilding:

```bash
docker run --rm -e SBP_REBUILD=1 -e SBP_ARCH=native sbp-universal-bench simd
```

## Files

| File | Purpose |
|---|---|
| [`Dockerfile`](Dockerfile) | Multi-stage extension image `FROM stillwater/universal:latest` |
| [`entrypoint.sh`](entrypoint.sh) | Mode dispatcher (`all`/`test`/`scalar`/`simd`/`plots`/`shell`) + hot-recompile |
| [`bench_sbp_universal.cpp`](bench_sbp_universal.cpp) | Scalar throughput, dynamic range, accuracy, `P00F.vadd` 0-ULP chain, overflow |
| [`bench_sbp_simd_universal.cpp`](bench_sbp_simd_universal.cpp) | Pure-integer AVX2 SIMD vs `float[]`, `double[]`, `std::complex<float>[]`, `lns`, `posit` |
| [`export_universal_plots.cpp`](export_universal_plots.cpp) | Precision-profile & exhaustive 8-bit `256×256` closure JSON exporter |
