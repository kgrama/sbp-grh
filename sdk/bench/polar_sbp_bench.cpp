// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// Polar SBP (rho, theta) Benchmark — unmodified sdk/c/sbp.h + sdk/c/sbp_domains.h:
//   1. Exact algebraic roundtrips: mul/div/conj/recip (0-ULP in polar coords)
//   2. 100,000-step unit-circle rotation z_{k+1} = z_k * e^{i dtheta}:
//        Polar SBP (rho, theta) vs IEEE float complex vs IEEE double complex
//   3. Throughput (ns/op): Polar SBP32/64 vs IEEE float/double complex mul & div
//   4. 8-lane AVX2 angular ring (sbp32_dom_ang_add_n / sub_n) vs scalar
//
// Build:
//   g++ -O2 -mavx2 -std=gnu++20 -I sdk/c /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o \
//       sdk/bench/polar_sbp_bench.cpp -o /tmp/polar_sbp_bench -lm

#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>

extern "C" {
#include "sbp.h"
#include "sbp_domains.h"
}

static double now_ns() {
    return std::chrono::duration<double, std::nano>(
        std::chrono::steady_clock::now().time_since_epoch()).count();
}

int main() {
    // 1. Exact polar algebraic closure checks on (wr=32, wt=32) and (wr=16, wt=16)
    auto check_closure = [](uint8_t wr, uint8_t wt) -> bool {
        uint64_t rM = 1ULL << (wr - 1);
        uint64_t mask_r = (wr == 64) ? ~0ULL : ((1ULL << wr) - 1ULL);
        uint64_t mask_t = (wt == 64) ? ~0ULL : ((1ULL << wt) - 1ULL);
        uint64_t z1 = sbp_polar_pack(wr, wt, (rM + 1234ULL) & mask_r, 12345ULL & mask_t);
        uint64_t z2 = sbp_polar_pack(wr, wt, (rM + 567ULL)  & mask_r, 54321ULL & mask_t);
        uint64_t pr = sbp_polar_mul(wr, wt, z1, z2);
        uint64_t q  = sbp_polar_div(wr, wt, pr, z2);
        uint64_t cc = sbp_polar_conj(wr, wt, sbp_polar_conj(wr, wt, z1));
        uint64_t rr = sbp_polar_mul(wr, wt, z1, sbp_polar_recip(wr, wt, z1));
        sbp_polar_t ur = sbp_polar_unpack(wr, wt, rr);
        return (q == z1) && (cc == z1) && (ur.rho == rM) && (ur.theta == 0ULL);
    };
    bool exact_32 = check_closure(16, 16);
    bool exact_64 = check_closure(32, 32);

    // 2. 100,000-step unit-circle rotation: |z| drift after N_ROT steps
    const int N_ROT = 100000;
    const double dtheta = 0.0123456789;
    const uint64_t rM32 = 1ULL << 15;
    const uint64_t rM64 = 1ULL << 31;
    uint64_t p32 = sbp_polar_pack(16, 16, rM32, 0);
    uint64_t w32 = sbp_polar_pack(16, 16, rM32, (uint64_t)std::llround(dtheta * 65536.0 / (2.0 * M_PI)));
    uint64_t p64 = sbp_polar_pack(32, 32, rM64, 0);
    uint64_t w64 = sbp_polar_pack(32, 32, rM64, (uint64_t)std::llround(dtheta * 4294967296.0 / (2.0 * M_PI)));

    std::complex<float>  zf(1.0f, 0.0f), wf(std::cos((float)dtheta), std::sin((float)dtheta));
    std::complex<double> zd(1.0, 0.0),   wd(std::cos(dtheta), std::sin(dtheta));

    for (int k = 0; k < N_ROT; ++k) {
        p32 = sbp_polar_mul(16, 16, p32, w32);
        p64 = sbp_polar_mul(32, 32, p64, w64);
        zf *= wf;
        zd *= wd;
    }
    double drift_p32 = (double)((int64_t)sbp_polar_unpack(16, 16, p32).rho - (int64_t)rM32);
    double drift_p64 = (double)((int64_t)sbp_polar_unpack(32, 32, p64).rho - (int64_t)rM64);
    double drift_f32 = std::fabs((double)std::abs(zf) - 1.0);
    double drift_f64 = std::fabs(std::abs(zd) - 1.0);

    // 3. Throughput benchmark (ns/op)
    const int ITERS = 2000000;
    volatile uint64_t sink_u = 0;
    volatile double sink_d = 0.0;

    double t0 = now_ns();
    uint64_t a32 = p32;
    for (int i = 0; i < ITERS; ++i) a32 = sbp_polar_mul(16, 16, a32, w32);
    double t1 = now_ns();
    sink_u ^= a32;
    double ns_p32_mul = (t1 - t0) / ITERS;

    t0 = now_ns();
    uint64_t a64 = p64;
    for (int i = 0; i < ITERS; ++i) a64 = sbp_polar_mul(32, 32, a64, w64);
    t1 = now_ns();
    sink_u ^= a64;
    double ns_p64_mul = (t1 - t0) / ITERS;

    t0 = now_ns();
    std::complex<float> af = zf;
    for (int i = 0; i < ITERS; ++i) af *= wf;
    t1 = now_ns();
    sink_d += (double)af.real();
    double ns_f32_mul = (t1 - t0) / ITERS;

    t0 = now_ns();
    std::complex<double> ad = zd;
    for (int i = 0; i < ITERS; ++i) ad *= wd;
    t1 = now_ns();
    sink_d += ad.real();
    double ns_f64_mul = (t1 - t0) / ITERS;

    t0 = now_ns();
    for (int i = 0; i < ITERS; ++i) a32 = sbp_polar_div(16, 16, a32, w32);
    t1 = now_ns();
    sink_u ^= a32;
    double ns_p32_div = (t1 - t0) / ITERS;

    t0 = now_ns();
    for (int i = 0; i < ITERS; ++i) a64 = sbp_polar_div(32, 32, a64, w64);
    t1 = now_ns();
    sink_u ^= a64;
    double ns_p64_div = (t1 - t0) / ITERS;

    t0 = now_ns();
    for (int i = 0; i < ITERS; ++i) af /= wf;
    t1 = now_ns();
    sink_d += (double)af.real();
    double ns_f32_div = (t1 - t0) / ITERS;

    t0 = now_ns();
    for (int i = 0; i < ITERS; ++i) ad /= wd;
    t1 = now_ns();
    sink_d += ad.real();
    double ns_f64_div = (t1 - t0) / ITERS;

    // 4. AVX2 angular ring throughput (N=1024, 50k iters)
    const size_t N = 1024;
    const int AIT = 50000;
    std::vector<uint32_t> va(N), vb(N), vo(N);
    for (size_t i = 0; i < N; ++i) { va[i] = (uint32_t)(i * 1973u) & 0xFFFFu; vb[i] = (uint32_t)(i * 3191u) & 0xFFFFu; }
    t0 = now_ns();
    for (int k = 0; k < AIT; ++k) { sbp32_dom_ang_add_n(0xFFFFu, va.data(), vb.data(), vo.data(), N); sink_u ^= vo[k & (N - 1)]; }
    t1 = now_ns();
    double ns_ang_add_avx2 = (t1 - t0) / ((double)N * AIT);

    t0 = now_ns();
    for (int k = 0; k < AIT; ++k) { sbp32_dom_ang_sub_n(0xFFFFu, va.data(), vb.data(), vo.data(), N); sink_u ^= vo[k & (N - 1)]; }
    t1 = now_ns();
    double ns_ang_sub_avx2 = (t1 - t0) / ((double)N * AIT);

    std::cout << "{\n"
              << "  \"closure\": {\"polar32_exact\": " << (exact_32 ? "true" : "false")
              << ", \"polar64_exact\": " << (exact_64 ? "true" : "false") << "},\n"
              << "  \"rotation_100k_mag_drift\": {\n"
              << "    \"polar32_rho_lsb_drift\": " << std::fixed << std::setprecision(1) << drift_p32 << ",\n"
              << "    \"polar64_rho_lsb_drift\": " << drift_p64 << ",\n"
              << "    \"ieee_float_mag_drift\": " << std::scientific << std::setprecision(3) << drift_f32 << ",\n"
              << "    \"ieee_double_mag_drift\": " << drift_f64 << "\n"
              << "  },\n"
              << "  \"throughput_ns_per_op\": {\n"
              << "    \"polar32_mul\": " << std::fixed << std::setprecision(3) << ns_p32_mul << ",\n"
              << "    \"polar64_mul\": " << ns_p64_mul << ",\n"
              << "    \"ieee_float_mul\": " << ns_f32_mul << ",\n"
              << "    \"ieee_double_mul\": " << ns_f64_mul << ",\n"
              << "    \"polar32_div\": " << ns_p32_div << ",\n"
              << "    \"polar64_div\": " << ns_p64_div << ",\n"
              << "    \"ieee_float_div\": " << ns_f32_div << ",\n"
              << "    \"ieee_double_div\": " << ns_f64_div << ",\n"
              << "    \"ang_add_avx2_ns_elem\": " << std::setprecision(4) << ns_ang_add_avx2 << ",\n"
              << "    \"ang_sub_avx2_ns_elem\": " << ns_ang_sub_avx2 << "\n"
              << "  }\n"
              << "}\n";
    return (int)((sink_u == 123456789ULL) && (sink_d == 123456789.0));
}
