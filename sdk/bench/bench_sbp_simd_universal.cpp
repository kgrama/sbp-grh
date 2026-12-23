/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
// Vectorized AVX2 SIMD benchmark: SBP (pure integer, 0 floats) vs
// auto-vectorized IEEE float/double, std::complex<float>, lns<32,23>, posit<32,2>.
//
// Compile inside stillwater/universal:latest:
//   gcc -std=c11 -O3 -march=native -c /work/sdk/c/sbp.c -o /tmp/sbp.o
//   gcc -std=c11 -O3 -march=native -c /work/sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o
//   gcc -std=c11 -O3 -march=native -c /work/sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o
//   g++ -std=c++20 -O3 -march=native -I/work/sdk/c -I/bench/universal_math/include/sw \
//       /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /bench/bench_sbp_simd_universal.cpp -o /tmp/bench_sbp_simd_universal -lm

#include <chrono>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

#include "sbp_simd.h"

#include <universal/number/lns/lns.hpp>
#include <universal/number/posit/posit.hpp>

using namespace sw::universal;

static volatile uint64_t g_sink_u = 0;
static volatile double g_sink_d = 0.0;

struct Row {
    std::string group;
    std::string name;
    std::string op;
    size_t total_ops;
    double sec;
    double gops;
    double ns_op;
};

static std::vector<Row> g_rows;

template <typename Fn>
static void bench_vec(const std::string& group,
                      const std::string& name,
                      const std::string& op,
                      size_t n,
                      size_t iters,
                      Fn&& fn) {
    // Warmup
    fn(std::min<size_t>(iters, 20));
    auto t0 = std::chrono::steady_clock::now();
    fn(iters);
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    double total = double(n) * double(iters);
    double gops = (total / sec) / 1e9;
    double ns = (sec * 1e9) / total;
    g_rows.push_back({group, name, op, n * iters, sec, gops, ns});
}

int main() {
    constexpr size_t N = 4096;
    constexpr size_t ITERS_FAST = 20000; // 81.92M ops
    constexpr size_t ITERS_SLOW = 500;   // 2.048M ops

    alignas(32) static uint8_t  a8[N], b8[N], o8[N], sf8[N];
    alignas(32) static uint16_t a16[N], b16[N], o16[N], sf16[N];
    alignas(32) static uint32_t a32[N], b32[N], o32[N], sf32[N];
    alignas(32) static uint32_t va32[N], vb32[N], p32a[N], p32b[N];
    alignas(32) static uint64_t a64[N], b64[N], o64[N];
    alignas(32) static uint64_t va64[N], vb64[N], p64a[N], p64b[N];
    alignas(32) static float  fa[N], fb[N], fo[N];
    alignas(32) static double da[N], db[N], dfo[N];
    alignas(32) static std::complex<float> ca[N], cb[N], co[N];

    using Lns32 = lns<32, 23, uint32_t>;
    using Pos32 = posit<32, 2>;
    std::vector<Lns32> la(N), lb(N), lo(N);
    std::vector<Pos32> pa(N), pb(N), po(N);

    for (size_t i = 0; i < N; ++i) {
        int d = int(i % 17) - 8;
        a8[i]  = uint8_t(0xC0 + d);          b8[i]  = uint8_t(0xC0 - (d / 2));
        a16[i] = uint16_t(0xC000 + d * 4);   b16[i] = uint16_t(0xC000 - d * 2);
        a32[i] = uint32_t(0xC0000000u + d * 1024);
        b32[i] = uint32_t(0xC0000000u - d * 512);
        va32[i] = uint32_t(0x80000000u + 1000u + (i % 63) * 16u);
        vb32[i] = uint32_t(0x80000000u + 200u + (i % 31) * 8u);
        p32a[i] = uint32_t(sbp_polar_pack(16, 16, 0x8000u + (i & 31u), (i * 13u) & 0xFFFFu));
        p32b[i] = uint32_t(sbp_polar_pack(16, 16, 0x8000u - (i & 15u), (i * 7u) & 0xFFFFu));
        a64[i] = 0xC000000000000000ULL + uint64_t(int64_t(d) * 4096);
        b64[i] = 0xC000000000000000ULL - uint64_t(int64_t(d) * 2048);
        va64[i] = 0x8000000000000000ULL + 1000ULL + (i % 63ULL) * 16ULL;
        vb64[i] = 0x8000000000000000ULL + 200ULL + (i % 31ULL) * 8ULL;
        p64a[i] = sbp_polar_pack(32, 32, 0x80000000ULL + (i & 31ULL), (i * 13ULL));
        p64b[i] = sbp_polar_pack(32, 32, 0x80000000ULL - (i & 15ULL), (i * 7ULL));

        float fv = 1.0f + 0.001f * float(d);
        float gv = 1.0f - 0.0005f * float(d);
        fa[i] = fv; fb[i] = gv;
        da[i] = double(fv); db[i] = double(gv);
        ca[i] = { fv, 0.25f }; cb[i] = { gv, -0.15f };
        la[i] = Lns32(fv); lb[i] = Lns32(gv);
        pa[i] = Pos32(fv); pb[i] = Pos32(gv);
    }

    sbp_format_t f32 = sbp_make_format(SBP_32, SBP_BASE_E);

    // SBP8 (32-wide AVX2)
    bench_vec("SBP8 (32-wide AVX2)", "SBP8", "unit_mul_sat_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp8_unit_mul_sat_n(a8, b8, o8, N, false); g_sink_u ^= o8[k & 255]; }
    });
    bench_vec("SBP8 (32-wide AVX2)", "SBP8", "vadd_sat_n (P00F)", N, ITERS_FAST, [&](size_t it) {
        uint8_t x[N]; (void)x;
        for (size_t k = 0; k < it; ++k) { sbp8_vadd_sat_n(a8, b8, o8, N); g_sink_u ^= o8[k & 255]; }
    });
    bench_vec("SBP8 (32-wide AVX2)", "SBP8", "neg_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp8_neg_n(a8, o8, N); g_sink_u ^= o8[k & 255]; }
    });

    // SBP16 (16-wide AVX2)
    bench_vec("SBP16 (16-wide AVX2)", "SBP16", "unit_mul_sat_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp16_unit_mul_sat_n(a16, b16, o16, N, false); g_sink_u ^= o16[k & 255]; }
    });
    bench_vec("SBP16 (16-wide AVX2)", "SBP16", "vadd_sat_n (P00F)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp16_vadd_sat_n(a16, b16, o16, N); g_sink_u ^= o16[k & 255]; }
    });
    bench_vec("SBP16 (16-wide AVX2)", "SBP16", "neg_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp16_neg_n(a16, o16, N); g_sink_u ^= o16[k & 255]; }
    });

    // SBP32 (8-wide AVX2)
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "unit_mul_sat_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_unit_mul_sat_n(a32, b32, o32, N, false); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "unit_div_sat_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_unit_div_sat_n(a32, b32, o32, N, false); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "unit_mul_n (rebase)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_unit_mul_n(a32, b32, o32, sf32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "vadd_sat_n (P00F)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_vadd_sat_n(va32, vb32, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "vsub_sat_n (P00F)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_vsub_sat_n(va32, vb32, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "vadd_n (rebase)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_vadd_n(va32, vb32, o32, sf32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "neg_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_neg_n(a32, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "gray_encode_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_gray_encode_n(a32, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "polar_mul_n (16:16)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_polar_mul_n(p32a, p32b, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "polar_div_n (16:16)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_polar_div_n(p32a, p32b, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "polar_recip_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_polar_recip_n(p32a, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "polar_rot90_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp32_polar_rot90_n(p32a, o32, N); g_sink_u ^= o32[k & 255]; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "vsum_reduce", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { g_sink_u ^= sbp32_vsum_reduce(&f32, va32, N).word; }
    });
    bench_vec("SBP32 (8-wide AVX2)", "SBP32", "gprod_reduce", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { g_sink_u ^= sbp32_gprod_reduce(&f32, a32, N).word; }
    });

    // SBP64 (4-wide AVX2)
    bench_vec("SBP64 (4-wide AVX2)", "SBP64", "unit_mul_sat_n", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp64_unit_mul_sat_n(a64, b64, o64, N, false); g_sink_u ^= o64[k & 255]; }
    });
    bench_vec("SBP64 (4-wide AVX2)", "SBP64", "vadd_sat_n (P00F)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp64_vadd_sat_n(va64, vb64, o64, N); g_sink_u ^= o64[k & 255]; }
    });
    bench_vec("SBP64 (4-wide AVX2)", "SBP64", "polar_mul_n (32:32)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp64_polar_mul_n(p64a, p64b, o64, N); g_sink_u ^= o64[k & 255]; }
    });
    bench_vec("SBP64 (4-wide AVX2)", "SBP64", "polar_div_n (32:32)", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { sbp64_polar_div_n(p64a, p64b, o64, N); g_sink_u ^= o64[k & 255]; }
    });

    // Baselines (auto-vectorized AVX2 where possible)
    bench_vec("Baselines (AVX2 / SW)", "float[] (HW)", "mul", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) fo[i] = fa[i] * fb[i]; g_sink_d += fo[k & 255]; }
    });
    bench_vec("Baselines (AVX2 / SW)", "float[] (HW)", "div", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) fo[i] = fa[i] / fb[i]; g_sink_d += fo[k & 255]; }
    });
    bench_vec("Baselines (AVX2 / SW)", "float[] (HW)", "add", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) fo[i] = fa[i] + fb[i]; g_sink_d += fo[k & 255]; }
    });
    bench_vec("Baselines (AVX2 / SW)", "double[] (HW)", "mul", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) dfo[i] = da[i] * db[i]; g_sink_d += dfo[k & 255]; }
    });
    bench_vec("Baselines (AVX2 / SW)", "double[] (HW)", "div", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) dfo[i] = da[i] / db[i]; g_sink_d += dfo[k & 255]; }
    });
    bench_vec("Baselines (AVX2 / SW)", "double[] (HW)", "add", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) dfo[i] = da[i] + db[i]; g_sink_d += dfo[k & 255]; }
    });
    bench_vec("Baselines (AVX2 / SW)", "std::complex<float>[]", "mul", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) co[i] = ca[i] * cb[i]; g_sink_d += co[k & 255].real(); }
    });
    bench_vec("Baselines (AVX2 / SW)", "std::complex<float>[]", "div", N, ITERS_FAST, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) co[i] = ca[i] / cb[i]; g_sink_d += co[k & 255].real(); }
    });
    bench_vec("Baselines (AVX2 / SW)", "lns<32,23>[]", "mul", N, ITERS_SLOW, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) lo[i] = la[i] * lb[i]; g_sink_d += double(lo[k & 255]); }
    });
    bench_vec("Baselines (AVX2 / SW)", "lns<32,23>[]", "div", N, ITERS_SLOW, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) lo[i] = la[i] / lb[i]; g_sink_d += double(lo[k & 255]); }
    });
    bench_vec("Baselines (AVX2 / SW)", "lns<32,23>[]", "add", N, ITERS_SLOW / 5, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) lo[i] = la[i] + lb[i]; g_sink_d += double(lo[k & 255]); }
    });
    bench_vec("Baselines (AVX2 / SW)", "posit<32,2>[]", "mul", N, ITERS_SLOW, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) po[i] = pa[i] * pb[i]; g_sink_d += double(po[k & 255]); }
    });
    bench_vec("Baselines (AVX2 / SW)", "posit<32,2>[]", "div", N, ITERS_SLOW, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) po[i] = pa[i] / pb[i]; g_sink_d += double(po[k & 255]); }
    });
    bench_vec("Baselines (AVX2 / SW)", "posit<32,2>[]", "add", N, ITERS_SLOW, [&](size_t it) {
        for (size_t k = 0; k < it; ++k) { for (size_t i = 0; i < N; ++i) po[i] = pa[i] + pb[i]; g_sink_d += double(po[k & 255]); }
    });

    (void)sf8; (void)sf16;
    std::cout << "=== SBP Pure-Integer SIMD Benchmark (ISA=" << SBP_SIMD_ISA_NAME << ", N=" << N << ") ===\n";
    std::string cur;
    for (const auto& r : g_rows) {
        if (r.group != cur) {
            cur = r.group;
            std::cout << "\n### " << cur << "\n";
            std::cout << "| Format | Operation | Gops/s | ns/op | Total Ops |\n";
            std::cout << "|---|---|---:|---:|---:|\n";
        }
        std::cout << "| " << std::left << std::setw(22) << r.name
                  << " | " << std::setw(20) << r.op
                  << " | " << std::right << std::setw(7) << std::fixed << std::setprecision(2) << r.gops
                  << " | " << std::setw(6) << std::setprecision(3) << r.ns_op
                  << " | " << std::setw(10) << r.total_ops << " |\n";
    }
    return 0;
}
