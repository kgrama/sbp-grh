/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
// Comprehensive benchmark comparing SBP (C11 + C++17 SDK) against
// Stillwater Universal Numbers Library inside stillwater/universal container.
//
// Compile inside container:
//   gcc -std=c11 -O3 -march=native -c /work/sdk/c/sbp.c -o /bench/sbp.o
//   gcc -std=c11 -O3 -march=native -c /work/sdk/c/sbp_ieee.c -o /bench/sbp_ieee.o
//   gcc -std=c11 -O3 -march=native -c /work/sdk/c/sbp_layers23.c -o /bench/sbp_layers23.o
//   g++ -std=c++20 -O3 -march=native -I/work/sdk/c /bench/sbp.o /bench/sbp_ieee.o /bench/sbp_layers23.o /bench/bench_sbp_universal.cpp -o /bench/bench_sbp_universal -lm

#include <algorithm>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

#include "sbp.h"
#include "sbp.hpp"

#include <universal/benchmark/performance_runner.hpp>
#include <universal/number/bfloat16/bfloat16.hpp>
#include <universal/number/cfloat/cfloat.hpp>
#include <universal/number/lns/lns.hpp>
#include <universal/number/posit/posit.hpp>
#include <universal/number/takum/takum.hpp>

using namespace sw::universal;

// Anti-DCE volatile sinks
static volatile uint64_t g_sink_u64 = 0;
static volatile double g_sink_f64 = 0.0;

struct BenchRow {
    std::string group;
    std::string name;
    std::string op;
    size_t ops;
    double seconds;
    double mops;
    double ns_per_op;
};

static std::vector<BenchRow> g_rows;

template <typename Fn>
static void run_bench(const std::string& group,
                      const std::string& name,
                      const std::string& op,
                      size_t ops,
                      Fn&& fn) {
    // Warmup
    fn(std::min<size_t>(ops / 20, 100000));
    auto t0 = std::chrono::steady_clock::now();
    fn(ops);
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    double mops = (static_cast<double>(ops) / sec) / 1e6;
    double ns = (sec * 1e9) / static_cast<double>(ops);
    g_rows.push_back({group, name, op, ops, sec, mops, ns});
}

// ---------- Universal workloads (using PerformanceRunner convention) ----------

template <typename Scalar>
static void bench_univ_binop(const std::string& group, const std::string& name, const std::string& op, size_t ops, int kind) {
    run_bench(group, name, op, ops, [kind](size_t n) {
        Scalar data[2] = { kind == 2 ? Scalar(0.25) : Scalar(0.99999),
                           kind == 2 ? Scalar(-0.25) : Scalar(1.00001) };
        if (kind != 2 && (double(data[0]) == 1.0 || double(data[0]) == 0.0)) data[0] = Scalar(0.98);
        if (kind != 2 && (double(data[1]) == 1.0 || double(data[1]) == 0.0)) data[1] = Scalar(1.02);
        Scalar b = Scalar(1.0625);
        for (size_t i = 0; i < n; ++i) b = (kind == 0) ? (b * data[i & 1]) : (kind == 1) ? (b / data[i & 1]) : (b + data[i & 1]);
        g_sink_f64 = double(b);
    });
}
template <typename Scalar> static void bench_univ_mul(const std::string& g, const std::string& n, size_t o)    { bench_univ_binop<Scalar>(g, n, "mul (linear/real)", o, 0); }
template <typename Scalar> static void bench_univ_div(const std::string& g, const std::string& n, size_t o)    { bench_univ_binop<Scalar>(g, n, "div (linear/real)", o, 1); }
template <typename Scalar> static void bench_univ_addsub(const std::string& g, const std::string& n, size_t o) { bench_univ_binop<Scalar>(g, n, "add (linear/real)", o, 2); }

template <typename Scalar>
static void bench_complex_op(const std::string& group, const std::string& name, const std::string& op, size_t ops, bool is_div) {
    run_bench(group, name, op, ops, [is_div](size_t n) {
        std::complex<Scalar> data[2] = { { Scalar(0.9999), Scalar(0.01414) }, { Scalar(0.9999), Scalar(-0.01414) } };
        std::complex<Scalar> z{ Scalar(1.0), Scalar(0.25) };
        for (size_t i = 0; i < n; ++i) z = is_div ? (z / data[i & 1]) : (z * data[i & 1]);
        g_sink_f64 = double(z.real()) + double(z.imag());
    });
}
template <typename Scalar> static void bench_complex_mul(const std::string& g, const std::string& n, size_t o) { bench_complex_op<Scalar>(g, n, "complex mul", o, false); }
template <typename Scalar> static void bench_complex_div(const std::string& g, const std::string& n, size_t o) { bench_complex_op<Scalar>(g, n, "complex div", o, true); }

// ---------- SBP workloads ----------

template <typename Scalar>
static void bench_univ_mda(const std::string& g, const std::string& n, size_t om, size_t od, size_t oa) {
    if (om) bench_univ_mul<Scalar>(g, n, om);
    if (od) bench_univ_div<Scalar>(g, n, od);
    if (oa) bench_univ_addsub<Scalar>(g, n, oa);
}

static void bench_sbp_tier(const std::string& group,
                           const std::string& label,
                           sbp_preset_t preset,
                           size_t ops) {
    sbp_format_t f = sbp_make_format(preset, SBP_BASE_E);

    run_bench(group, label, "unit_mul (log-disp)", ops, [f](size_t n) {
        uint64_t data[2] = { f.one - 1ULL, f.one + 1ULL };
        uint64_t b = f.one + 1ULL;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_unit_mul(&f, b, data[i & 1]).word;
        }
        g_sink_u64 = b;
    });

    run_bench(group, label, "unit_mul_sat", ops, [f](size_t n) {
        uint64_t data[2] = { f.one - 1ULL, f.one + 1ULL };
        uint64_t b = f.one + 1ULL;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_unit_mul_sat(&f, b, data[i & 1]);
        }
        g_sink_u64 = b;
    });

    run_bench(group, label, "unit_div (log-disp)", ops, [f](size_t n) {
        uint64_t data[2] = { f.one - 1ULL, f.one + 1ULL };
        uint64_t b = f.one + 1ULL;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_unit_div(&f, b, data[i & 1]).word;
        }
        g_sink_u64 = b;
    });

    run_bench(group, label, "log_offset_add (P00F)", ops, [f](size_t n) {
        uint64_t step = f.msb + 1ULL;
        uint64_t data[2] = { step, sbp_neg(&f, step) };
        uint64_t b = f.msb + 1ULL;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_log_offset_add(&f, b, data[i & 1]).word;
        }
        g_sink_u64 = b;
    });

    run_bench(group, label, "log_offset_add_sat", ops, [f](size_t n) {
        uint64_t step = f.msb + 1ULL;
        uint64_t data[2] = { step, sbp_neg(&f, step) };
        uint64_t b = f.msb + 1ULL;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_log_offset_add_sat(&f, b, data[i & 1]);
        }
        g_sink_u64 = b;
    });

    run_bench(group, label, "log_offset_sub (P00F)", ops, [f](size_t n) {
        uint64_t step = f.msb + 1ULL;
        uint64_t data[2] = { step, sbp_neg(&f, step) };
        uint64_t b = f.msb + 1ULL;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_log_offset_sub(&f, b, data[i & 1]).word;
        }
        g_sink_u64 = b;
    });

    run_bench(group, label, "log_offset_sub_sat", ops, [f](size_t n) {
        uint64_t step = f.msb + 1ULL;
        uint64_t data[2] = { step, sbp_neg(&f, step) };
        uint64_t b = f.msb + 1ULL;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_log_offset_sub_sat(&f, b, data[i & 1]);
        }
        g_sink_u64 = b;
    });

    run_bench(group, label, "wline_add (mod ring)", ops, [f](size_t n) {
        uint64_t data[2] = { 1ULL, f.mask };
        uint64_t b = f.one;
        for (size_t i = 0; i < n; ++i) {
            b = sbp_wline_add(f.width, 0ULL, b, data[i & 1]);
        }
        g_sink_u64 = b;
    });

    run_bench(group, label + " (sbp::Word)", "operator* (log-disp)", ops, [f](size_t n) {
        sbp::Word data[2] = { sbp::Word(f, f.one - 1ULL), sbp::Word(f, f.one + 1ULL) };
        sbp::Word b(f, f.one + 1ULL);
        for (size_t i = 0; i < n; ++i) {
            b = b * data[i & 1];
        }
        g_sink_u64 = b.bits;
    });

    run_bench(group, label + " (sbp::Word)", "operator+ (P00F)", ops, [f](size_t n) {
        uint64_t step = f.msb + 1ULL;
        sbp::Word data[2] = { sbp::Word(f, step), sbp::Word(f, sbp_neg(&f, step)) };
        sbp::Word b(f, step);
        for (size_t i = 0; i < n; ++i) {
            b = b + data[i & 1];
        }
        g_sink_u64 = b.bits;
    });
}

static void bench_sbp_polar(const std::string& group,
                            const std::string& label,
                            uint8_t wr,
                            uint8_t wt,
                            size_t ops) {
    uint64_t r1 = (1ULL << (wr - 1)) + 1ULL;
    uint64_t r2 = (1ULL << (wr - 1)) - 1ULL;
    uint64_t t1 = 3ULL;
    uint64_t t2 = (1ULL << wt) - 3ULL;
    uint64_t d0 = sbp_polar_pack(wr, wt, r1, t1);
    uint64_t d1 = sbp_polar_pack(wr, wt, r2, t2);
    uint64_t z0 = sbp_polar_pack(wr, wt, r1, 1ULL);

    run_bench(group, label, "polar_mul", ops, [wr, wt, d0, d1, z0](size_t n) {
        uint64_t data[2] = { d0, d1 };
        uint64_t z = z0;
        for (size_t i = 0; i < n; ++i) z = sbp_polar_mul(wr, wt, z, data[i & 1]);
        g_sink_u64 = z;
    });
    run_bench(group, label, "polar_div", ops, [wr, wt, d0, d1, z0](size_t n) {
        uint64_t data[2] = { d0, d1 };
        uint64_t z = z0;
        for (size_t i = 0; i < n; ++i) z = sbp_polar_div(wr, wt, z, data[i & 1]);
        g_sink_u64 = z;
    });
    run_bench(group, label, "polar_recip", ops, [wr, wt, z0](size_t n) {
        uint64_t z = z0;
        for (size_t i = 0; i < n; ++i) z = sbp_polar_recip(wr, wt, z);
        g_sink_u64 = z;
    });
    run_bench(group, label, "polar_rot90", ops, [wr, wt, z0](size_t n) {
        uint64_t z = z0;
        for (size_t i = 0; i < n; ++i) z = sbp_polar_rot90(wr, wt, z);
        g_sink_u64 = z;
    });
}

// ---------- Accuracy & Dynamic Range Helpers ----------

template <typename Scalar>
static void print_range_row(const std::string& label, Scalar minp, Scalar maxp) {
    double mn = double(minp);
    double mx = double(maxp);
    double decades = (mn > 0.0 && std::isfinite(mx)) ? std::log10(mx / mn) : std::numeric_limits<double>::quiet_NaN();
    double mn_exp = (mn > 0.0) ? std::log10(mn) : -std::numeric_limits<double>::infinity();
    double mx_exp = std::isfinite(mx) ? std::log10(mx) : std::numeric_limits<double>::infinity();
    std::cout << "| " << std::left << std::setw(22) << label
              << " | 10^" << std::right << std::setw(7) << std::fixed << std::setprecision(2) << mn_exp
              << " | 10^" << std::setw(7) << mx_exp
              << " | " << std::setw(9) << decades << " |\n";
}

static void print_sbp_range_row(const std::string& label, sbp_preset_t preset, sbp_base_t base) {
    sbp_format_t f = sbp_make_format(preset, base);
    double mn_exp = sbp_log10(&f, f.smallest_pos, f.base.ln_base);
    double mx_exp = sbp_log10(&f, f.largest_pos, f.base.ln_base);
    double decades = mx_exp - mn_exp;
    std::cout << "| " << std::left << std::setw(22) << label
              << " | 10^" << std::right << std::setw(7) << std::fixed << std::setprecision(2) << mn_exp
              << " | 10^" << std::setw(7) << mx_exp
              << " | " << std::setw(9) << decades << " |\n";
}

struct AccResult {
    std::string label;
    size_t in_range;
    size_t total;
    double max_rel;
    double mean_rel;
};

template <typename Scalar>
static AccResult eval_accuracy_univ(const std::string& label, const std::vector<double>& xs) {
    double max_r = 0.0, sum_r = 0.0;
    size_t ok = 0;
    for (double x : xs) {
        Scalar v = Scalar(x);
        double back = double(v);
        if (!std::isfinite(back) || back <= 0.0) continue;
        double rel = std::abs(back - x) / x;
        max_r = std::max(max_r, rel);
        sum_r += rel;
        ++ok;
    }
    return { label, ok, xs.size(), max_r, ok ? sum_r / double(ok) : 0.0 };
}

static AccResult eval_accuracy_sbp(const std::string& label,
                                   sbp_preset_t preset,
                                   sbp_base_t base,
                                   const std::vector<double>& xs) {
    sbp_format_t f = sbp_make_format(preset, base);
    double max_r = 0.0, sum_r = 0.0;
    size_t ok = 0;
    for (double x : xs) {
        uint64_t w = sbp_from_double(&f, x, f.base.ln_base);
        sbp_class_t c = sbp_classify(&f, w);
        if (c != SBP_CLS_FINITE_POS) continue;
        double back = sbp_to_double(&f, w, f.base.ln_base);
        if (!std::isfinite(back) || back <= 0.0) continue;
        double rel = std::abs(back - x) / x;
        max_r = std::max(max_r, rel);
        sum_r += rel;
        ++ok;
    }
    return { label, ok, xs.size(), max_r, ok ? sum_r / double(ok) : 0.0 };
}

static void print_acc_table(const std::string& title, const std::vector<AccResult>& results) {
    std::cout << "\n### " << title << "\n";
    std::cout << "| Format | InRange | Max Rel Err | Mean Rel Err |\n";
    std::cout << "|---|---:|---:|---:|\n";
    for (const auto& r : results) {
        std::cout << "| " << std::left << std::setw(20) << r.label
                  << " | " << std::right << r.in_range << "/" << r.total
                  << " | " << std::scientific << std::setprecision(3) << r.max_rel
                  << " | " << r.mean_rel << " |\n";
    }
}

static std::vector<double> make_log_grid(double lo, double hi, size_t count) {
    std::vector<double> xs;
    xs.reserve(count);
    double l0 = std::log(lo), l1 = std::log(hi);
    for (size_t i = 0; i < count; ++i) {
        double t = double(i) / double(count - 1);
        xs.push_back(std::exp(l0 + t * (l1 - l0)));
    }
    return xs;
}

template <typename Scalar>
static void eval_chain_univ(const std::string& label, const std::vector<double>& factors, long double exact) {
    Scalar acc = Scalar(1.0);
    bool finite = true;
    for (size_t i = 0; i < factors.size(); ++i) {
        Scalar f = Scalar(factors[i]);
        if (i % 2 == 0) acc = acc * f;
        else acc = acc / f;
        double dv = double(acc);
        if (!std::isfinite(dv) || dv <= 0.0) { finite = false; break; }
    }
    double val = double(acc);
    double rel = finite ? std::abs(double(static_cast<long double>(val) - exact) / double(exact)) : 1.0;
    std::cout << "| " << std::left << std::setw(22) << label
              << " | " << (finite ? "finite" : "INF/0 ")
              << " | " << std::scientific << std::setprecision(3) << rel << " |\n";
}

static void eval_chain_sbp(const std::string& label,
                           sbp_preset_t preset,
                           sbp_base_t base,
                           const std::vector<double>& factors,
                           long double exact) {
    sbp_format_t f = sbp_make_format(preset, base);
    uint64_t acc = f.one;
    uint64_t rebased_count = 0;
    for (size_t i = 0; i < factors.size(); ++i) {
        uint64_t fw = sbp_from_double(&f, factors[i], f.base.ln_base);
        sbp_op_result_t r = (i % 2 == 0) ? sbp_unit_mul(&f, acc, fw) : sbp_unit_div(&f, acc, fw);
        if (r.rebased) {
            ++rebased_count;
            f = r.fmt;
        }
        acc = r.word;
    }
    double val = sbp_to_double(&f, acc, f.base.ln_base);
    bool finite = (sbp_classify(&f, acc) == SBP_CLS_FINITE_POS && std::isfinite(val));
    double rel = finite ? std::abs(double(static_cast<long double>(val) - exact) / double(exact)) : 1.0;
    std::cout << "| " << std::left << std::setw(22) << label
              << " | " << (finite ? "finite" : "INF/0 ")
              << " | " << std::scientific << std::setprecision(3) << rel
              << " (rebases=" << rebased_count << ") |\n";
}

int main() {
    using Posit8_0  = posit<8, 0>;
    using Posit8_2  = posit<8, 2>;
    using Posit16_2 = posit<16, 2>;
    using Posit32_2 = posit<32, 2>;
    using Posit64_2 = posit<64, 2>;

    using Lns8_4    = lns<8, 4, uint8_t>;
    using Lns16_8   = lns<16, 8, uint16_t>;
    using Lns32_23  = lns<32, 23, uint32_t>;
    using Lns64_52  = lns<64, 52, uint64_t>;

    using Fp8e4m3   = cfloat<8, 4, uint8_t, true, true, false>;
    using Fp32Soft  = cfloat<32, 8, uint32_t, true, false, false>;

    using TakumLog16 = takum_log<16, 3, uint16_t>;
    using TakumLog32 = takum_log<32, 3, uint32_t>;

    const size_t OPS_FAST = 10'000'000;
    const size_t OPS_MED  = 2'000'000;
    const size_t OPS_SLOW = 500'000;

    std::cout << "=== SBP vs Stillwater Universal Numbers Benchmark ===\n";
    std::cout << "Compiler: GCC " << __VERSION__ << " | C++20 | -O3 -march=native\n\n";

    // Optional Universal PerformanceRunner sample lines (canonical format)
    std::cout << "## 0. Universal PerformanceRunner Reference Lines\n";
    PerformanceRunner("posit<16,2>  mul", MultiplicationWorkload<Posit16_2>, OPS_MED);
    PerformanceRunner("lns<16,8>    mul", MultiplicationWorkload<Lns16_8>, OPS_MED);
    PerformanceRunner("half         mul", MultiplicationWorkload<half>, OPS_MED);
    PerformanceRunner("bfloat16     mul", MultiplicationWorkload<bfloat16>, OPS_MED);
    PerformanceRunner("posit<32,2>  mul", MultiplicationWorkload<Posit32_2>, OPS_MED);
    PerformanceRunner("float        mul", MultiplicationWorkload<float>, OPS_FAST);
    PerformanceRunner("double       mul", MultiplicationWorkload<double>, OPS_FAST);

    // ---------- Section 1: Throughput ----------
    bench_sbp_tier("8-bit", "SBP8", SBP_8, OPS_FAST);
    bench_univ_mda<Posit8_0>("8-bit", "posit<8,0>", OPS_MED, OPS_MED, OPS_MED);
    bench_univ_mda<Posit8_2>("8-bit", "posit<8,2>", OPS_MED, OPS_MED, OPS_MED);
    bench_univ_mda<Lns8_4>("8-bit", "lns<8,4>", OPS_MED, OPS_MED, OPS_SLOW);
    bench_univ_mda<Fp8e4m3>("8-bit", "cfloat<8,4> (FP8)", OPS_MED, OPS_MED, OPS_MED);

    bench_sbp_tier("16-bit", "SBP16", SBP_16, OPS_FAST);
    bench_univ_mda<Posit16_2>("16-bit", "posit<16,2>", OPS_MED, OPS_MED, OPS_MED);
    bench_univ_mda<Lns16_8>("16-bit", "lns<16,8>", OPS_MED, OPS_MED, OPS_SLOW);
    bench_univ_mda<TakumLog16>("16-bit", "takum_log<16,3>", OPS_MED, OPS_MED, 0);
    bench_univ_mda<half>("16-bit", "half (cfloat<16,5>)", OPS_MED, OPS_MED, OPS_MED);
    bench_univ_mda<bfloat16>("16-bit", "bfloat16", OPS_MED, OPS_MED, OPS_MED);

    bench_sbp_tier("32-bit", "SBP32", SBP_32, OPS_FAST);
    bench_univ_mda<Posit32_2>("32-bit", "posit<32,2>", OPS_MED, OPS_MED, OPS_MED);
    bench_univ_mda<Lns32_23>("32-bit", "lns<32,23>", OPS_MED, OPS_MED, OPS_SLOW);
    bench_univ_mda<TakumLog32>("32-bit", "takum_log<32,3>", OPS_MED, OPS_MED, 0);
    bench_univ_mda<Fp32Soft>("32-bit", "cfloat<32,8>", OPS_MED, OPS_MED, OPS_MED);
    bench_univ_mda<float>("32-bit", "IEEE float (HW)", OPS_FAST, OPS_FAST, OPS_FAST);

    bench_sbp_tier("64-bit", "SBP64", SBP_64, OPS_FAST);
    bench_univ_mda<Posit64_2>("64-bit", "posit<64,2>", OPS_SLOW, OPS_SLOW, OPS_SLOW);
    bench_univ_mda<Lns64_52>("64-bit", "lns<64,52>", OPS_SLOW, OPS_SLOW, OPS_SLOW / 5);
    bench_univ_mda<double>("64-bit", "IEEE double (HW)", OPS_FAST, OPS_FAST, OPS_FAST);

    // Polar / Complex
    bench_sbp_polar("Polar/Complex", "SBP Polar4 (2:2)", 2, 2, OPS_FAST);
    bench_sbp_polar("Polar/Complex", "SBP Polar8 (4:4)", 4, 4, OPS_FAST);
    bench_sbp_polar("Polar/Complex", "SBP Polar16 (8:8)", 8, 8, OPS_FAST);
    bench_sbp_polar("Polar/Complex", "SBP Polar32 (16:16)", 16, 16, OPS_FAST);
    bench_sbp_polar("Polar/Complex", "SBP Polar64 (32:32)", 32, 32, OPS_FAST);
    bench_complex_mul<float>("Polar/Complex", "std::complex<float>", OPS_FAST);
    bench_complex_div<float>("Polar/Complex", "std::complex<float>", OPS_FAST);
    bench_complex_mul<double>("Polar/Complex", "std::complex<double>", OPS_FAST);
    bench_complex_div<double>("Polar/Complex", "std::complex<double>", OPS_FAST);
    bench_complex_mul<Posit32_2>("Polar/Complex", "complex<posit<32,2>>", OPS_SLOW);
    bench_complex_div<Posit32_2>("Polar/Complex", "complex<posit<32,2>>", OPS_SLOW);

    std::cout << "\n## 1. Scalar & Polar Throughput\n";
    std::string cur_group;
    for (const auto& r : g_rows) {
        if (r.group != cur_group) {
            cur_group = r.group;
            std::cout << "\n### " << cur_group << "\n";
            std::cout << "| Format | Operation | Ops | Time (s) | Mops/s | ns/op |\n";
            std::cout << "|---|---|---:|---:|---:|---:|\n";
        }
        std::cout << "| " << std::left << std::setw(22) << r.name
                  << " | " << std::setw(21) << r.op
                  << " | " << std::right << std::setw(10) << r.ops
                  << " | " << std::fixed << std::setprecision(4) << r.seconds
                  << " | " << std::setw(8) << std::setprecision(2) << r.mops
                  << " | " << std::setw(7) << std::setprecision(2) << r.ns_per_op << " |\n";
    }

    // ---------- Section 2: Dynamic Range ----------
    std::cout << "\n## 2. Dynamic Range\n";
    std::cout << "| Format | min_pos | max_pos | Decades |\n";
    std::cout << "|---|---:|---:|---:|\n";
    print_sbp_range_row("Polar8 rho (4-bit)", SBP_4, SBP_BASE_E);
    print_sbp_range_row("Polar8 rho (rebased e^4)", SBP_4, sbp_scale_base(SBP_BASE_E, 4));
    print_sbp_range_row("SBP8 (base e)", SBP_8, SBP_BASE_E);
    print_sbp_range_row("SBP8 (base 2)", SBP_8, SBP_BASE_2);
    print_sbp_range_row("Polar16 rho (8-bit)", SBP_8, SBP_BASE_E);
    print_sbp_range_row("Polar16 rho (rebased e^4)", SBP_8, sbp_scale_base(SBP_BASE_E, 4));
    print_range_row("posit<8,0>", std::numeric_limits<Posit8_0>::min(), std::numeric_limits<Posit8_0>::max());
    print_range_row("posit<8,2>", std::numeric_limits<Posit8_2>::min(), std::numeric_limits<Posit8_2>::max());
    print_range_row("lns<8,4>", std::numeric_limits<Lns8_4>::min(), std::numeric_limits<Lns8_4>::max());
    print_range_row("cfloat<8,4> (FP8)", std::numeric_limits<Fp8e4m3>::min(), std::numeric_limits<Fp8e4m3>::max());
    print_sbp_range_row("SBP16 (base e)", SBP_16, SBP_BASE_E);
    print_sbp_range_row("SBP16 (base 2)", SBP_16, SBP_BASE_2);
    print_sbp_range_row("Polar32 rho (16-bit)", SBP_16, SBP_BASE_E);
    print_sbp_range_row("Polar32 rho (rebased e^3)", SBP_16, sbp_scale_base(SBP_BASE_E, 3));
    print_range_row("posit<16,2>", std::numeric_limits<Posit16_2>::min(), std::numeric_limits<Posit16_2>::max());
    print_range_row("lns<16,8>", std::numeric_limits<Lns16_8>::min(), std::numeric_limits<Lns16_8>::max());
    print_range_row("takum_log<16,3>", std::numeric_limits<TakumLog16>::min(), std::numeric_limits<TakumLog16>::max());
    print_range_row("half (FP16)", std::numeric_limits<half>::min(), std::numeric_limits<half>::max());
    print_range_row("bfloat16", std::numeric_limits<bfloat16>::min(), std::numeric_limits<bfloat16>::max());
    print_sbp_range_row("SBP32 (base e)", SBP_32, SBP_BASE_E);
    print_sbp_range_row("SBP32 (base 2)", SBP_32, SBP_BASE_2);
    print_sbp_range_row("Polar64 rho (32-bit)", SBP_32, SBP_BASE_E);
    print_range_row("posit<32,2>", std::numeric_limits<Posit32_2>::min(), std::numeric_limits<Posit32_2>::max());
    print_range_row("lns<32,23>", std::numeric_limits<Lns32_23>::min(), std::numeric_limits<Lns32_23>::max());
    print_range_row("takum_log<32,3>", std::numeric_limits<TakumLog32>::min(), std::numeric_limits<TakumLog32>::max());
    print_range_row("IEEE float", std::numeric_limits<float>::min(), std::numeric_limits<float>::max());
    print_sbp_range_row("SBP64 (base e)", SBP_64, SBP_BASE_E);
    print_sbp_range_row("SBP64 (base 2)", SBP_64, SBP_BASE_2);
    print_range_row("posit<64,2>", std::numeric_limits<Posit64_2>::min(), std::numeric_limits<Posit64_2>::max());
    print_range_row("IEEE double", std::numeric_limits<double>::min(), std::numeric_limits<double>::max());

    // ---------- Section 3: Representation Accuracy ----------
    std::cout << "\n## 3. Quantization / Representation Accuracy\n";
    auto grid_norm = make_log_grid(0.1, 10.0, 2000);
    auto grid_sub  = make_log_grid(1e-6, 5e-5, 1000);
    auto grid_wide = make_log_grid(1e-20, 1e20, 2000);

    print_acc_table("8-bit Normal [0.1, 10.0] (2000 log-spaced)", {
        eval_accuracy_sbp("Polar8 rho (4-bit)", SBP_4, SBP_BASE_E, grid_norm),
        eval_accuracy_sbp("SBP8 (base e)", SBP_8, SBP_BASE_E, grid_norm),
        eval_accuracy_sbp("SBP8 (base 2)", SBP_8, SBP_BASE_2, grid_norm),
        eval_accuracy_sbp("Polar16 rho (8-bit)", SBP_8, SBP_BASE_E, grid_norm),
        eval_accuracy_univ<Posit8_0>("posit<8,0>", grid_norm),
        eval_accuracy_univ<Posit8_2>("posit<8,2>", grid_norm),
        eval_accuracy_univ<Lns8_4>("lns<8,4>", grid_norm),
        eval_accuracy_univ<Fp8e4m3>("cfloat<8,4> (FP8)", grid_norm),
    });

    print_acc_table("16-bit Normal [0.1, 10.0] (2000 log-spaced)", {
        eval_accuracy_sbp("SBP16 (base e)", SBP_16, SBP_BASE_E, grid_norm),
        eval_accuracy_sbp("SBP16 (base 2)", SBP_16, SBP_BASE_2, grid_norm),
        eval_accuracy_sbp("Polar32 rho (16-bit)", SBP_16, SBP_BASE_E, grid_norm),
        eval_accuracy_univ<Posit16_2>("posit<16,2>", grid_norm),
        eval_accuracy_univ<Lns16_8>("lns<16,8>", grid_norm),
        eval_accuracy_univ<TakumLog16>("takum_log<16,3>", grid_norm),
        eval_accuracy_univ<half>("half (FP16)", grid_norm),
        eval_accuracy_univ<bfloat16>("bfloat16", grid_norm),
    });

    print_acc_table("16-bit Small/Subnormal [1e-6, 5e-5] (1000 log-spaced)", {
        eval_accuracy_sbp("SBP16 (base e^3)", SBP_16, sbp_scale_base(SBP_BASE_E, 3), grid_sub),
        eval_accuracy_sbp("SBP16 (base 2^3)", SBP_16, sbp_scale_base(SBP_BASE_2, 3), grid_sub),
        eval_accuracy_sbp("Polar32 rho (e^3)", SBP_16, sbp_scale_base(SBP_BASE_E, 3), grid_sub),
        eval_accuracy_univ<Posit16_2>("posit<16,2>", grid_sub),
        eval_accuracy_univ<Lns16_8>("lns<16,8>", grid_sub),
        eval_accuracy_univ<TakumLog16>("takum_log<16,3>", grid_sub),
        eval_accuracy_univ<half>("half (FP16)", grid_sub),
        eval_accuracy_univ<bfloat16>("bfloat16", grid_sub),
    });

    print_acc_table("32-bit Wide [1e-20, 1e20] (2000 log-spaced)", {
        eval_accuracy_sbp("SBP32 (base e)", SBP_32, SBP_BASE_E, grid_wide),
        eval_accuracy_sbp("SBP32 (base 2)", SBP_32, SBP_BASE_2, grid_wide),
        eval_accuracy_sbp("Polar64 rho (32-bit)", SBP_32, SBP_BASE_E, grid_wide),
        eval_accuracy_univ<Posit32_2>("posit<32,2>", grid_wide),
        eval_accuracy_univ<Lns32_23>("lns<32,23>", grid_wide),
        eval_accuracy_univ<TakumLog32>("takum_log<32,3>", grid_wide),
        eval_accuracy_univ<float>("IEEE float", grid_wide),
    });

    // ---------- Section 4: Chained Drift & Overflow Survival ----------
    std::cout << "\n## 4. Chained 100-op Geometric Drift & Overflow Survival\n";
    std::vector<double> factors;
    factors.reserve(100);
    long double exact = 1.0L;
    for (int i = 0; i < 100; ++i) {
        double v = 1.0 + 0.015 * ((i % 7) - 3) + 0.003 * (i % 5);
        factors.push_back(v);
        if (i % 2 == 0) exact *= static_cast<long double>(v);
        else exact /= static_cast<long double>(v);
    }
    std::cout << "### 100-op Geometric Chain (exact = " << std::setprecision(10) << double(exact) << ")\n";
    std::cout << "| Format | Status | Final Rel Err |\n";
    std::cout << "|---|---|---:|\n";
    eval_chain_sbp("SBP8 (base e)", SBP_8, SBP_BASE_E, factors, exact);
    eval_chain_sbp("SBP16 (base e)", SBP_16, SBP_BASE_E, factors, exact);
    eval_chain_sbp("SBP32 (base e)", SBP_32, SBP_BASE_E, factors, exact);
    eval_chain_sbp("SBP32 (base 2)", SBP_32, SBP_BASE_2, factors, exact);
    eval_chain_sbp("SBP64 (base e)", SBP_64, SBP_BASE_E, factors, exact);
    eval_chain_univ<Posit8_2>("posit<8,2>", factors, exact);
    eval_chain_univ<Posit16_2>("posit<16,2>", factors, exact);
    eval_chain_univ<Posit32_2>("posit<32,2>", factors, exact);
    eval_chain_univ<Posit64_2>("posit<64,2>", factors, exact);
    eval_chain_univ<Lns8_4>("lns<8,4>", factors, exact);
    eval_chain_univ<Lns16_8>("lns<16,8>", factors, exact);
    eval_chain_univ<Lns32_23>("lns<32,23>", factors, exact);
    eval_chain_univ<TakumLog16>("takum_log<16,3>", factors, exact);
    eval_chain_univ<TakumLog32>("takum_log<32,3>", factors, exact);
    eval_chain_univ<half>("half (FP16)", factors, exact);
    eval_chain_univ<bfloat16>("bfloat16", factors, exact);
    eval_chain_univ<float>("IEEE float", factors, exact);
    eval_chain_univ<double>("IEEE double", factors, exact);

    // ---------- Section 4b: P00F vadd/vsub Sum/Diff Chain ----------
    std::cout << "\n## 4b. P00F vadd/vsub 100-op Offset Sum/Diff Chain Accuracy & Drift\n";
    std::cout << "| Format | Final Code/Val | Exact Cancel | Final Err |\n";
    std::cout << "|---|---|---|---:|\n";
    {
        sbp_format_t f32e = sbp_make_format(SBP_32, SBP_BASE_E);
        sbp_format_t f32b2 = sbp_make_format(SBP_32, SBP_BASE_2);
        auto run_vadd_chain = [](const std::string& label, const sbp_format_t& f) {
            uint64_t acc = f.msb + 1000ULL;
            uint64_t start = acc;
            int64_t exact_d = 1000;
            for (int i = 0; i < 100; ++i) {
                uint64_t mag = static_cast<uint64_t>(100 + (i % 7) * 37);
                uint64_t w = f.msb + mag;
                if (i % 2 == 0) {
                    acc = sbp_log_offset_add_sat(&f, acc, w);
                    exact_d += static_cast<int64_t>(mag);
                } else {
                    acc = sbp_log_offset_sub_sat(&f, acc, w);
                    exact_d -= static_cast<int64_t>(mag);
                }
            }
            uint64_t cancel = sbp_log_offset_sub_sat(&f, acc, acc);
            uint64_t expected = (exact_d >= 0) ? (f.msb + static_cast<uint64_t>(exact_d))
                                               : (f.msb - 1ULL - static_cast<uint64_t>(-exact_d));
            uint64_t ulp_err = (acc >= expected) ? (acc - expected) : (expected - acc);
            // Also verify round-trip back to start by subtracting exact net delta
            int64_t net_d = exact_d - 1000;
            uint64_t delta_w = (net_d >= 0) ? (f.msb + static_cast<uint64_t>(net_d))
                                            : (f.msb - 1ULL - static_cast<uint64_t>(-net_d));
            bool roundtrip_ok = (sbp_log_offset_sub_sat(&f, acc, delta_w) == start);
            std::cout << "| " << std::left << std::setw(22) << label
                      << " | d=" << exact_d << " (rt=" << (roundtrip_ok ? "exact" : "DRIFT") << ")"
                      << " | " << (cancel == f.zero ? "0 (exact)" : "NONZERO")
                      << " | " << ulp_err << " ULP |\n";
        };
        run_vadd_chain("SBP32 vadd/vsub (e)", f32e);
        run_vadd_chain("SBP32 vadd/vsub (2)", f32b2);

        auto run_real_sum_chain = []<typename T>(const std::string& label, double scale) {
            T acc = T(1000.0 * scale);
            double exact_v = 1000.0 * scale;
            for (int i = 0; i < 100; ++i) {
                double step = double(100 + (i % 7) * 37) * scale;
                T w = T(step);
                if (i % 2 == 0) { acc = acc + w; exact_v += step; }
                else            { acc = acc - w; exact_v -= step; }
            }
            T cancel = acc - acc;
            double rel = std::abs(double(acc) - exact_v) / std::abs(exact_v);
            std::cout << "| " << std::left << std::setw(22) << label
                      << " | val=" << std::setprecision(6) << double(acc)
                      << " | " << (double(cancel) == 0.0 ? "0 (exact)" : "NONZERO")
                      << " | " << std::scientific << std::setprecision(3) << rel << " rel |\n";
        };
        double s32 = f32e.base.ln_base / double(f32e.rdx);
        run_real_sum_chain.operator()<float>("IEEE float (+/-)", s32);
        run_real_sum_chain.operator()<Posit32_2>("posit<32,2> (+/-)", s32);
        run_real_sum_chain.operator()<Lns32_23>("lns<32,23> (+/-)", s32);
        run_real_sum_chain.operator()<TakumLog32>("takum_log<32,3> (+/-)", s32);
    }

    // Overflow / Auto-rebase stress test: repeated squaring starting from 4.0
    // After k squarings: 4^(2^k). For k=4: 4^16 = 4.29e9 (exceeds FP16 max 65504 & SBP16 max ~2980).
    // For k=7: 4^128 = 1.16e77 (exceeds IEEE float max 3.4e38 & SBP32 max ~3.9e55).
    std::cout << "\n### Overflow / Auto-Rebase Stress Test (repeated squaring from 4.0)\n";
    std::cout << "| Format | k=4 (4^16 = 4.295e9) | k=7 (4^128 = 1.158e77) |\n";
    std::cout << "|---|---|---|\n";
    auto sq_sbp = [](sbp_preset_t p, int steps) -> std::string {
        sbp_format_t f = sbp_make_format(p, SBP_BASE_E);
        uint64_t w = sbp_from_double(&f, 4.0, f.base.ln_base);
        int reb = 0;
        for (int i = 0; i < steps; ++i) {
            sbp_op_result_t r = sbp_unit_mul(&f, w, w);
            if (r.rebased) { ++reb; f = r.fmt; }
            w = r.word;
        }
        double l10 = sbp_log10(&f, w, f.base.ln_base);
        double exact_l10 = std::log10(4.0) * double(1ULL << steps);
        std::ostringstream oss;
        oss << "10^" << std::fixed << std::setprecision(2) << l10
            << " (err " << std::setprecision(2) << std::abs(l10 - exact_l10)
            << " dec, sf=" << (long long)f.base.scale_num << ", reb=" << reb << ")";
        return oss.str();
    };
    auto sq_univ = []<typename T>(int steps) -> std::string {
        T v = T(4.0);
        for (int i = 0; i < steps; ++i) v = v * v;
        double d = double(v);
        double exact_l10 = std::log10(4.0) * double(1ULL << steps);
        if (!std::isfinite(d)) return "INF/NaN";
        double l10 = std::log10(d);
        std::ostringstream oss;
        if (std::abs(l10 - exact_l10) > 1.0) oss << "SATURATED (10^" << std::fixed << std::setprecision(2) << l10 << ")";
        else oss << "10^" << std::fixed << std::setprecision(2) << l10 << " (err " << std::abs(l10 - exact_l10) << " dec)";
        return oss.str();
    };
    std::cout << "| SBP16 (base e) | " << sq_sbp(SBP_16, 4) << " | " << sq_sbp(SBP_16, 7) << " |\n";
    std::cout << "| SBP32 (base e) | " << sq_sbp(SBP_32, 4) << " | " << sq_sbp(SBP_32, 7) << " |\n";
    std::cout << "| half (FP16)    | " << sq_univ.operator()<half>(4) << " | " << sq_univ.operator()<half>(7) << " |\n";
    std::cout << "| posit<16,2>    | " << sq_univ.operator()<Posit16_2>(4) << " | " << sq_univ.operator()<Posit16_2>(7) << " |\n";
    std::cout << "| lns<16,8>      | " << sq_univ.operator()<Lns16_8>(4) << " | " << sq_univ.operator()<Lns16_8>(7) << " |\n";
    std::cout << "| takum_log<16,3>| " << sq_univ.operator()<TakumLog16>(4) << " | " << sq_univ.operator()<TakumLog16>(7) << " |\n";
    std::cout << "| IEEE float     | " << sq_univ.operator()<float>(4) << " | " << sq_univ.operator()<float>(7) << " |\n";
    std::cout << "| posit<32,2>    | " << sq_univ.operator()<Posit32_2>(4) << " | " << sq_univ.operator()<Posit32_2>(7) << " |\n";
    std::cout << "| lns<32,23>     | " << sq_univ.operator()<Lns32_23>(4) << " | " << sq_univ.operator()<Lns32_23>(7) << " |\n";

    return (g_sink_u64 == 0xdeadbeefULL && g_sink_f64 == -12345.0) ? 1 : 0;
}
