// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// Extended Lorenz-96 Benchmark Sweep — unmodified sdk/c/sbp.h Sign-Mirror (P00F) mode:
//   - Addition / subtraction:  sbp_log_offset_add / sbp_log_offset_sub (auto-rebasing)
//                              (P00F.sadd / ssub across mp_pos = msb, mp_neg = msb - 1; 0 exp/log)
//   - Multiplication:          signed displacement product (da * db * sf_a * sf_b) >> lin_bits
//                              with auto-rebase scale_factor (0 exp/log, 0 double in RK4)
//
// ZERO custom SbpRhoTheta struct, ZERO exp/log inside the loop, ZERO edits to sdk/c/.
//
// Build:
//   gcc -O2 -std=c11 -I sdk/c -c sdk/c/sbp.c -o /tmp/sbp.o
//   gcc -O2 -std=c11 -I sdk/c -c sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o
//   gcc -O2 -std=c11 -I sdk/c -c sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o
//   g++ -O2 -std=gnu++20 -I sdk/c /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o \
//       sdk/bench/l96_extended_sweep.cpp -o /tmp/l96_extended_sweep -lm -lquadmath

#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <quadmath.h>
#include <string>
#include <vector>

extern "C" {
#include "sbp.h"
#include "sbp_domains.h"
}

static constexpr double PRED_THRESHOLD = 0.10;

struct Word { sbp_format_t f; uint64_t w; uint64_t sf; };

// Sign-mirror (offset reading, P00F.sdisp / sadd / ssub):
//   w >= msb  ->  d = +(w - msb)          (mp_pos = msb)
//   w <  msb  ->  d = -((msb - 1) - w)    (mp_neg = msb - 1)
//   value = d * sf / 2^(fmt.lin_bits)
static inline int64_t sdisp(const sbp_format_t &f, uint64_t w) {
    if (w == f.zero) return 0;
    return (w >= f.msb) ? (int64_t)(w - f.msb) : -(int64_t)((f.msb - 1ULL) - w);
}
static inline sbp_i128 div_round_i128(sbp_i128 num, sbp_i128 den) {
    if (den <= 1) return num;
    sbp_i128 half = den / 2;
    return (num >= 0) ? ((num + half) / den) : -(((-num) + half) / den);
}
static inline Word pack_sdisp_auto(const sbp_format_t &f, sbp_i128 d, uint64_t sf) {
    if (d == 0) return { f, f.zero, 1ULL };
    const sbp_i128 max_d = (sbp_i128)(f.largest_pos - f.msb);
    sbp_i128 mag = (d < 0) ? -d : d;
    if (mag > max_d) {
        sbp_u128 k = 1U + (sbp_u128)(mag - 1) / (sbp_u128)max_d;
        d = div_round_i128(d, (sbp_i128)k);
        sf *= (uint64_t)k;
    } else if (sf > 1ULL && mag * (sbp_i128)sf <= max_d) {
        d *= (sbp_i128)sf;
        sf = 1ULL;
    }
    if (d == 0) return { f, f.zero, 1ULL };
    uint64_t w = (d > 0) ? (f.msb + (uint64_t)d) : ((f.msb - 1ULL) - (uint64_t)(-d));
    return { f, w, sf };
}
static inline Word to_off(const sbp_format_t &f, double v) {
    if (v == 0.0) return { f, f.zero, 1ULL };
    double sc = std::ldexp(1.0, f.lin_bits);
    sbp_i128 d = (sbp_i128)llround(v * sc);
    return pack_sdisp_auto(f, d, 1ULL);
}
static inline double from_off(const Word &x) {
    return std::ldexp((double)sdisp(x.f, x.w) * (double)x.sf, -(int)x.f.lin_bits);
}

// Rebase a word to a target scale_factor >= x.sf (pure integer).
static inline uint64_t word_at_scale(const sbp_format_t &f0, const Word &x, uint64_t target_sf) {
    if (x.sf == target_sf || x.w == f0.zero) return x.w;
    sbp_i128 d = (sbp_i128)sdisp(f0, x.w) * (sbp_i128)x.sf;
    d = div_round_i128(d, (sbp_i128)target_sf);
    if (d == 0) return f0.zero;
    return (d > 0) ? (f0.msb + (uint64_t)d) : ((f0.msb - 1ULL) - (uint64_t)(-d));
}

// P00F auto-rebasing sign-mirror integer add/sub (no exp, no log).
static inline Word off_add(const sbp_format_t &f0, const Word &a, const Word &b) {
    uint64_t sf = (a.sf >= b.sf) ? a.sf : b.sf;
    uint64_t wa = word_at_scale(f0, a, sf);
    uint64_t wb = word_at_scale(f0, b, sf);
    sbp_op_result_t r = sbp_log_offset_add(&f0, wa, wb);
    return { f0, r.word, sf * r.scale_factor };
}
static inline Word off_sub(const sbp_format_t &f0, const Word &a, const Word &b) {
    uint64_t sf = (a.sf >= b.sf) ? a.sf : b.sf;
    uint64_t wa = word_at_scale(f0, a, sf);
    uint64_t wb = word_at_scale(f0, b, sf);
    sbp_op_result_t r = sbp_log_offset_sub(&f0, wa, wb);
    return { f0, r.word, sf * r.scale_factor };
}

// Auto-rebasing integer displacement multiply (no exp, no log).
static inline Word off_mul(const sbp_format_t &f0, const Word &a, const Word &b) {
    sbp_i128 prod = (sbp_i128)sdisp(f0, a.w) * (sbp_i128)sdisp(f0, b.w);
    const int sh = f0.lin_bits;
    const sbp_i128 half = (sbp_i128)1 << (sh - 1);
    sbp_i128 q = (prod >= 0) ? ((prod + half) >> sh) : -(((-prod) + half) >> sh);
    return pack_sdisp_auto(f0, q, a.sf * b.sf);
}

static std::vector<__float128> init_q128(size_t N, __float128 F) {
    if (N == 4) return { F + 0.5Q, F - 0.3Q, F + 0.2Q, F - 0.4Q };
    std::vector<__float128> x(N, F);
    x[0] = F + 0.01Q;
    return x;
}

static void step_sbp(std::vector<Word> &x, const sbp_format_t &f0,
                     const Word &F, const Word &dt, const Word &dt2, const Word &dt3, const Word &dt6) {
    size_t N = x.size();
    std::vector<Word> k1(N), k2(N), k3(N), k4(N), t(N);
    auto rhs = [&](const std::vector<Word> &s, std::vector<Word> &d) {
        for (size_t i = 0; i < N; ++i) {
            Word diff = off_sub(f0, s[(i + 1) % N], s[(i + N - 2) % N]);
            Word adv  = off_mul(f0, diff, s[(i + N - 1) % N]);
            d[i] = off_add(f0, off_sub(f0, adv, s[i]), F);
        }
    };
    rhs(x, k1);
    for (size_t i = 0; i < N; ++i) t[i] = off_add(f0, x[i], off_mul(f0, dt2, k1[i]));
    rhs(t, k2);
    for (size_t i = 0; i < N; ++i) t[i] = off_add(f0, x[i], off_mul(f0, dt2, k2[i]));
    rhs(t, k3);
    for (size_t i = 0; i < N; ++i) t[i] = off_add(f0, x[i], off_mul(f0, dt, k3[i]));
    rhs(t, k4);
    for (size_t i = 0; i < N; ++i) {
        Word s1 = off_add(f0, off_mul(f0, dt6, k1[i]), off_mul(f0, dt3, k2[i]));
        Word s2 = off_add(f0, off_mul(f0, dt3, k3[i]), off_mul(f0, dt6, k4[i]));
        x[i] = off_add(f0, x[i], off_add(f0, s1, s2));
    }
}

static void step_q128(std::vector<__float128> &x, __float128 F, __float128 dt) {
    size_t N = x.size();
    std::vector<__float128> k1(N), k2(N), k3(N), k4(N), t(N);
    auto rhs = [&](const std::vector<__float128> &s, std::vector<__float128> &d) {
        for (size_t i = 0; i < N; ++i)
            d[i] = (s[(i + 1) % N] - s[(i + N - 2) % N]) * s[(i + N - 1) % N] - s[i] + F;
    };
    rhs(x, k1);
    for (size_t i = 0; i < N; ++i) t[i] = x[i] + 0.5Q * dt * k1[i];
    rhs(t, k2);
    for (size_t i = 0; i < N; ++i) t[i] = x[i] + 0.5Q * dt * k2[i];
    rhs(t, k3);
    for (size_t i = 0; i < N; ++i) t[i] = x[i] + dt * k3[i];
    rhs(t, k4);
    for (size_t i = 0; i < N; ++i)
        x[i] += (dt / 6.0Q) * (k1[i] + 2.0Q * k2[i] + 2.0Q * k3[i] + k4[i]);
}

template <typename T>
static void step_fp(std::vector<T> &x, T F, T dt) {
    size_t N = x.size();
    T dt2 = static_cast<T>(0.5) * dt, dt6 = dt / static_cast<T>(6.0), two = static_cast<T>(2.0);
    std::vector<T> k1(N), k2(N), k3(N), k4(N), t(N);
    auto rhs = [&](const std::vector<T> &s, std::vector<T> &d) {
        for (size_t i = 0; i < N; ++i)
            d[i] = (s[(i + 1) % N] - s[(i + N - 2) % N]) * s[(i + N - 1) % N] - s[i] + F;
    };
    rhs(x, k1);
    for (size_t i = 0; i < N; ++i) t[i] = x[i] + dt2 * k1[i];
    rhs(t, k2);
    for (size_t i = 0; i < N; ++i) t[i] = x[i] + dt2 * k2[i];
    rhs(t, k3);
    for (size_t i = 0; i < N; ++i) t[i] = x[i] + dt * k3[i];
    rhs(t, k4);
    for (size_t i = 0; i < N; ++i)
        x[i] += dt6 * (k1[i] + two * k2[i] + two * k3[i] + k4[i]);
}

static std::vector<std::vector<__float128>> run_ref(size_t N, double F, double dt, double T_end, double sample_dt) {
    int n_steps = (int)llround(T_end / dt), ev = (int)llround(sample_dt / dt);
    auto x = init_q128(N, (__float128)F);
    std::vector<std::vector<__float128>> out{x};
    for (int s = 1; s <= n_steps; ++s) {
        step_q128(x, (__float128)F, (__float128)dt);
        if (s % ev == 0) out.push_back(x);
    }
    return out;
}

struct Res {
    bool finite = true;
    double t_valid = 0.0, max_err = 0.0, final_err = 0.0;
    double mean_state = 0.0, var_state = 0.0, mean_energy = 0.0, max_abs = 0.0;
};

template <typename Step, typename Dec>
static Res eval_h(size_t N, double dt, double T_end, double sample_dt,
                  const std::vector<std::vector<__float128>> &refs, Step &&step, Dec &&decode) {
    int n_steps = (int)llround(T_end / dt), ev = (int)llround(sample_dt / dt);
    Res r; r.t_valid = T_end; bool crossed = false;
    std::vector<__float128> d(N);
    double sum_x = 0.0, sum_x2 = 0.0;
    size_t n_samp = 0;
    auto chk = [&](size_t idx, double tn) {
        decode(d);
        __float128 e2 = 0, r2 = 0;
        for (size_t i = 0; i < N; ++i) {
            if (!finiteq(d[i])) { r.finite = false; if (!crossed) { r.t_valid = tn; crossed = true; } return; }
            double xd = (double)d[i];
            sum_x += xd; sum_x2 += xd * xd; n_samp++;
            double ax = std::fabs(xd); if (ax > r.max_abs) r.max_abs = ax;
            __float128 df = d[i] - refs[idx][i];
            e2 += df * df; r2 += refs[idx][i] * refs[idx][i];
        }
        double e = (double)sqrtq(e2 / r2);
        r.final_err = e;
        if (e > r.max_err) r.max_err = e;
        if (!crossed && e > PRED_THRESHOLD) { r.t_valid = tn; crossed = true; }
    };
    size_t idx = 0; chk(idx++, 0.0);
    for (int s = 1; s <= n_steps; ++s) { step(); if (s % ev == 0 && idx < refs.size()) chk(idx++, s * dt); }
    if (n_samp > 0) {
        r.mean_state = sum_x / (double)n_samp;
        r.mean_energy = 0.5 * (sum_x2 / (double)n_samp);
        double v = (sum_x2 / (double)n_samp) - r.mean_state * r.mean_state;
        r.var_state = (v > 0.0) ? v : 0.0;
    }
    return r;
}

static void emit_res(const std::string &nm, const Res &r, bool comma) {
    std::cout << "          {\"name\": \"" << nm << "\", \"finite\": " << (r.finite ? "true" : "false")
              << ", \"t_valid\": " << std::fixed << std::setprecision(2) << r.t_valid
              << ", \"max_err\": " << std::scientific << std::setprecision(3) << r.max_err
              << ", \"final_err\": " << r.final_err
              << ", \"mean_state\": " << std::fixed << std::setprecision(4) << r.mean_state
              << ", \"var_state\": " << r.var_state
              << ", \"mean_energy\": " << r.mean_energy
              << ", \"max_abs\": " << r.max_abs << "}" << (comma ? "," : "") << "\n";
}

static void run_case(size_t N, double F, double dt, double T_end, double sample_dt,
                     const std::vector<std::vector<__float128>> &refs) {
    auto x0 = init_q128(N, (__float128)F);
    auto do_sbp = [&](const std::string &nm, sbp_preset_t p, bool comma) {
        sbp_format_t f0 = sbp_make_format(p, SBP_BASE_E);
        Word Fw = to_off(f0, F), dtw = to_off(f0, dt), dt3 = to_off(f0, dt / 3.0);
        // P00G / sbp_reading_domains.v OP_SHIFT_R (k=1): dt2 = dt/2, dt6 = (dt/3)/2.
        Word dt2 = { f0, (uint64_t)sbp_dom_line_shift_r((int64_t)f0.msb, (int64_t)dtw.w, 1u), dtw.sf };
        Word dt6 = { f0, (uint64_t)sbp_dom_line_shift_r((int64_t)f0.msb, (int64_t)dt3.w, 1u), dt3.sf };
        std::vector<Word> x(N); for (size_t i = 0; i < N; ++i) x[i] = to_off(f0, (double)x0[i]);
        emit_res(nm, eval_h(N, dt, T_end, sample_dt, refs,
                            [&]() { step_sbp(x, f0, Fw, dtw, dt2, dt3, dt6); },
                            [&](std::vector<__float128> &d) { for (size_t i = 0; i < N; ++i) d[i] = (__float128)from_off(x[i]); }), comma);
    };
    auto do_fp = [&]<typename T>(const std::string &nm, bool comma) {
        std::vector<T> x(N); for (size_t i = 0; i < N; ++i) x[i] = static_cast<T>(x0[i]);
        emit_res(nm, eval_h(N, dt, T_end, sample_dt, refs,
                            [&]() { step_fp(x, static_cast<T>(F), static_cast<T>(dt)); },
                            [&](std::vector<__float128> &d) { for (size_t i = 0; i < N; ++i) d[i] = (__float128)x[i]; }), comma);
    };
    do_sbp("SBP16 (sign-mirror I=5 L=11)", SBP_16, true);
    do_sbp("SBP32 (sign-mirror I=9 L=23)", SBP_32, true);
    do_sbp("SBP64 (sign-mirror I=12 L=52)", SBP_64, true);
    do_fp.template operator()<float>("IEEE float", true);
    do_fp.template operator()<double>("IEEE double", false);
}

int main() {
    static constexpr double T_END = 60.0;
    std::cout << "{\n  \"meta\": {\n"
              << "    \"t_end_s\": " << std::fixed << std::setprecision(1) << T_END << ",\n"
              << "    \"pred_threshold\": 0.10,\n"
              << "    \"pred_formula\": \"E(t) = ||x(t) - x_ref(t)||_2 / ||x_ref(t)||_2\",\n"
              << "    \"sbp_implementation\": \"unmodified sdk/c/sbp.h P00F sign-mirror auto-rebasing: sbp_log_offset_add/sub (mp_pos=msb, mp_neg=msb-1) + integer displacement mul + sbp_dom_line_shift_r (0 exp/log/double in RK4)\"\n"
              << "  },\n  \"dim_scaling\": [\n";
    const std::vector<size_t> Ns = {4, 8, 20, 40};
    const std::vector<double> Fs = {8.0, 16.0, 24.0};
    size_t tot = Ns.size() * Fs.size(), k = 0;
    for (size_t N : Ns) for (double F : Fs) {
        ++k;
        auto refs = run_ref(N, F, 0.01, T_END, 0.1);
        std::cout << "    {\"N\": " << N << ", \"F\": " << std::fixed << std::setprecision(1) << F << ", \"results\": [\n";
        run_case(N, F, 0.01, T_END, 0.1, refs);
        std::cout << "    ]}" << (k < tot ? "," : "") << "\n";
    }
    std::cout << "  ],\n  \"dt_refinement\": [\n";
    struct C { size_t N; double F; };
    const std::vector<C> cs = {{4, 24.0}, {40, 8.0}};
    const std::vector<double> dts = {0.01, 0.005, 0.0025};
    for (size_t ci = 0; ci < cs.size(); ++ci) {
        auto fine = run_ref(cs[ci].N, cs[ci].F, 0.000625, T_END, 0.1);
        std::cout << "    {\"N\": " << cs[ci].N << ", \"F\": " << std::fixed << std::setprecision(1) << cs[ci].F << ", \"sweeps\": [\n";
        for (size_t di = 0; di < dts.size(); ++di) {
            auto same = run_ref(cs[ci].N, cs[ci].F, dts[di], T_END, 0.1);
            std::cout << "      {\"dt\": " << std::fixed << std::setprecision(4) << dts[di] << ", \"vs_same_dt_q128\": [\n";
            run_case(cs[ci].N, cs[ci].F, dts[di], T_END, 0.1, same);
            std::cout << "      ], \"vs_fine_dt_q128\": [\n";
            run_case(cs[ci].N, cs[ci].F, dts[di], T_END, 0.1, fine);
            std::cout << "      ]}" << (di + 1 < dts.size() ? "," : "") << "\n";
        }
        std::cout << "    ]}" << (ci + 1 < cs.size() ? "," : "") << "\n";
    }
    std::cout << "  ]\n}\n";
    return 0;
}
