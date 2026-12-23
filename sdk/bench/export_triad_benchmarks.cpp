/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
// Exports 4-width (8/16/32/64-bit) mathlib triad benchmarks (precision across range,
// sqrt, exp, log accuracy on the class domain, and accuracy-vs-cost scatter data)
// following the unum-computing "Triads of number system" pattern.
//
// Compile inside stillwater/universal:latest:
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp.c -o /tmp/sbp.o
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o
//   g++ -std=c++20 -fext-numeric-literals -O3 -march=native -I/work/sdk/c \
//       /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /work/sdk/bench/export_triad_benchmarks.cpp \
//       -o /tmp/export_triad_benchmarks -lm -lquadmath

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <limits>
#include <quadmath.h>
#include <string>
#include <type_traits>
#include <vector>

#include "sbp.h"

#include <universal/number/bfloat16/bfloat16.hpp>
#include <universal/number/bposit/bposit.hpp>
#include <universal/number/bposit/mathlib.hpp>
#include <universal/number/cfloat/cfloat.hpp>
#include <universal/number/fixpnt/fixpnt.hpp>
#include <universal/number/fixpnt/mathlib.hpp>
#include <universal/number/lns/lns.hpp>
#include <universal/number/lns/mathlib.hpp>
#include <universal/number/posit/posit.hpp>
#include <universal/number/posit/mathlib.hpp>
#include <universal/number/takum/takum.hpp>
#include <universal/number/takum/mathlib.hpp>

using namespace sw::universal;

static __float128 compute_ln_base_q(sbp_base_t base) {
    if (base.name && std::strcmp(base.name, "e") == 0) return 1.0Q;
    if (base.name && std::strcmp(base.name, "2") == 0) return M_LN2q;
    if (base.name && std::strcmp(base.name, "10") == 0) return logq(10.0Q);
    if (base.name && std::strcmp(base.name, "plastic") == 0) {
        __float128 rho = 1.324717957244746Q;
        for (int iter = 0; iter < 12; ++iter) {
            rho -= (rho * rho * rho - rho - 1.0Q) / (3.0Q * rho * rho - 1.0Q);
        }
        return logq(rho);
    }
    return (__float128)base.ln_base;
}

static inline int64_t round_half_away_d(double v) {
    return (v >= 0.0) ? (int64_t)std::floor(v + 0.5) : -(int64_t)std::floor(-v + 0.5);
}

static inline int64_t round_half_away_q(__float128 v) {
    return (v >= 0.0Q) ? (int64_t)floorq(v + 0.5Q) : -(int64_t)floorq(-v + 0.5Q);
}

struct SbpTriadCtx {
    sbp_format_t fmt;
    int64_t lim_pos;
    int64_t lim_neg;
    double ln_base;
    double rdx;
    double inv_ln_base_rdx;
    double ln_base_over_rdx;
    __float128 ln_base_q;
    __float128 rdx_q;
    double half_ulp_digits;
    bool use_ld;

    static SbpTriadCtx make(sbp_preset_t preset, sbp_base_t base) {
        SbpTriadCtx c{};
        c.fmt = sbp_make_format(preset, base);
        c.lim_pos = (int64_t)(c.fmt.largest_pos - c.fmt.one);
        c.lim_neg = (int64_t)(c.fmt.one - c.fmt.smallest_pos);
        c.ln_base_q = compute_ln_base_q(base);
        c.rdx_q = (__float128)c.fmt.rdx;
        c.ln_base = (double)c.ln_base_q;
        c.rdx = (double)c.fmt.rdx;
        c.inv_ln_base_rdx = c.rdx / c.ln_base;
        c.ln_base_over_rdx = c.ln_base / c.rdx;
        __float128 half_rel = expm1q(0.5Q * c.ln_base_q / c.rdx_q);
        c.half_ulp_digits = (double)(-log10q(half_rel));
        c.use_ld = (c.fmt.width >= 48);
        return c;
    }

    inline uint64_t from_q(__float128 x) const {
        if (x == 0.0Q) return fmt.zero;
        if (isinfq(x)) return (x < 0.0Q) ? fmt.neg_inf : fmt.pos_inf;
        if (isnanq(x)) return fmt.nan;
        bool neg = (x < 0.0Q);
        __float128 ax = neg ? -x : x;
        __float128 dq = (logq(ax) / ln_base_q) * rdx_q;
        int64_t d;
        if (dq > (__float128)lim_pos) return neg ? fmt.neg_inf : fmt.pos_inf;
        if (dq < -(__float128)lim_neg) return fmt.zero;
        d = round_half_away_q(dq);
        if (d > lim_pos) return neg ? fmt.neg_inf : fmt.pos_inf;
        if (d < -lim_neg) return fmt.zero;
        uint64_t pos_w = (d >= 0) ? (fmt.one + (uint64_t)d) : (fmt.one - (uint64_t)(-d));
        return neg ? sbp_neg(&fmt, pos_w) : pos_w;
    }

    inline bool to_q(uint64_t w, __float128 &out) const {
        sbp_class_t cls = sbp_classify(&fmt, w);
        if (cls == SBP_CLS_ZERO) { out = 0.0Q; return true; }
        if (cls != SBP_CLS_FINITE_POS && cls != SBP_CLS_FINITE_NEG) return false;
        bool neg = (cls == SBP_CLS_FINITE_NEG);
        uint64_t pw = neg ? sbp_neg(&fmt, w) : (w & fmt.mask);
        int64_t d = (pw >= fmt.one) ? (int64_t)(pw - fmt.one) : -(int64_t)(fmt.one - pw);
        __float128 v = expq(((__float128)d / rdx_q) * ln_base_q);
        out = neg ? -v : v;
        return true;
    }

    // Strict W-bit (k=1) SBP sqrt: pure 1-bit arithmetic right shift of displacement!
    inline uint64_t sqrt_w(uint64_t w) const {
        uint64_t c = w & fmt.mask;
        if (c == fmt.zero) return fmt.zero;
        if (c == fmt.pos_inf) return fmt.pos_inf;
        if (c < fmt.msb || c == fmt.nan) return fmt.nan;
        int64_t d = (c >= fmt.one) ? (int64_t)(c - fmt.one) : -(int64_t)(fmt.one - c);
        int64_t hd = (d >= 0) ? ((d + 1) >> 1) : -((-d + 1) >> 1);
        return (hd >= 0) ? (fmt.one + (uint64_t)hd) : (fmt.one - (uint64_t)(-hd));
    }

    // Strict W-bit (k=1) SBP exp: decode x, scale by rdx/ln_base, round, clamp.
    inline uint64_t exp_w(uint64_t w) const {
        uint64_t c = w & fmt.mask;
        if (c == fmt.zero) return fmt.one;
        if (c == fmt.neg_inf) return fmt.zero;
        if (c == fmt.pos_inf) return fmt.pos_inf;
        if (c == fmt.nan) return fmt.nan;
        bool neg = (c < fmt.msb);
        uint64_t pw = neg ? (fmt.mask ^ c) : c;
        int64_t d = (pw >= fmt.one) ? (int64_t)(pw - fmt.one) : -(int64_t)(fmt.one - pw);
        if (use_ld) {
            long double scaled_arg = ((long double)d * (long double)ln_base_q) / (long double)rdx_q;
            long double x = neg ? -std::exp(scaled_arg) : std::exp(scaled_arg);
            long double dq = x * ((long double)rdx_q / (long double)ln_base_q);
            if (!std::isfinite(dq) || dq > (long double)lim_pos) return fmt.pos_inf;
            if (dq < -(long double)lim_neg) return fmt.zero;
            int64_t de = (dq >= 0.0L) ? (int64_t)std::floor(dq + 0.5L) : -(int64_t)std::floor(-dq + 0.5L);
            if (de > lim_pos) return fmt.pos_inf;
            if (de < -lim_neg) return fmt.zero;
            return (de >= 0) ? (fmt.one + (uint64_t)de) : (fmt.one - (uint64_t)(-de));
        }
        double scaled_arg = ((double)d * ln_base_over_rdx);
        double x = neg ? -std::exp(scaled_arg) : std::exp(scaled_arg);
        double dq = x * inv_ln_base_rdx;
        if (!std::isfinite(dq) || dq > (double)lim_pos) return fmt.pos_inf;
        if (dq < -(double)lim_neg) return fmt.zero;
        int64_t de = round_half_away_d(dq);
        if (de > lim_pos) return fmt.pos_inf;
        if (de < -lim_neg) return fmt.zero;
        return (de >= 0) ? (fmt.one + (uint64_t)de) : (fmt.one - (uint64_t)(-de));
    }

    // Strict W-bit (k=1) SBP log: exact displacement d eliminates cancellation near x = 1!
    inline uint64_t log_w(uint64_t w) const {
        uint64_t c = w & fmt.mask;
        if (c == fmt.zero) return fmt.neg_inf;
        if (c == fmt.pos_inf) return fmt.pos_inf;
        if (c < fmt.msb || c == fmt.nan) return fmt.nan;
        if (c == fmt.one) return fmt.zero;
        int64_t d = (c >= fmt.one) ? (int64_t)(c - fmt.one) : -(int64_t)(fmt.one - c);
        bool neg_res = (d < 0);
        uint64_t ad = neg_res ? (uint64_t)(-d) : (uint64_t)d;
        if (use_ld) {
            long double mag = ((long double)ad * (long double)ln_base_q) / (long double)rdx_q;
            long double dq = std::log(mag) * ((long double)rdx_q / (long double)ln_base_q);
            if (!std::isfinite(dq) || dq > (long double)lim_pos) return neg_res ? fmt.neg_inf : fmt.pos_inf;
            if (dq < -(long double)lim_neg) return fmt.zero;
            int64_t dl = (dq >= 0.0L) ? (int64_t)std::floor(dq + 0.5L) : -(int64_t)std::floor(-dq + 0.5L);
            if (dl > lim_pos) return neg_res ? fmt.neg_inf : fmt.pos_inf;
            if (dl < -lim_neg) return fmt.zero;
            uint64_t pos_w = (dl >= 0) ? (fmt.one + (uint64_t)dl) : (fmt.one - (uint64_t)(-dl));
            return neg_res ? (fmt.mask ^ pos_w) : pos_w;
        }
        double mag = (double)ad * ln_base_over_rdx;
        double dq = std::log(mag) * inv_ln_base_rdx;
        if (!std::isfinite(dq) || dq > (double)lim_pos) return neg_res ? fmt.neg_inf : fmt.pos_inf;
        if (dq < -(double)lim_neg) return fmt.zero;
        int64_t dl = round_half_away_d(dq);
        if (dl > lim_pos) return neg_res ? fmt.neg_inf : fmt.pos_inf;
        if (dl < -lim_neg) return fmt.zero;
        uint64_t pos_w = (dl >= 0) ? (fmt.one + (uint64_t)dl) : (fmt.one - (uint64_t)(-dl));
        return neg_res ? (fmt.mask ^ pos_w) : pos_w;
    }
};

struct SeriesData {
    std::string name;
    bool is_sbp = false;
    std::vector<double> prec_x, prec_y;
    std::vector<double> sqrt_x, sqrt_y;
    std::vector<double> exp_x, exp_y;
    std::vector<double> log_x, log_y;
    double sqrt_eps = 0.0, sqrt_med = std::numeric_limits<double>::quiet_NaN();
    double exp_eps = 0.0, exp_med = std::numeric_limits<double>::quiet_NaN();
    double log_eps = 0.0, log_med = std::numeric_limits<double>::quiet_NaN();
};

static double median_val(std::vector<double> &v) {
    if (v.empty()) return std::numeric_limits<double>::quiet_NaN();
    std::sort(v.begin(), v.end());
    size_t m = v.size() / 2;
    return (v.size() % 2) ? v[m] : 0.5 * (v[m - 1] + v[m]);
}

template <typename Fn>
static double time_evals_per_sec(Fn &&fn, size_t n_inputs) {
    if (n_inputs == 0) return 0.0;
    // Warmup
    volatile double sink_d = 0.0;
    sink_d = fn();
    size_t reps = 1;
    double elapsed = 0.0;
    while (true) {
        auto t0 = std::chrono::steady_clock::now();
        double acc = 0.0;
        for (size_t r = 0; r < reps; ++r) acc += fn();
        auto t1 = std::chrono::steady_clock::now();
        sink_d = acc;
        elapsed = std::chrono::duration<double>(t1 - t0).count();
        if (elapsed >= 0.012 || reps >= 262144) break;
        if (elapsed < 0.0005) reps *= 16;
        else if (elapsed < 0.003) reps *= 4;
        else reps *= 2;
    }
    (void)sink_d;
    return (elapsed > 0.0) ? ((double)reps * (double)n_inputs) / elapsed : 0.0;
}

static inline double digits_from_rel(__float128 rel, double exact_cap) {
    if (rel <= 0.0Q) return exact_cap;
    double d = (double)(-log10q(rel));
    if (!std::isfinite(d)) return exact_cap;
    return std::min(d, exact_cap);
}

static inline double jitter(size_t i, size_t s) {
    return std::fmod((double)i * 0.38196601125 + (double)s * 0.61803398875, 1.0) - 0.5;
}

static SeriesData bench_sbp_triad(const std::string &name, sbp_preset_t preset, sbp_base_t base,
                                  double lo_pow2, double hi_pow2,
                                  double prec_lo, double prec_hi) {
    SbpTriadCtx ctx = SbpTriadCtx::make(preset, base);
    SeriesData sd;
    sd.name = name;
    sd.is_sbp = true;

    const __float128 LN10_Q = logq(10.0Q);
    const double lo_log10 = lo_pow2 * std::log10(2.0);
    const double hi_log10 = hi_pow2 * std::log10(2.0);
    const double lo_exp = lo_pow2 * M_LN2;
    const double hi_exp = hi_pow2 * M_LN2;
    const double cap = ctx.half_ulp_digits;

    // 1. Precision across range
    const size_t NP = 61, SP = 32;
    const double pstep = (prec_hi - prec_lo) / double(NP - 1);
    sd.prec_x.resize(NP);
    sd.prec_y.assign(NP, std::numeric_limits<double>::quiet_NaN());
    for (size_t i = 0; i < NP; ++i) {
        double c = prec_lo + double(i) * pstep;
        sd.prec_x[i] = c;
        __float128 max_rel = 0.0Q;
        size_t ok = 0;
        for (size_t s = 0; s < SP; ++s) {
            __float128 x = expq((__float128)(c + jitter(i, s) * pstep * 0.85) * LN10_Q);
            uint64_t w = ctx.from_q(x);
            __float128 back = 0.0Q;
            if (!ctx.to_q(w, back) || back <= 0.0Q) continue;
            __float128 rel = fabsq(back - x) / x;
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= SP / 2 && max_rel < 0.5Q) {
            sd.prec_y[i] = digits_from_rel(max_rel, cap);
        }
    }

    // 2. Triad accuracy (sqrt, exp, log) across 20 bins x 16 samples
    const size_t NB = 20, SB = 16;
    const double lstep = (hi_log10 - lo_log10) / double(NB - 1);
    const double estep = (hi_exp - lo_exp) / double(NB - 1);
    sd.sqrt_x.resize(NB); sd.sqrt_y.assign(NB, std::numeric_limits<double>::quiet_NaN());
    sd.exp_x.resize(NB);  sd.exp_y.assign(NB, std::numeric_limits<double>::quiet_NaN());
    sd.log_x.resize(NB);  sd.log_y.assign(NB, std::numeric_limits<double>::quiet_NaN());

    std::vector<double> sqrt_all, exp_all, log_all;
    std::vector<uint64_t> sqrt_in, exp_in, log_in;

    for (size_t i = 0; i < NB; ++i) {
        double lc = lo_log10 + double(i) * lstep;
        double ec = lo_exp + double(i) * estep;
        sd.sqrt_x[i] = lc;
        sd.log_x[i] = lc;
        sd.exp_x[i] = ec;

        double w_sqrt = 1e9, w_exp = 1e9, w_log = 1e9;
        size_t ok_s = 0, ok_e = 0, ok_l = 0;
        for (size_t s = 0; s < SB; ++s) {
            __float128 x_d = expq((__float128)(lc + jitter(i, s) * lstep * 0.85) * LN10_Q);
            uint64_t wx = ctx.from_q(x_d);
            __float128 xv = 0.0Q;
            if (ctx.to_q(wx, xv) && xv > 0.0Q) {
                if (s < 4) sqrt_in.push_back(wx);
                uint64_t wy = ctx.sqrt_w(wx);
                __float128 yv = 0.0Q;
                if (ctx.to_q(wy, yv) && yv > 0.0Q) {
                    __float128 yref = sqrtq(xv);
                    double dig = digits_from_rel(fabsq(yv - yref) / yref, cap);
                    w_sqrt = std::min(w_sqrt, dig);
                    sqrt_all.push_back(dig);
                    ++ok_s;
                }
                __float128 lref = logq(xv);
                if (fabsq(lref) > 1e-18Q) {
                    if (s < 4) log_in.push_back(wx);
                    uint64_t wl = ctx.log_w(wx);
                    __float128 lv = 0.0Q;
                    if (ctx.to_q(wl, lv) && lv != 0.0Q) {
                        double dig = digits_from_rel(fabsq(lv - lref) / fabsq(lref), cap);
                        w_log = std::min(w_log, dig);
                        log_all.push_back(dig);
                        ++ok_l;
                    }
                }
            }
            __float128 xe = (__float128)(ec + jitter(i, s) * estep * 0.85);
            uint64_t wxe = ctx.from_q(xe);
            __float128 xev = 0.0Q;
            if (ctx.to_q(wxe, xev)) {
                if (s < 4) exp_in.push_back(wxe);
                uint64_t wye = ctx.exp_w(wxe);
                __float128 yev = 0.0Q;
                if (ctx.to_q(wye, yev) && yev > 0.0Q) {
                    __float128 yeref = expq(xev);
                    if (yeref > 0.0Q && !isinfq(yeref)) {
                        double dig = digits_from_rel(fabsq(yev - yeref) / yeref, cap);
                        w_exp = std::min(w_exp, dig);
                        exp_all.push_back(dig);
                        ++ok_e;
                    }
                }
            }
        }
        if (ok_s > 0) sd.sqrt_y[i] = w_sqrt;
        if (ok_e > 0) sd.exp_y[i] = w_exp;
        if (ok_l > 0) sd.log_y[i] = w_log;
    }

    sd.sqrt_med = median_val(sqrt_all);
    sd.exp_med = median_val(exp_all);
    sd.log_med = median_val(log_all);

    volatile uint64_t sink_u = 0;
    sd.sqrt_eps = time_evals_per_sec([&]() {
        uint64_t acc = 0;
        for (uint64_t w : sqrt_in) acc ^= ctx.sqrt_w(w);
        sink_u ^= acc;
        return (double)(acc & 1ULL);
    }, sqrt_in.size());
    sd.exp_eps = time_evals_per_sec([&]() {
        uint64_t acc = 0;
        for (uint64_t w : exp_in) acc ^= ctx.exp_w(w);
        sink_u ^= acc;
        return (double)(acc & 1ULL);
    }, exp_in.size());
    sd.log_eps = time_evals_per_sec([&]() {
        uint64_t acc = 0;
        for (uint64_t w : log_in) acc ^= ctx.log_w(w);
        sink_u ^= acc;
        return (double)(acc & 1ULL);
    }, log_in.size());
    (void)sink_u;

    return sd;
}

template <typename T>
static inline __float128 to_q128_generic(const T &v) {
    if constexpr (std::is_floating_point_v<T>) {
        return (__float128)v;
    } else {
        return (__float128)(long double)v;
    }
}

template <typename T>
static inline bool is_finite_generic(const T &v) {
    if constexpr (std::is_floating_point_v<T>) {
        return std::isfinite(v);
    } else {
        long double d = (long double)v;
        return std::isfinite(d);
    }
}

template <typename T>
static inline T from_q128_generic(__float128 x) {
    if constexpr (std::is_floating_point_v<T>) {
        return (T)x;
    } else {
        return T((long double)x);
    }
}

template <typename T>
static inline T call_sqrt(const T &x) {
    if constexpr (std::is_floating_point_v<T>) return std::sqrt(x);
    else return sqrt(x);
}

template <typename T>
static inline T call_exp(const T &x) {
    if constexpr (std::is_floating_point_v<T>) return std::exp(x);
    else return exp(x);
}

template <typename T>
static inline T call_log(const T &x) {
    if constexpr (std::is_floating_point_v<T>) return std::log(x);
    else return log(x);
}

// Estimate exact-match decimal digit ceiling for type T near 1.0 using next-value spacing.
template <typename T>
static double estimate_half_ulp_digits(double fallback_cap) {
    __float128 one = 1.0Q;
    __float128 lo = 1e-18Q, hi = 0.5Q;
    for (int it = 0; it < 64; ++it) {
        __float128 mid = 0.5Q * (lo + hi);
        T v = from_q128_generic<T>(one + mid);
        if (to_q128_generic<T>(v) == one) lo = mid;
        else hi = mid;
    }
    if (lo <= 0.0Q) return fallback_cap;
    double d = (double)(-log10q(lo));
    return std::isfinite(d) ? std::min(d, fallback_cap) : fallback_cap;
}

template <typename T>
static SeriesData bench_univ_triad(const std::string &name,
                                   double lo_pow2, double hi_pow2,
                                   double prec_lo, double prec_hi,
                                   double cap_digits) {
    SeriesData sd;
    sd.name = name;
    sd.is_sbp = false;

    const __float128 LN10_Q = logq(10.0Q);
    const double lo_log10 = lo_pow2 * std::log10(2.0);
    const double hi_log10 = hi_pow2 * std::log10(2.0);
    const double lo_exp = lo_pow2 * M_LN2;
    const double hi_exp = hi_pow2 * M_LN2;
    const double cap = std::max(cap_digits, estimate_half_ulp_digits<T>(cap_digits));

    // 1. Precision across range
    const size_t NP = 61, SP = 32;
    const double pstep = (prec_hi - prec_lo) / double(NP - 1);
    sd.prec_x.resize(NP);
    sd.prec_y.assign(NP, std::numeric_limits<double>::quiet_NaN());
    for (size_t i = 0; i < NP; ++i) {
        double c = prec_lo + double(i) * pstep;
        sd.prec_x[i] = c;
        __float128 max_rel = 0.0Q;
        size_t ok = 0;
        for (size_t s = 0; s < SP; ++s) {
            __float128 x = expq((__float128)(c + jitter(i, s) * pstep * 0.85) * LN10_Q);
            T v = from_q128_generic<T>(x);
            if (!is_finite_generic(v)) continue;
            __float128 back = to_q128_generic(v);
            if (back <= 0.0Q) continue;
            __float128 rel = fabsq(back - x) / x;
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= SP / 2 && max_rel < 0.5Q) {
            sd.prec_y[i] = digits_from_rel(max_rel, cap);
        }
    }

    // 2. Triad accuracy (sqrt, exp, log) across 20 bins x 16 samples
    const size_t NB = 20, SB = 16;
    const double lstep = (hi_log10 - lo_log10) / double(NB - 1);
    const double estep = (hi_exp - lo_exp) / double(NB - 1);
    sd.sqrt_x.resize(NB); sd.sqrt_y.assign(NB, std::numeric_limits<double>::quiet_NaN());
    sd.exp_x.resize(NB);  sd.exp_y.assign(NB, std::numeric_limits<double>::quiet_NaN());
    sd.log_x.resize(NB);  sd.log_y.assign(NB, std::numeric_limits<double>::quiet_NaN());

    std::vector<double> sqrt_all, exp_all, log_all;
    std::vector<T> sqrt_in, exp_in, log_in;

    for (size_t i = 0; i < NB; ++i) {
        double lc = lo_log10 + double(i) * lstep;
        double ec = lo_exp + double(i) * estep;
        sd.sqrt_x[i] = lc;
        sd.log_x[i] = lc;
        sd.exp_x[i] = ec;

        double w_sqrt = 1e9, w_exp = 1e9, w_log = 1e9;
        size_t ok_s = 0, ok_e = 0, ok_l = 0;
        for (size_t s = 0; s < SB; ++s) {
            __float128 x_d = expq((__float128)(lc + jitter(i, s) * lstep * 0.85) * LN10_Q);
            T tx = from_q128_generic<T>(x_d);
            if (is_finite_generic(tx)) {
                __float128 xv = to_q128_generic(tx);
                if (xv > 0.0Q) {
                    if (s < 4) sqrt_in.push_back(tx);
                    T ty = call_sqrt(tx);
                    if (is_finite_generic(ty)) {
                        __float128 yv = to_q128_generic(ty);
                        if (yv > 0.0Q) {
                            __float128 yref = sqrtq(xv);
                            double dig = digits_from_rel(fabsq(yv - yref) / yref, cap);
                            w_sqrt = std::min(w_sqrt, dig);
                            sqrt_all.push_back(dig);
                            ++ok_s;
                        }
                    }
                    __float128 lref = logq(xv);
                    if (fabsq(lref) > 1e-18Q) {
                        if (s < 4) log_in.push_back(tx);
                        T tl = call_log(tx);
                        if (is_finite_generic(tl)) {
                            __float128 lv = to_q128_generic(tl);
                            if (lv != 0.0Q) {
                                double dig = digits_from_rel(fabsq(lv - lref) / fabsq(lref), cap);
                                w_log = std::min(w_log, dig);
                                log_all.push_back(dig);
                                ++ok_l;
                            }
                        }
                    }
                }
            }
            __float128 xe = (__float128)(ec + jitter(i, s) * estep * 0.85);
            T txe = from_q128_generic<T>(xe);
            if (is_finite_generic(txe)) {
                __float128 xev = to_q128_generic(txe);
                if (s < 4) exp_in.push_back(txe);
                T tye = call_exp(txe);
                if (is_finite_generic(tye)) {
                    __float128 yev = to_q128_generic(tye);
                    if (yev > 0.0Q) {
                        __float128 yeref = expq(xev);
                        if (yeref > 0.0Q && !isinfq(yeref)) {
                            double dig = digits_from_rel(fabsq(yev - yeref) / yeref, cap);
                            w_exp = std::min(w_exp, dig);
                            exp_all.push_back(dig);
                            ++ok_e;
                        }
                    }
                }
            }
        }
        if (ok_s > 0) sd.sqrt_y[i] = w_sqrt;
        if (ok_e > 0) sd.exp_y[i] = w_exp;
        if (ok_l > 0) sd.log_y[i] = w_log;
    }

    sd.sqrt_med = median_val(sqrt_all);
    sd.exp_med = median_val(exp_all);
    sd.log_med = median_val(log_all);

    volatile double sink_d = 0.0;
    sd.sqrt_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (const T &x : sqrt_in) {
            T y = call_sqrt(x);
            acc += (double)(long double)y;
        }
        sink_d = acc;
        return acc;
    }, sqrt_in.size());
    sd.exp_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (const T &x : exp_in) {
            T y = call_exp(x);
            acc += (double)(long double)y;
        }
        sink_d = acc;
        return acc;
    }, exp_in.size());
    sd.log_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (const T &x : log_in) {
            T y = call_log(x);
            acc += (double)(long double)y;
        }
        sink_d = acc;
        return acc;
    }, log_in.size());
    (void)sink_d;

    return sd;
}

static void emit_arr(const std::string &key, const std::vector<double> &vals, int prec, bool comma) {
    std::cout << "          \"" << key << "\": [";
    for (size_t i = 0; i < vals.size(); ++i) {
        if (i) std::cout << ",";
        if (std::isfinite(vals[i])) {
            std::cout << std::fixed << std::setprecision(prec) << vals[i];
        } else {
            std::cout << "null";
        }
    }
    std::cout << "]" << (comma ? "," : "") << "\n";
}

static void emit_num(const std::string &key, double v, int prec, bool comma) {
    std::cout << "            \"" << key << "\": ";
    if (std::isfinite(v)) std::cout << std::fixed << std::setprecision(prec) << v;
    else std::cout << "null";
    std::cout << (comma ? "," : "") << "\n";
}

static void emit_class(const std::string &cls_key, int width, double lo_pow2, double hi_pow2,
                       const std::vector<SeriesData> &series, bool comma) {
    double lo_log10 = lo_pow2 * std::log10(2.0);
    double hi_log10 = hi_pow2 * std::log10(2.0);
    std::cout << "  \"" << cls_key << "\": {\n";
    std::cout << "    \"width\": " << width << ",\n";
    std::cout << "    \"lo_pow2\": " << std::fixed << std::setprecision(1) << lo_pow2 << ",\n";
    std::cout << "    \"hi_pow2\": " << std::fixed << std::setprecision(1) << hi_pow2 << ",\n";
    std::cout << "    \"domain_lo_log10\": " << std::fixed << std::setprecision(4) << lo_log10 << ",\n";
    std::cout << "    \"domain_hi_log10\": " << std::fixed << std::setprecision(4) << hi_log10 << ",\n";
    std::cout << "    \"series\": [\n";
    for (size_t i = 0; i < series.size(); ++i) {
        const auto &s = series[i];
        std::cout << "        {\n";
        std::cout << "          \"name\": \"" << s.name << "\",\n";
        std::cout << "          \"is_sbp\": " << (s.is_sbp ? "true" : "false") << ",\n";
        emit_arr("prec_x", s.prec_x, 3, true);
        emit_arr("prec_y", s.prec_y, 3, true);
        emit_arr("sqrt_x", s.sqrt_x, 3, true);
        emit_arr("sqrt_y", s.sqrt_y, 3, true);
        emit_arr("exp_x", s.exp_x, 3, true);
        emit_arr("exp_y", s.exp_y, 3, true);
        emit_arr("log_x", s.log_x, 3, true);
        emit_arr("log_y", s.log_y, 3, true);
        std::cout << "          \"cost\": {\n";
        emit_num("sqrt_eps", s.sqrt_eps, 1, true);
        emit_num("sqrt_med", s.sqrt_med, 3, true);
        emit_num("exp_eps", s.exp_eps, 1, true);
        emit_num("exp_med", s.exp_med, 3, true);
        emit_num("log_eps", s.log_eps, 1, true);
        emit_num("log_med", s.log_med, 3, false);
        std::cout << "          }\n";
        std::cout << "        }" << (i + 1 < series.size() ? "," : "") << "\n";
    }
    std::cout << "    ]\n";
    std::cout << "  }" << (comma ? "," : "") << "\n";
}

int main() {
    std::cout << "{\n";

    // Width 8: 2^-6.0 .. 2^7.9
    {
        constexpr double LO2 = -6.0, HI2 = 7.9, PLO = -3.8, PHI = 4.4;
        std::vector<SeriesData> s8;
        s8.push_back(bench_sbp_triad("SBP8 (base 10)",      SBP_8, SBP_BASE_10,      LO2, HI2, PLO, PHI));
        s8.push_back(bench_sbp_triad("SBP8 (base e)",       SBP_8, SBP_BASE_E,       LO2, HI2, PLO, PHI));
        s8.push_back(bench_sbp_triad("SBP8 (base plastic)", SBP_8, SBP_BASE_PLASTIC, LO2, HI2, PLO, PHI));
        s8.push_back(bench_univ_triad<cfloat<8, 4, uint8_t, true, false, false>>("cfloat<8,4>",  LO2, HI2, PLO, PHI, 1.505));
        s8.push_back(bench_univ_triad<posit<8, 2>>                               ("posit<8,2>",   LO2, HI2, PLO, PHI, 1.505));
        s8.push_back(bench_univ_triad<takum<8, 3, uint8_t>>                      ("takum<8>",     LO2, HI2, PLO, PHI, 1.505));
        s8.push_back(bench_univ_triad<takum_log<8, 3, uint8_t>>                  ("takum_log<8>", LO2, HI2, PLO, PHI, 1.505));
        s8.push_back(bench_univ_triad<lns<8, 6, uint8_t>>                        ("lns<8,6>",     LO2, HI2, PLO, PHI, 2.408));
        s8.push_back(bench_univ_triad<fixpnt<8, 4, true, uint8_t>>               ("fixpnt<8,4>",  LO2, HI2, PLO, PHI, 2.408));
        emit_class("w8", 8, LO2, HI2, s8, true);
    }

    // Width 16: 2^-14.0 .. 2^16.0
    {
        constexpr double LO2 = -14.0, HI2 = 16.0, PLO = -9.0, PHI = 9.6;
        std::vector<SeriesData> s16;
        s16.push_back(bench_sbp_triad("SBP16 (base 10)",      SBP_16, SBP_BASE_10,      LO2, HI2, PLO, PHI));
        s16.push_back(bench_sbp_triad("SBP16 (base e)",       SBP_16, SBP_BASE_E,       LO2, HI2, PLO, PHI));
        s16.push_back(bench_sbp_triad("SBP16 (base plastic)", SBP_16, SBP_BASE_PLASTIC, LO2, HI2, PLO, PHI));
        s16.push_back(bench_univ_triad<cfloat<16, 5, uint16_t, true, false, false>>("cfloat<16,5>",    LO2, HI2, PLO, PHI, 3.612));
        s16.push_back(bench_univ_triad<posit<16, 2>>                                ("posit<16,2>",     LO2, HI2, PLO, PHI, 3.913));
        s16.push_back(bench_univ_triad<bposit16>                                    ("bposit<16,6,5>",  LO2, HI2, PLO, PHI, 3.010));
        s16.push_back(bench_univ_triad<takum<16, 3, uint16_t>>                      ("takum<16>",       LO2, HI2, PLO, PHI, 3.913));
        s16.push_back(bench_univ_triad<takum_log<16, 3, uint16_t>>                  ("takum_log<16>",   LO2, HI2, PLO, PHI, 3.913));
        s16.push_back(bench_univ_triad<lns<16, 12, uint16_t>>                       ("lns<16,12>",      LO2, HI2, PLO, PHI, 4.214));
        s16.push_back(bench_univ_triad<fixpnt<16, 8, true, uint16_t>>               ("fixpnt<16,8>",    LO2, HI2, PLO, PHI, 4.816));
        s16.push_back(bench_univ_triad<bfloat16>                                    ("bfloat16",        LO2, HI2, PLO, PHI, 2.709));
        emit_class("w16", 16, LO2, HI2, s16, true);
    }

    // Width 32: 2^-120.0 .. 2^120.0
    {
        constexpr double LO2 = -120.0, HI2 = 120.0, PLO = -70.0, PHI = 70.0;
        std::vector<SeriesData> s32;
        s32.push_back(bench_sbp_triad("SBP32 (base e)",       SBP_32, SBP_BASE_E,       LO2, HI2, PLO, PHI));
        s32.push_back(bench_sbp_triad("SBP32 (base 2)",       SBP_32, SBP_BASE_2,       LO2, HI2, PLO, PHI));
        s32.push_back(bench_sbp_triad("SBP32 (base plastic)", SBP_32, SBP_BASE_PLASTIC, LO2, HI2, PLO, PHI));
        s32.push_back(bench_univ_triad<cfloat<32, 8, uint32_t, true, false, false>>("cfloat<32,8>",    LO2, HI2, PLO, PHI, 7.526));
        s32.push_back(bench_univ_triad<posit<32, 2>>                                ("posit<32,2>",     LO2, HI2, PLO, PHI, 8.730));
        s32.push_back(bench_univ_triad<bposit32>                                    ("bposit<32,6,5>",  LO2, HI2, PLO, PHI, 7.827));
        s32.push_back(bench_univ_triad<takum<32, 3, uint32_t>>                      ("takum<32>",       LO2, HI2, PLO, PHI, 8.730));
        s32.push_back(bench_univ_triad<takum_log<32, 3, uint32_t>>                  ("takum_log<32>",   LO2, HI2, PLO, PHI, 8.730));
        s32.push_back(bench_univ_triad<lns<32, 24, uint32_t>>                       ("lns<32,24>",      LO2, HI2, PLO, PHI, 7.827));
        s32.push_back(bench_univ_triad<fixpnt<32, 16, true, uint32_t>>              ("fixpnt<32,16>",   LO2, HI2, PLO, PHI, 9.633));
        s32.push_back(bench_univ_triad<float>                                       ("float",           LO2, HI2, PLO, PHI, 7.526));
        emit_class("w32", 32, LO2, HI2, s32, true);
    }

    // Width 64: 2^-192.0 .. 2^192.0
    {
        constexpr double LO2 = -192.0, HI2 = 192.0, PLO = -115.0, PHI = 115.0;
        std::vector<SeriesData> s64;
        s64.push_back(bench_sbp_triad("SBP64 (base e)",       SBP_64, SBP_BASE_E,       LO2, HI2, PLO, PHI));
        s64.push_back(bench_sbp_triad("SBP64 (base 2)",       SBP_64, SBP_BASE_2,       LO2, HI2, PLO, PHI));
        s64.push_back(bench_sbp_triad("SBP64 (base plastic)", SBP_64, SBP_BASE_PLASTIC, LO2, HI2, PLO, PHI));
        s64.push_back(bench_univ_triad<cfloat<64, 11, uint64_t, true, false, false>>("cfloat<64,11>",   LO2, HI2, PLO, PHI, 16.256));
        s64.push_back(bench_univ_triad<posit<64, 2>>                                 ("posit<64,2>",    LO2, HI2, PLO, PHI, 18.363));
        s64.push_back(bench_univ_triad<bposit64>                                     ("bposit<64,6,5>", LO2, HI2, PLO, PHI, 17.460));
        s64.push_back(bench_univ_triad<takum<64, 3, uint64_t>>                       ("takum<64>",      LO2, HI2, PLO, PHI, 17.460));
        s64.push_back(bench_univ_triad<fixpnt<64, 32, true, uint64_t>>               ("fixpnt<64,32>",  LO2, HI2, PLO, PHI, 19.266));
        s64.push_back(bench_univ_triad<double>                                       ("double",         LO2, HI2, PLO, PHI, 16.256));
        emit_class("w64", 64, LO2, HI2, s64, false);
    }

    std::cout << "}\n";
    return 0;
}
