/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
// Exports:
//   (A) Complex Ops Triad (SBP Polar P00G & L_C N07/P00J pure SDK offset math, zero precomputed
//       tables, zero float conversions in op loops) vs. iterative K-stage CORDIC and Cartesian complex.
//   (B) Forced Chaotic Lorenz-96 (P87al, N = 4 Chebyshev-Mertens dimension, F = 9..32, RK4, dt = 0.01,
//       NO relaxers / NO projection / NO damping) using SBP (rho, theta) real-space words with
//       sbp_polar_pack/unpack/neg, sbp_log_offset_add/sub (P00F.vadd), sbp_convert_offset_format,
//       sbp_scale_format, and sbp_round_half_away — ZERO double/float conversions inside the RK4 loop.
//
// Compile inside stillwater/universal:latest:
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp.c -o /tmp/sbp.o
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o
//   g++ -std=c++20 -fext-numeric-literals -O3 -march=native -I/work/sdk/c \
//       /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /work/sdk/bench/export_complex_and_l96.cpp \
//       -o /tmp/export_complex_and_l96 -lm -lquadmath

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <quadmath.h>
#include <string>
#include <type_traits>
#include <vector>

#include "sbp.hpp"

#include <universal/number/bfloat16/bfloat16.hpp>
#include <universal/number/cfloat/cfloat.hpp>
#include <universal/number/posit/posit.hpp>

using namespace sw::universal;

static inline double jitter(size_t i, size_t s) {
    return std::fmod((double)i * 0.38196601125 + (double)s * 0.61803398875, 1.0) - 0.5;
}

static double median_val(std::vector<double> &v) {
    if (v.empty()) return std::numeric_limits<double>::quiet_NaN();
    std::sort(v.begin(), v.end());
    size_t m = v.size() / 2;
    return (v.size() % 2) ? v[m] : 0.5 * (v[m - 1] + v[m]);
}

template <typename Fn>
static double time_evals_per_sec(Fn &&fn, size_t n_inputs) {
    if (n_inputs == 0) return 0.0;
    volatile double sink = 0.0;
    sink = fn();
    size_t reps = 1;
    double elapsed = 0.0;
    while (true) {
        auto t0 = std::chrono::steady_clock::now();
        double acc = 0.0;
        for (size_t r = 0; r < reps; ++r) acc += fn();
        auto t1 = std::chrono::steady_clock::now();
        sink = acc;
        elapsed = std::chrono::duration<double>(t1 - t0).count();
        if (elapsed >= 0.012 || reps >= 262144) break;
        if (elapsed < 0.0005) reps *= 16;
        else if (elapsed < 0.003) reps *= 4;
        else reps *= 2;
    }
    (void)sink;
    return (elapsed > 0.0) ? ((double)reps * (double)n_inputs) / elapsed : 0.0;
}

struct QComplex {
    __float128 re, im;
};

static inline QComplex q_mul(QComplex a, QComplex b) {
    return { a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re };
}
static inline QComplex q_div(QComplex a, QComplex b) {
    __float128 d = b.re * b.re + b.im * b.im;
    return { (a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d };
}
static inline QComplex q_rot_recip(QComplex a, __float128 dtheta) {
    __float128 c = cosq(dtheta), s = sinq(dtheta);
    QComplex r = { a.re * c - a.im * s, a.re * s + a.im * c };
    __float128 d = r.re * r.re + r.im * r.im;
    return { r.re / d, -r.im / d };
}
static inline QComplex q_chain_step(QComplex z, QComplex m, QComplex d, __float128 dtheta) {
    z = q_mul(z, m);
    z = q_div(z, d);
    __float128 c = cosq(dtheta), s = sinq(dtheta);
    z = { z.re * c - z.im * s, z.re * s + z.im * c };
    z.im = -z.im; // conj
    __float128 den = z.re * z.re + z.im * z.im;
    return { z.re / den, -z.im / den };
}
static inline double q_rel_digits(QComplex got, QComplex ref, double cap) {
    __float128 dr = got.re - ref.re, di = got.im - ref.im;
    __float128 num = sqrtq(dr * dr + di * di);
    __float128 den = sqrtq(ref.re * ref.re + ref.im * ref.im);
    if (den <= 0.0Q || !finiteq(num) || !finiteq(den)) return std::numeric_limits<double>::quiet_NaN();
    __float128 rel = num / den;
    if (rel <= 0.0Q) return cap;
    double dg = (double)(-log10q(rel));
    return std::isfinite(dg) ? std::min(dg, cap) : cap;
}

// ============================================================================
// PART A: Complex Ops Triad (SBP Polar/L_C SDK vs iterative CORDIC vs Cartesian)
// ============================================================================

struct ComplexSeries {
    std::string name;
    bool is_sbp = false;
    std::vector<double> r_x, mul_y, div_y, rot_y;
    std::vector<int> chain_x;
    std::vector<double> chain_y;
    std::vector<double> offset_chain_y;
    double mul_eps = 0.0, mul_med = std::numeric_limits<double>::quiet_NaN();
    double div_eps = 0.0, div_med = std::numeric_limits<double>::quiet_NaN();
    double rot_eps = 0.0, rot_med = std::numeric_limits<double>::quiet_NaN();
    double add_eps = 0.0, add_med = std::numeric_limits<double>::quiet_NaN();
};

static constexpr double R_LO = -4.0, R_HI = 4.0;
static constexpr size_t N_RBINS = 17, SUB_R = 16;
static const std::array<int, 21> CHAIN_STEPS = {
    1, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100
};

static ComplexSeries bench_sbp_polar(const std::string &name, uint8_t wr, uint8_t wt, bool use_cx_lc) {
    ComplexSeries cs;
    cs.name = name;
    cs.is_sbp = true;
    const uint64_t Hr = 1ULL << (wr - 1);
    const uint64_t Ft = 1ULL << wt;
    const uint64_t Qr = 1ULL << (wr - 5); // base-2: +-16 octaves = +-4.8 decades across all wr >= 8
    const __float128 Qr_q = (__float128)Qr;
    const __float128 Ft_q = (__float128)Ft;
    const __float128 TWO_PI = 2.0Q * M_PIq;
    const __float128 cap_r = -log10q(expm1q(0.5Q * M_LN2q / Qr_q));
    const __float128 cap_t = -log10q(M_PIq / Ft_q);
    const double cap = (double)std::min(cap_r, cap_t);

    auto encode = [&](__float128 r, __float128 ang) -> sbp::Polar {
        __float128 rho_f = (__float128)Hr + (log2q(r) * Qr_q);
        int64_t rho_i = (int64_t)llroundq(rho_f);
        rho_i = std::max<int64_t>(2, std::min<int64_t>((int64_t)(2 * Hr - 3), rho_i));
        __float128 th_norm = fmodq(ang / TWO_PI, 1.0Q);
        if (th_norm < 0.0Q) th_norm += 1.0Q;
        uint64_t th = (uint64_t)llroundq(th_norm * Ft_q) & (Ft - 1ULL);
        return sbp::Polar::from(wr, wt, (uint64_t)rho_i, th);
    };
    auto decode = [&](sbp::Polar p) -> QComplex {
        sbp_polar_t u = sbp_polar_unpack(wr, wt, p.bits);
        __float128 r = exp2q((__float128)((int64_t)u.rho - (int64_t)Hr) / Qr_q);
        __float128 th = ((__float128)u.theta / Ft_q) * TWO_PI;
        return { r * cosq(th), r * sinq(th) };
    };
    auto rot_recip = [&](sbp::Polar z, uint64_t dth) -> sbp::Polar {
        sbp::Polar rot = z + sbp::Polar::from(wr, wt, 0ULL, dth); // pure SDK phase offset add
        return use_cx_lc ? sbp::Polar(wr, wt, sbp_cx_recip(wr, wt, rot.bits)) : rot.recip();
    };
    auto step_chain = [&](sbp::Polar z, sbp::Polar m, sbp::Polar d, uint64_t dth) -> sbp::Polar {
        z = z * m;
        z = z / d;
        z = z + sbp::Polar::from(wr, wt, 0ULL, dth);
        z = use_cx_lc ? sbp::Polar(wr, wt, sbp_cx_conj(wr, wt, z.bits)) : (~z);
        return use_cx_lc ? sbp::Polar(wr, wt, sbp_cx_recip(wr, wt, z.bits)) : z.recip();
    };

    const double step_r = (R_HI - R_LO) / double(N_RBINS - 1);
    cs.r_x.resize(N_RBINS);
    cs.mul_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());
    cs.div_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());
    cs.rot_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());

    std::vector<double> ma, da, ra, aa;
    std::vector<sbp::Polar> in_a, in_b;
    std::vector<uint64_t> in_dth;

    for (size_t i = 0; i < N_RBINS; ++i) {
        double lc = R_LO + double(i) * step_r;
        cs.r_x[i] = lc;
        double wm = 1e9, wd = 1e9, wrd = 1e9;
        size_t okm = 0, okd = 0, okr = 0;
        for (size_t s = 0; s < SUB_R; ++s) {
            __float128 r1 = powq(10.0Q, (__float128)(lc + jitter(i, s) * step_r * 0.8));
            __float128 a1 = (__float128)(0.37 + 0.41 * (double)s + 0.13 * (double)i);
            __float128 r2 = powq(10.0Q, (__float128)(0.25 * jitter(s, i)));
            __float128 a2 = (__float128)(0.73 + 0.19 * (double)s);
            __float128 dth_q = (__float128)(0.51 + 0.23 * (double)s);
            sbp::Polar z1 = encode(r1, a1);
            sbp::Polar z2 = encode(r2, a2);
            uint64_t dth = (uint64_t)llroundq((dth_q / TWO_PI) * Ft_q) & (Ft - 1ULL);
            __float128 dth_exact = ((__float128)dth / Ft_q) * TWO_PI;

            QComplex q1 = decode(z1), q2 = decode(z2);
            if (s < 4) { in_a.push_back(z1); in_b.push_back(z2); in_dth.push_back(dth); }

            double dm = q_rel_digits(decode(z1 * z2), q_mul(q1, q2), cap);
            if (std::isfinite(dm)) { wm = std::min(wm, dm); ma.push_back(dm); ++okm; }

            double dd = q_rel_digits(decode(z1 / z2), q_div(q1, q2), cap);
            if (std::isfinite(dd)) { wd = std::min(wd, dd); da.push_back(dd); ++okd; }

            double dr = q_rel_digits(decode(rot_recip(z1, dth)), q_rot_recip(q1, dth_exact), cap);
            if (std::isfinite(dr)) { wrd = std::min(wrd, dr); ra.push_back(dr); ++okr; }

            uint64_t rt_bits = sbp_polar_sub(wr, wt, sbp_polar_add(wr, wt, z1.bits, z2.bits), z2.bits);
            double da_rt = q_rel_digits(decode(sbp::Polar(wr, wt, rt_bits)), q1, cap);
            if (std::isfinite(da_rt)) aa.push_back(da_rt);
        }
        if (okm) cs.mul_y[i] = wm;
        if (okd) cs.div_y[i] = wd;
        if (okr) cs.rot_y[i] = wrd;
    }
    cs.mul_med = median_val(ma);
    cs.div_med = median_val(da);
    cs.rot_med = median_val(ra);
    cs.add_med = median_val(aa);

    // 100-step 5-op chain + 100-step polar offset add/sub round-trip (0-ULP)
    sbp::Polar zc = encode(1.37Q, 0.42Q);
    sbp::Polar z_rt = zc;
    sbp::Polar mc = encode(1.03Q, 0.17Q);
    sbp::Polar dc = encode(1.01Q, 0.11Q);
    uint64_t dth_c = (uint64_t)llroundq((0.29Q / TWO_PI) * Ft_q) & (Ft - 1ULL);
    __float128 dth_c_q = ((__float128)dth_c / Ft_q) * TWO_PI;
    QComplex qz = decode(zc), qm = decode(mc), qd = decode(dc);
    const QComplex qz0 = qz;
    size_t ptr = 0;
    for (int st = 1; st <= 100; ++st) {
        zc = step_chain(zc, mc, dc, dth_c);
        qz = q_chain_step(qz, qm, qd, dth_c_q);
        uint64_t rt_tmp = sbp_polar_add(wr, wt, z_rt.bits, mc.bits);
        z_rt = sbp::Polar(wr, wt, sbp_polar_sub(wr, wt, rt_tmp, mc.bits));
        if (ptr < CHAIN_STEPS.size() && st == CHAIN_STEPS[ptr]) {
            cs.chain_x.push_back(st);
            cs.chain_y.push_back(q_rel_digits(decode(zc), qz, cap));
            cs.offset_chain_y.push_back(q_rel_digits(decode(z_rt), qz0, cap));
            ++ptr;
        }
    }

    // Cost timing (zero conversions inside loops)
    volatile uint64_t sink = 0;
    cs.mul_eps = time_evals_per_sec([&]() {
        uint64_t acc = 0;
        for (size_t k = 0; k < in_a.size(); ++k) acc ^= (in_a[k] * in_b[k]).bits;
        sink ^= acc;
        return (double)(acc & 1ULL);
    }, in_a.size());
    cs.div_eps = time_evals_per_sec([&]() {
        uint64_t acc = 0;
        for (size_t k = 0; k < in_a.size(); ++k) acc ^= (in_a[k] / in_b[k]).bits;
        sink ^= acc;
        return (double)(acc & 1ULL);
    }, in_a.size());
    cs.rot_eps = time_evals_per_sec([&]() {
        uint64_t acc = 0;
        for (size_t k = 0; k < in_a.size(); ++k) acc ^= rot_recip(in_a[k], in_dth[k]).bits;
        sink ^= acc;
        return (double)(acc & 1ULL);
    }, in_a.size());
    cs.add_eps = time_evals_per_sec([&]() {
        uint64_t acc = 0;
        for (size_t k = 0; k < in_a.size(); ++k) acc ^= sbp_polar_add(wr, wt, in_a[k].bits, in_b[k].bits);
        sink ^= acc;
        return (double)(acc & 1ULL);
    }, in_a.size());
    (void)sink;
    return cs;
}

// Classical live iterative K-stage CORDIC (NOT precomputed outputs)
struct CordicCtx {
    int stages;
    std::vector<double> pow2, atan_tbl;
    double gain_K = 1.0;

    explicit CordicCtx(int st) : stages(st), pow2(st), atan_tbl(st) {
        double kprod = 1.0;
        for (int i = 0; i < st; ++i) {
            pow2[i] = std::ldexp(1.0, -i);
            atan_tbl[i] = std::atan(pow2[i]);
            kprod *= 1.0 / std::sqrt(1.0 + pow2[i] * pow2[i]);
        }
        gain_K = kprod;
    }
    inline std::pair<double, double> rotate(double x, double y, double z) const {
        while (z > M_PI) z -= 2.0 * M_PI;
        while (z < -M_PI) z += 2.0 * M_PI;
        if (z > M_PI / 2.0) { x = -x; y = -y; z -= M_PI; }
        else if (z < -M_PI / 2.0) { x = -x; y = -y; z += M_PI; }
        for (int i = 0; i < stages; ++i) {
            double s = pow2[i];
            if (z >= 0.0) { double nx = x - y * s; y = y + x * s; x = nx; z -= atan_tbl[i]; }
            else          { double nx = x + y * s; y = y - x * s; x = nx; z += atan_tbl[i]; }
        }
        return { x * gain_K, y * gain_K };
    }
    inline std::pair<double, double> vectorize(double x, double y) const {
        double ang = 0.0;
        if (x < 0.0) {
            if (y >= 0.0) { double nx = y, ny = -x; x = nx; y = ny; ang = M_PI / 2.0; }
            else          { double nx = -y, ny = x; x = nx; y = ny; ang = -M_PI / 2.0; }
        }
        for (int i = 0; i < stages; ++i) {
            double s = pow2[i];
            if (y >= 0.0) { double nx = x + y * s; y = y - x * s; x = nx; ang += atan_tbl[i]; }
            else          { double nx = x - y * s; y = y + x * s; x = nx; ang -= atan_tbl[i]; }
        }
        return { x * gain_K, ang };
    }
};

static ComplexSeries bench_cordic(const std::string &name, int stages) {
    ComplexSeries cs;
    cs.name = name;
    cs.is_sbp = false;
    CordicCtx cc(stages);
    const double cap = (stages <= 16) ? 5.2 : 10.0;

    auto c_mul = [&](QComplex a, QComplex b) -> QComplex {
        auto [r1, t1] = cc.vectorize((double)a.re, (double)a.im);
        auto [r2, t2] = cc.vectorize((double)b.re, (double)b.im);
        auto [xr, yi] = cc.rotate(r1 * r2, 0.0, t1 + t2);
        return { (__float128)xr, (__float128)yi };
    };
    auto c_div = [&](QComplex a, QComplex b) -> QComplex {
        auto [r1, t1] = cc.vectorize((double)a.re, (double)a.im);
        auto [r2, t2] = cc.vectorize((double)b.re, (double)b.im);
        auto [xr, yi] = cc.rotate(r1 / r2, 0.0, t1 - t2);
        return { (__float128)xr, (__float128)yi };
    };
    auto c_rr = [&](QComplex a, double dth) -> QComplex {
        auto [xr, yi] = cc.rotate((double)a.re, (double)a.im, dth);
        auto [r, t] = cc.vectorize(xr, yi);
        auto [rr, ri] = cc.rotate(1.0 / r, 0.0, -t);
        return { (__float128)rr, (__float128)ri };
    };

    const double step_r = (R_HI - R_LO) / double(N_RBINS - 1);
    cs.r_x.resize(N_RBINS);
    cs.mul_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());
    cs.div_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());
    cs.rot_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());

    std::vector<double> ma, da, ra;
    std::vector<QComplex> in_a, in_b;
    std::vector<double> in_dth;

    for (size_t i = 0; i < N_RBINS; ++i) {
        double lc = R_LO + double(i) * step_r;
        cs.r_x[i] = lc;
        double wm = 1e9, wd = 1e9, wrd = 1e9;
        for (size_t s = 0; s < SUB_R; ++s) {
            __float128 r1 = powq(10.0Q, (__float128)(lc + jitter(i, s) * step_r * 0.8));
            __float128 a1 = (__float128)(0.37 + 0.41 * (double)s + 0.13 * (double)i);
            __float128 r2 = powq(10.0Q, (__float128)(0.25 * jitter(s, i)));
            __float128 a2 = (__float128)(0.73 + 0.19 * (double)s);
            double dth = 0.51 + 0.23 * (double)s;
            QComplex q1 = { r1 * cosq(a1), r1 * sinq(a1) };
            QComplex q2 = { r2 * cosq(a2), r2 * sinq(a2) };
            if (s < 4) { in_a.push_back(q1); in_b.push_back(q2); in_dth.push_back(dth); }
            double dm = q_rel_digits(c_mul(q1, q2), q_mul(q1, q2), cap);
            double dd = q_rel_digits(c_div(q1, q2), q_div(q1, q2), cap);
            double dr = q_rel_digits(c_rr(q1, dth), q_rot_recip(q1, (__float128)dth), cap);
            if (std::isfinite(dm)) { wm = std::min(wm, dm); ma.push_back(dm); }
            if (std::isfinite(dd)) { wd = std::min(wd, dd); da.push_back(dd); }
            if (std::isfinite(dr)) { wrd = std::min(wrd, dr); ra.push_back(dr); }
        }
        cs.mul_y[i] = wm; cs.div_y[i] = wd; cs.rot_y[i] = wrd;
    }
    cs.mul_med = median_val(ma); cs.div_med = median_val(da); cs.rot_med = median_val(ra);

    QComplex zc = { 1.37Q * cosq(0.42Q), 1.37Q * sinq(0.42Q) }, qz = zc;
    QComplex mc = { 1.03Q * cosq(0.17Q), 1.03Q * sinq(0.17Q) };
    QComplex dc = { 1.01Q * cosq(0.11Q), 1.01Q * sinq(0.11Q) };
    size_t ptr = 0;
    for (int st = 1; st <= 100; ++st) {
        zc = c_mul(zc, mc);
        zc = c_div(zc, dc);
        auto [rx, ry] = cc.rotate((double)zc.re, (double)zc.im, 0.29);
        auto [rm, rt] = cc.vectorize(rx, -ry); // rotate + conj
        auto [rr, ri] = cc.rotate(1.0 / rm, 0.0, -rt); // recip
        zc = { (__float128)rr, (__float128)ri };
        qz = q_chain_step(qz, mc, dc, 0.29Q);
        if (ptr < CHAIN_STEPS.size() && st == CHAIN_STEPS[ptr]) {
            cs.chain_x.push_back(st);
            cs.chain_y.push_back(q_rel_digits(zc, qz, cap));
            ++ptr;
        }
    }

    volatile double sink = 0.0;
    cs.mul_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (size_t k = 0; k < in_a.size(); ++k) { auto r = c_mul(in_a[k], in_b[k]); acc += (double)r.re; }
        sink = acc; return acc;
    }, in_a.size());
    cs.div_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (size_t k = 0; k < in_a.size(); ++k) { auto r = c_div(in_a[k], in_b[k]); acc += (double)r.re; }
        sink = acc; return acc;
    }, in_a.size());
    cs.rot_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (size_t k = 0; k < in_a.size(); ++k) { auto r = c_rr(in_a[k], in_dth[k]); acc += (double)r.re; }
        sink = acc; return acc;
    }, in_a.size());
    (void)sink;
    return cs;
}

template <typename T>
static inline T cast_from_q(__float128 x) {
    if constexpr (std::is_floating_point_v<T>) return (T)x;
    else return T((long double)x);
}
template <typename T>
static inline __float128 cast_to_q(const T &x) {
    if constexpr (std::is_floating_point_v<T>) return (__float128)x;
    else return (__float128)(long double)x;
}

template <typename T>
static ComplexSeries bench_cart_complex(const std::string &name, double cap) {
    ComplexSeries cs;
    cs.name = name;
    cs.is_sbp = false;
    struct CC { T re, im; };
    auto encode = [&](QComplex q) -> CC { return { cast_from_q<T>(q.re), cast_from_q<T>(q.im) }; };
    auto decode = [&](CC z) -> QComplex { return { cast_to_q(z.re), cast_to_q(z.im) }; };
    auto cmul = [&](CC a, CC b) -> CC { return { a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re }; };
    auto cdiv = [&](CC a, CC b) -> CC {
        T den = b.re * b.re + b.im * b.im;
        return { (a.re * b.re + a.im * b.im) / den, (a.im * b.re - a.re * b.im) / den };
    };
    auto crr = [&](CC a, T c, T s) -> CC {
        CC r = { a.re * c - a.im * s, a.re * s + a.im * c };
        T den = r.re * r.re + r.im * r.im;
        return { r.re / den, -r.im / den };
    };

    const double step_r = (R_HI - R_LO) / double(N_RBINS - 1);
    cs.r_x.resize(N_RBINS);
    cs.mul_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());
    cs.div_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());
    cs.rot_y.assign(N_RBINS, std::numeric_limits<double>::quiet_NaN());

    std::vector<double> ma, da, ra;
    std::vector<CC> in_a, in_b;
    std::vector<std::pair<T, T>> in_cs;

    for (size_t i = 0; i < N_RBINS; ++i) {
        double lc = R_LO + double(i) * step_r;
        cs.r_x[i] = lc;
        double wm = 1e9, wd = 1e9, wrd = 1e9;
        size_t okm = 0, okd = 0, okr = 0;
        for (size_t s = 0; s < SUB_R; ++s) {
            __float128 r1 = powq(10.0Q, (__float128)(lc + jitter(i, s) * step_r * 0.8));
            __float128 a1 = (__float128)(0.37 + 0.41 * (double)s + 0.13 * (double)i);
            __float128 r2 = powq(10.0Q, (__float128)(0.25 * jitter(s, i)));
            __float128 a2 = (__float128)(0.73 + 0.19 * (double)s);
            __float128 dth = (__float128)(0.51 + 0.23 * (double)s);
            CC z1 = encode({ r1 * cosq(a1), r1 * sinq(a1) });
            CC z2 = encode({ r2 * cosq(a2), r2 * sinq(a2) });
            T ct = cast_from_q<T>(cosq(dth)), st = cast_from_q<T>(sinq(dth));
            QComplex q1 = decode(z1), q2 = decode(z2);
            if (!finiteq(q1.re) || !finiteq(q1.im) || !finiteq(q2.re) || !finiteq(q2.im)) continue;
            if (q1.re == 0.0Q && q1.im == 0.0Q) continue;
            if (s < 4) { in_a.push_back(z1); in_b.push_back(z2); in_cs.push_back({ ct, st }); }
            double dm = q_rel_digits(decode(cmul(z1, z2)), q_mul(q1, q2), cap);
            double dd = q_rel_digits(decode(cdiv(z1, z2)), q_div(q1, q2), cap);
            double dr = q_rel_digits(decode(crr(z1, ct, st)), q_rot_recip(q1, dth), cap);
            if (std::isfinite(dm)) { wm = std::min(wm, dm); ma.push_back(dm); ++okm; }
            if (std::isfinite(dd)) { wd = std::min(wd, dd); da.push_back(dd); ++okd; }
            if (std::isfinite(dr)) { wrd = std::min(wrd, dr); ra.push_back(dr); ++okr; }
        }
        if (okm) cs.mul_y[i] = wm;
        if (okd) cs.div_y[i] = wd;
        if (okr) cs.rot_y[i] = wrd;
    }
    cs.mul_med = median_val(ma); cs.div_med = median_val(da); cs.rot_med = median_val(ra);

    CC zc = encode({ 1.37Q * cosq(0.42Q), 1.37Q * sinq(0.42Q) });
    CC mc = encode({ 1.03Q * cosq(0.17Q), 1.03Q * sinq(0.17Q) });
    CC dc = encode({ 1.01Q * cosq(0.11Q), 1.01Q * sinq(0.11Q) });
    T cc_t = cast_from_q<T>(cosq(0.29Q)), ss_t = cast_from_q<T>(sinq(0.29Q));
    QComplex qz = decode(zc), qm = decode(mc), qd = decode(dc);
    size_t ptr = 0;
    for (int st = 1; st <= 100; ++st) {
        zc = cmul(zc, mc);
        zc = cdiv(zc, dc);
        zc = { zc.re * cc_t - zc.im * ss_t, -(zc.re * ss_t + zc.im * cc_t) }; // rot + conj
        T den = zc.re * zc.re + zc.im * zc.im;
        zc = { zc.re / den, -zc.im / den };
        qz = q_chain_step(qz, qm, qd, 0.29Q);
        if (ptr < CHAIN_STEPS.size() && st == CHAIN_STEPS[ptr]) {
            cs.chain_x.push_back(st);
            cs.chain_y.push_back(q_rel_digits(decode(zc), qz, cap));
            ++ptr;
        }
    }

    volatile double sink = 0.0;
    cs.mul_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (size_t k = 0; k < in_a.size(); ++k) { CC r = cmul(in_a[k], in_b[k]); acc += (double)cast_to_q(r.re); }
        sink = acc; return acc;
    }, in_a.size());
    cs.div_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (size_t k = 0; k < in_a.size(); ++k) { CC r = cdiv(in_a[k], in_b[k]); acc += (double)cast_to_q(r.re); }
        sink = acc; return acc;
    }, in_a.size());
    cs.rot_eps = time_evals_per_sec([&]() {
        double acc = 0.0;
        for (size_t k = 0; k < in_a.size(); ++k) { CC r = crr(in_a[k], in_cs[k].first, in_cs[k].second); acc += (double)cast_to_q(r.re); }
        sink = acc; return acc;
    }, in_a.size());
    (void)sink;
    return cs;
}

// ============================================================================
// PART B: Forced Chaotic Lorenz-96 (P87al, N = 4, RK4, dt = 0.01, NO relaxers!)
// ============================================================================

static constexpr size_t L96_N = 4;
static constexpr double L96_DT = 0.01;

static inline std::array<__float128, L96_N> l96_initial_q128(__float128 F) {
    return { F + 0.5Q, F - 0.3Q, F + 0.2Q, F - 0.4Q };
}

struct L96Series {
    std::string name;
    bool is_sbp = false;
    std::vector<double> f9_err;       // t in [0, 8.0] step 0.1 (81 pts), log10 rel L2 err
    std::vector<double> f16_err;      // t in [0, 5.0] step 0.05 (101 pts), log10 rel L2 err
    std::vector<double> f16_energy;   // ||x||_2^2 at F=16
    std::vector<double> sweep_adv;    // mean log10(|<x, A(x)>| / ||x||_2^3) for each F
    std::vector<double> sweep_tvalid; // first t where rel err > 0.1 (cap 5.0)
    std::vector<bool> sweep_ok;
};

static std::vector<std::array<__float128, L96_N>> run_l96_q128(double F_d, int n_steps, int sample_every) {
    __float128 F = (__float128)F_d, dt = (__float128)L96_DT;
    auto rhs = [&](const std::array<__float128, L96_N> &x) {
        std::array<__float128, L96_N> d{};
        for (size_t i = 0; i < L96_N; ++i) {
            d[i] = (x[(i + 1) % L96_N] - x[(i + L96_N - 2) % L96_N]) * x[(i + L96_N - 1) % L96_N] - x[i] + F;
        }
        return d;
    };
    std::array<__float128, L96_N> x = l96_initial_q128(F);
    std::vector<std::array<__float128, L96_N>> out;
    out.push_back(x);
    for (int step = 1; step <= n_steps; ++step) {
        auto k1 = rhs(x);
        std::array<__float128, L96_N> t{};
        for (size_t i = 0; i < L96_N; ++i) t[i] = x[i] + 0.5Q * dt * k1[i];
        auto k2 = rhs(t);
        for (size_t i = 0; i < L96_N; ++i) t[i] = x[i] + 0.5Q * dt * k2[i];
        auto k3 = rhs(t);
        for (size_t i = 0; i < L96_N; ++i) t[i] = x[i] + dt * k3[i];
        auto k4 = rhs(t);
        for (size_t i = 0; i < L96_N; ++i) {
            x[i] = x[i] + (dt / 6.0Q) * (k1[i] + 2.0Q * k2[i] + 2.0Q * k3[i] + k4[i]);
        }
        if (step % sample_every == 0) out.push_back(x);
    }
    return out;
}

static void record_l96_sample(const std::array<__float128, L96_N> &x_cur,
                              const std::array<__float128, L96_N> &x_ref,
                              double &log_err_out, double &energy_out, double &adv_log_out, bool &finite_out) {
    __float128 err2 = 0.0Q, ref2 = 0.0Q, en2 = 0.0Q, adv_dot = 0.0Q;
    finite_out = true;
    for (size_t i = 0; i < L96_N; ++i) {
        if (!finiteq(x_cur[i])) { finite_out = false; break; }
        __float128 df = x_cur[i] - x_ref[i];
        err2 += df * df;
        ref2 += x_ref[i] * x_ref[i];
        en2 += x_cur[i] * x_cur[i];
        __float128 adv = (x_cur[(i + 1) % L96_N] - x_cur[(i + L96_N - 2) % L96_N]) * x_cur[(i + L96_N - 1) % L96_N];
        adv_dot += x_cur[i] * adv;
    }
    if (!finite_out || !finiteq(err2) || !finiteq(en2) || ref2 <= 0.0Q) {
        finite_out = false;
        log_err_out = std::numeric_limits<double>::quiet_NaN();
        energy_out = std::numeric_limits<double>::quiet_NaN();
        adv_log_out = std::numeric_limits<double>::quiet_NaN();
        return;
    }
    __float128 rel = sqrtq(err2 / ref2);
    log_err_out = (rel > 1e-18Q) ? (double)log10q(rel) : -18.0;
    energy_out = (double)en2;
    __float128 norm3 = en2 * sqrtq(en2);
    __float128 ainv = (norm3 > 0.0Q) ? (fabsq(adv_dot) / norm3) : 0.0Q;
    adv_log_out = (ainv > 1e-18Q) ? (double)log10q(ainv) : -18.0;
}

// Pure real-space SBP (rho, theta) word: wr = W-1 magnitude bits, wt = 1 polarity bit (theta in {0, 1}).
// Uses SDK sbp_polar_pack/unpack/neg, sbp_log_offset_add/sub (P00F.vadd, auto-rebasing),
// sbp_convert_offset_format, sbp_scale_format, and sbp_round_half_away.
// ZERO float/double conversions inside rhs() or RK4 step!
struct SbpRhoTheta {
    sbp_format_t fmt;
    uint64_t word; // sbp_polar_pack(fmt.width - 1, 1, rho, pol)
    bool valid;

    static inline uint8_t wr(const sbp_format_t &f) { return (uint8_t)(f.width - 1); }
    static inline uint64_t max_rho(const sbp_format_t &f) { return f.largest_pos - f.msb; }

    static inline SbpRhoTheta pack(const sbp_format_t &f, uint64_t rho, uint64_t pol) {
        if (rho == 0ULL) pol = 0ULL;
        return { f, sbp_polar_pack(wr(f), 1, rho, pol & 1ULL), true };
    }
    static inline uint64_t to_offset_word(const sbp_format_t &f, uint64_t word) {
        sbp_polar_t p = sbp_polar_unpack(wr(f), 1, word);
        if (p.rho == 0ULL) return f.zero;
        return (p.theta == 0ULL) ? (f.msb + p.rho) : ((f.msb - 1ULL) - p.rho);
    }
    static inline SbpRhoTheta from_offset_word(const sbp_format_t &f, uint64_t ow) {
        uint64_t c = ow & f.mask;
        if (c == f.zero) return pack(f, 0ULL, 0ULL);
        if (c == f.pos_inf || c == f.neg_inf || c == f.nan) return { f, 0ULL, false };
        if (c >= f.msb) return pack(f, c - f.msb, 0ULL);
        return pack(f, (f.msb - 1ULL) - c, 1ULL);
    }
    static inline int cmp_scale(const sbp_format_t &a, const sbp_format_t &b) {
        // scale_num / scale_den (both positive for SBP_BASE_E)
        sbp_i128 lhs = a.base.scale_num * b.base.scale_den;
        sbp_i128 rhs = b.base.scale_num * a.base.scale_den;
        return (lhs < rhs) ? -1 : ((lhs > rhs) ? 1 : 0);
    }
    static inline SbpRhoTheta add(const SbpRhoTheta &a, const SbpRhoTheta &b) {
        if (!a.valid || !b.valid) return { a.fmt, 0ULL, false };
        sbp_format_t f = a.fmt;
        uint64_t wa = to_offset_word(a.fmt, a.word);
        uint64_t wb = to_offset_word(b.fmt, b.word);
        int cs = cmp_scale(a.fmt, b.fmt);
        if (cs < 0) {
            f = b.fmt;
            wa = sbp_convert_offset_format(&a.fmt, &f, wa);
        } else if (cs > 0) {
            wb = sbp_convert_offset_format(&b.fmt, &f, wb);
        }
        sbp_op_result_t r = sbp_log_offset_add(&f, wa, wb);
        return from_offset_word(r.fmt, r.word);
    }
    static inline SbpRhoTheta neg(const SbpRhoTheta &a) {
        if (!a.valid) return a;
        sbp_polar_t p = sbp_polar_unpack(wr(a.fmt), 1, a.word);
        if (p.rho == 0ULL) return a;
        return { a.fmt, sbp_polar_neg(wr(a.fmt), 1, a.word), true };
    }
    static inline SbpRhoTheta sub(const SbpRhoTheta &a, const SbpRhoTheta &b) {
        return add(a, neg(b));
    }
    static inline SbpRhoTheta mul(const SbpRhoTheta &a, const SbpRhoTheta &b, const sbp_format_t &f0) {
        if (!a.valid || !b.valid) return { f0, 0ULL, false };
        sbp_polar_t pa = sbp_polar_unpack(wr(a.fmt), 1, a.word);
        sbp_polar_t pb = sbp_polar_unpack(wr(b.fmt), 1, b.word);
        if (pa.rho == 0ULL || pb.rho == 0ULL) return pack(f0, 0ULL, 0ULL);
        uint64_t pol = (pa.theta + pb.theta) & 1ULL; // sbp_polar_mul phase rule
        // Pure integer SDK sbp_round_half_away into base format f0, rebasing k only if needed.
        // Scale magnitudes by scale_num first (SBP_BASE_E scaled formats have scale_den == 1).
        sbp_i128 mag_num = (sbp_i128)pa.rho * (sbp_i128)a.fmt.base.scale_num;
        mag_num *= (sbp_i128)pb.rho * (sbp_i128)b.fmt.base.scale_num;
        sbp_i128 mag_den = (sbp_i128)f0.rdx * (sbp_i128)a.fmt.base.scale_den * (sbp_i128)b.fmt.base.scale_den;
        sbp_i128 mag = sbp_round_half_away(mag_num, mag_den);
        if (mag <= 0) return pack(f0, 0ULL, 0ULL);
        uint64_t m_max = max_rho(f0);
        if ((sbp_u128)mag <= (sbp_u128)m_max) {
            return pack(f0, (uint64_t)mag, pol);
        }
        uint64_t k = 1ULL + (uint64_t)(((sbp_u128)mag - 1U) / (sbp_u128)m_max);
        sbp_format_t fk = sbp_scale_format(&f0, k);
        sbp_i128 mag_k = sbp_round_half_away(mag, (sbp_i128)k);
        if ((sbp_u128)mag_k > (sbp_u128)m_max) mag_k = (sbp_i128)m_max;
        return pack(fk, (uint64_t)mag_k, pol);
    }
    static inline SbpRhoTheta encode_q128(const sbp_format_t &f0, __float128 v) {
        if (v == 0.0Q) return pack(f0, 0ULL, 0ULL);
        uint64_t pol = (v < 0.0Q) ? 1ULL : 0ULL;
        __float128 av = fabsq(v);
        __float128 scaled = av * (__float128)f0.rdx * ((__float128)f0.base.scale_den / (__float128)f0.base.scale_num);
        uint64_t m_max = max_rho(f0);
        if (scaled <= (__float128)m_max) {
            uint64_t rho = (uint64_t)llroundq(scaled);
            return pack(f0, rho, pol);
        }
        uint64_t k = (uint64_t)ceilq(scaled / (__float128)m_max);
        sbp_format_t fk = sbp_scale_format(&f0, k);
        uint64_t rho = (uint64_t)llroundq(scaled / (__float128)k);
        if (rho > m_max) rho = m_max;
        return pack(fk, rho, pol);
    }
    static inline __float128 decode_q128(const SbpRhoTheta &x) {
        if (!x.valid) return std::numeric_limits<double>::quiet_NaN();
        sbp_polar_t p = sbp_polar_unpack(wr(x.fmt), 1, x.word);
        if (p.rho == 0ULL) return 0.0Q;
        __float128 sgn = (p.theta == 0ULL) ? 1.0Q : -1.0Q;
        return sgn * (__float128)p.rho * ((__float128)x.fmt.base.scale_num / ((__float128)x.fmt.base.scale_den * (__float128)x.fmt.rdx));
    }
};

static void eval_l96_sbp_run(sbp_preset_t preset, double F_d, int n_steps, int sample_every,
                             const std::vector<std::array<__float128, L96_N>> &refs,
                             std::vector<double> *err_out, std::vector<double> *en_out,
                             double &adv_mean_out, double &t_valid_out, bool &ok_out) {
    const sbp_format_t f0 = sbp_make_format(preset, SBP_BASE_E);

    // Encode initial state and RK4 constants ONCE at t = 0
    const SbpRhoTheta F_w   = SbpRhoTheta::encode_q128(f0, (__float128)F_d);
    const SbpRhoTheta dt_w  = SbpRhoTheta::encode_q128(f0, (__float128)L96_DT);
    const SbpRhoTheta dt2_w = SbpRhoTheta::encode_q128(f0, 0.5Q * (__float128)L96_DT);
    const SbpRhoTheta dt6_w = SbpRhoTheta::encode_q128(f0, (__float128)L96_DT / 6.0Q);
    const SbpRhoTheta two_w = SbpRhoTheta::encode_q128(f0, 2.0Q);

    auto x0q = l96_initial_q128((__float128)F_d);
    std::array<SbpRhoTheta, L96_N> x{};
    for (size_t i = 0; i < L96_N; ++i) x[i] = SbpRhoTheta::encode_q128(f0, x0q[i]);

    auto rhs = [&](const std::array<SbpRhoTheta, L96_N> &s) {
        std::array<SbpRhoTheta, L96_N> d{};
        for (size_t i = 0; i < L96_N; ++i) {
            SbpRhoTheta diff = SbpRhoTheta::sub(s[(i + 1) % L96_N], s[(i + L96_N - 2) % L96_N]);
            SbpRhoTheta adv  = SbpRhoTheta::mul(diff, s[(i + L96_N - 1) % L96_N], f0);
            d[i] = SbpRhoTheta::add(SbpRhoTheta::sub(adv, s[i]), F_w);
        }
        return d;
    };

    double adv_sum = 0.0;
    size_t adv_n = 0;
    t_valid_out = double(n_steps) * L96_DT;
    bool crossed = false;
    ok_out = true;

    auto sample_now = [&](size_t idx, double t_now) {
        std::array<__float128, L96_N> q{};
        for (size_t i = 0; i < L96_N; ++i) q[i] = SbpRhoTheta::decode_q128(x[i]);
        double le = 0, en = 0, al = 0; bool fin = true;
        record_l96_sample(q, refs[idx], le, en, al, fin);
        if (err_out) err_out->push_back(le);
        if (en_out) en_out->push_back(en);
        if (!fin) { ok_out = false; if (!crossed) { t_valid_out = t_now; crossed = true; } }
        else {
            adv_sum += al; ++adv_n;
            if (!crossed && le > -1.0) { t_valid_out = t_now; crossed = true; }
        }
    };

    size_t sidx = 0;
    sample_now(sidx++, 0.0);
    for (int step = 1; step <= n_steps; ++step) {
        auto k1 = rhs(x);
        std::array<SbpRhoTheta, L96_N> tmp{};
        for (size_t i = 0; i < L96_N; ++i) tmp[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(dt2_w, k1[i], f0));
        auto k2 = rhs(tmp);
        for (size_t i = 0; i < L96_N; ++i) tmp[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(dt2_w, k2[i], f0));
        auto k3 = rhs(tmp);
        for (size_t i = 0; i < L96_N; ++i) tmp[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(dt_w, k3[i], f0));
        auto k4 = rhs(tmp);
        for (size_t i = 0; i < L96_N; ++i) {
            SbpRhoTheta s1 = SbpRhoTheta::add(k1[i], SbpRhoTheta::mul(two_w, k2[i], f0));
            SbpRhoTheta s2 = SbpRhoTheta::add(SbpRhoTheta::mul(two_w, k3[i], f0), k4[i]);
            x[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(dt6_w, SbpRhoTheta::add(s1, s2), f0));
        }
        if (step % sample_every == 0) sample_now(sidx++, double(step) * L96_DT);
    }
    adv_mean_out = adv_n ? (adv_sum / double(adv_n)) : std::numeric_limits<double>::quiet_NaN();
}

template <typename T>
static void eval_l96_univ_run(double F_d, int n_steps, int sample_every,
                              const std::vector<std::array<__float128, L96_N>> &refs,
                              std::vector<double> *err_out, std::vector<double> *en_out,
                              double &adv_mean_out, double &t_valid_out, bool &ok_out) {
    const T F = cast_from_q<T>((__float128)F_d);
    const T dt = cast_from_q<T>((__float128)L96_DT);
    const T dt2 = cast_from_q<T>((__float128)(0.5 * L96_DT));
    const T dt6 = cast_from_q<T>((__float128)(L96_DT / 6.0));
    const T two = cast_from_q<T>(2.0Q);

    auto x0q = l96_initial_q128((__float128)F_d);
    std::array<T, L96_N> x{};
    for (size_t i = 0; i < L96_N; ++i) x[i] = cast_from_q<T>(x0q[i]);

    auto rhs = [&](const std::array<T, L96_N> &s) {
        std::array<T, L96_N> d{};
        for (size_t i = 0; i < L96_N; ++i) {
            d[i] = (s[(i + 1) % L96_N] - s[(i + L96_N - 2) % L96_N]) * s[(i + L96_N - 1) % L96_N] - s[i] + F;
        }
        return d;
    };

    double adv_sum = 0.0; size_t adv_n = 0;
    t_valid_out = double(n_steps) * L96_DT;
    bool crossed = false;
    ok_out = true;

    auto sample_now = [&](size_t idx, double t_now) {
        std::array<__float128, L96_N> q{};
        for (size_t i = 0; i < L96_N; ++i) q[i] = cast_to_q(x[i]);
        double le = 0, en = 0, al = 0; bool fin = true;
        record_l96_sample(q, refs[idx], le, en, al, fin);
        if (err_out) err_out->push_back(le);
        if (en_out) en_out->push_back(en);
        if (!fin) { ok_out = false; if (!crossed) { t_valid_out = t_now; crossed = true; } }
        else {
            adv_sum += al; ++adv_n;
            if (!crossed && le > -1.0) { t_valid_out = t_now; crossed = true; }
        }
    };

    size_t sidx = 0;
    sample_now(sidx++, 0.0);
    for (int step = 1; step <= n_steps; ++step) {
        auto k1 = rhs(x);
        std::array<T, L96_N> tmp{};
        for (size_t i = 0; i < L96_N; ++i) tmp[i] = x[i] + dt2 * k1[i];
        auto k2 = rhs(tmp);
        for (size_t i = 0; i < L96_N; ++i) tmp[i] = x[i] + dt2 * k2[i];
        auto k3 = rhs(tmp);
        for (size_t i = 0; i < L96_N; ++i) tmp[i] = x[i] + dt * k3[i];
        auto k4 = rhs(tmp);
        for (size_t i = 0; i < L96_N; ++i) {
            x[i] = x[i] + dt6 * (k1[i] + two * k2[i] + two * k3[i] + k4[i]);
        }
        if (step % sample_every == 0) sample_now(sidx++, double(step) * L96_DT);
    }
    adv_mean_out = adv_n ? (adv_sum / double(adv_n)) : std::numeric_limits<double>::quiet_NaN();
}

static void emit_arr(const std::string &key, const std::vector<double> &vals, int prec, bool comma, const char *ind = "        ") {
    std::cout << ind << "\"" << key << "\": [";
    for (size_t i = 0; i < vals.size(); ++i) {
        if (i) std::cout << ",";
        if (std::isfinite(vals[i])) std::cout << std::fixed << std::setprecision(prec) << vals[i];
        else std::cout << "null";
    }
    std::cout << "]" << (comma ? "," : "") << "\n";
}

int main() {
    std::cout << "{\n";

    // ---- PART A: Complex Ops Triad ----
    std::vector<ComplexSeries> cx;
    cx.push_back(bench_sbp_polar("SBP Polar 16 (8:8)",      8,  8, false));
    cx.push_back(bench_sbp_polar("SBP Polar 32 (16:16)",   16, 16, false));
    cx.push_back(bench_sbp_polar("SBP Complex L_C (16:16)",16, 16, true));
    cx.push_back(bench_sbp_polar("SBP Polar 64 (32:32)",   32, 32, false));
    cx.push_back(bench_cordic("CORDIC-16 (16-stage)", 16));
    cx.push_back(bench_cordic("CORDIC-32 (32-stage)", 32));
    cx.push_back(bench_cart_complex<half>("complex<half>", 3.31));
    cx.push_back(bench_cart_complex<posit<16, 2>>("complex<posit<16,2>>", 3.91));
    cx.push_back(bench_cart_complex<float>("complex<float>", 7.53));
    cx.push_back(bench_cart_complex<posit<32, 2>>("complex<posit<32,2>>", 8.73));
    cx.push_back(bench_cart_complex<double>("complex<double>", 16.26));

    std::cout << "  \"complex_ops\": [\n";
    for (size_t i = 0; i < cx.size(); ++i) {
        const auto &c = cx[i];
        std::cout << "    {\n";
        std::cout << "      \"name\": \"" << c.name << "\",\n";
        std::cout << "      \"is_sbp\": " << (c.is_sbp ? "true" : "false") << ",\n";
        emit_arr("r_x", c.r_x, 3, true, "      ");
        emit_arr("mul_y", c.mul_y, 3, true, "      ");
        emit_arr("div_y", c.div_y, 3, true, "      ");
        emit_arr("rot_y", c.rot_y, 3, true, "      ");
        std::cout << "      \"chain_x\": [";
        for (size_t j = 0; j < c.chain_x.size(); ++j) std::cout << (j ? "," : "") << c.chain_x[j];
        std::cout << "],\n";
        emit_arr("chain_y", c.chain_y, 3, true, "      ");
        emit_arr("offset_chain_y", c.offset_chain_y, 3, true, "      ");
        std::cout << "      \"cost\": {\"mul_eps\": " << std::fixed << std::setprecision(1) << c.mul_eps
                  << ", \"mul_med\": " << (std::isfinite(c.mul_med) ? std::to_string(c.mul_med) : "null")
                  << ", \"div_eps\": " << c.div_eps
                  << ", \"div_med\": " << (std::isfinite(c.div_med) ? std::to_string(c.div_med) : "null")
                  << ", \"rot_eps\": " << c.rot_eps
                  << ", \"rot_med\": " << (std::isfinite(c.rot_med) ? std::to_string(c.rot_med) : "null")
                  << ", \"add_eps\": " << c.add_eps
                  << ", \"add_med\": " << (std::isfinite(c.add_med) ? std::to_string(c.add_med) : "null") << "}\n";
        std::cout << "    }" << (i + 1 < cx.size() ? "," : "") << "\n";
    }
    std::cout << "  ],\n";

    // ---- PART B: Forced Chaotic Lorenz-96 (F = 9..32, NO relaxers!) ----
    const std::vector<double> Fs = { 9.0, 12.0, 16.0, 20.0, 24.0, 32.0 };
    auto ref_f9  = run_l96_q128(9.0, 800, 10);  // t = 0..8.0 step 0.1 (81 pts)
    auto ref_f16 = run_l96_q128(16.0, 500, 5);  // t = 0..5.0 step 0.05 (101 pts)
    std::vector<std::vector<std::array<__float128, L96_N>>> refs_sw;
    for (double Fv : Fs) refs_sw.push_back(run_l96_q128(Fv, 500, 10));

    std::vector<double> f9_t, f16_t, f16_en_ref;
    for (int k = 0; k <= 80; ++k) f9_t.push_back(0.1 * double(k));
    for (int k = 0; k <= 100; ++k) {
        f16_t.push_back(0.05 * double(k));
        __float128 en = 0.0Q;
        for (size_t i = 0; i < L96_N; ++i) en += ref_f16[k][i] * ref_f16[k][i];
        f16_en_ref.push_back((double)en);
    }

    auto make_sbp_l96 = [&](const std::string &nm, sbp_preset_t p) {
        L96Series s; s.name = nm; s.is_sbp = true;
        double adv, tv; bool ok;
        eval_l96_sbp_run(p, 9.0, 800, 10, ref_f9, &s.f9_err, nullptr, adv, tv, ok);
        eval_l96_sbp_run(p, 16.0, 500, 5, ref_f16, &s.f16_err, &s.f16_energy, adv, tv, ok);
        for (size_t j = 0; j < Fs.size(); ++j) {
            eval_l96_sbp_run(p, Fs[j], 500, 10, refs_sw[j], nullptr, nullptr, adv, tv, ok);
            s.sweep_adv.push_back(adv); s.sweep_tvalid.push_back(tv); s.sweep_ok.push_back(ok);
        }
        return s;
    };
    auto make_univ_l96 = [&]<typename T>(const std::string &nm) {
        L96Series s; s.name = nm; s.is_sbp = false;
        double adv, tv; bool ok;
        eval_l96_univ_run<T>(9.0, 800, 10, ref_f9, &s.f9_err, nullptr, adv, tv, ok);
        eval_l96_univ_run<T>(16.0, 500, 5, ref_f16, &s.f16_err, &s.f16_energy, adv, tv, ok);
        for (size_t j = 0; j < Fs.size(); ++j) {
            eval_l96_univ_run<T>(Fs[j], 500, 10, refs_sw[j], nullptr, nullptr, adv, tv, ok);
            s.sweep_adv.push_back(adv); s.sweep_tvalid.push_back(tv); s.sweep_ok.push_back(ok);
        }
        return s;
    };

    std::vector<L96Series> l96;
    l96.push_back(make_sbp_l96("SBP16 (rho,theta)", SBP_16));
    l96.push_back(make_sbp_l96("SBP32 (rho,theta)", SBP_32));
    l96.push_back(make_sbp_l96("SBP64 (rho,theta)", SBP_64));
    l96.push_back(make_univ_l96.template operator()<half>("half (FP16)"));
    l96.push_back(make_univ_l96.template operator()<bfloat16>("bfloat16"));
    l96.push_back(make_univ_l96.template operator()<posit<16, 2>>("posit<16,2>"));
    l96.push_back(make_univ_l96.template operator()<float>("IEEE float"));
    l96.push_back(make_univ_l96.template operator()<posit<32, 2>>("posit<32,2>"));
    l96.push_back(make_univ_l96.template operator()<double>("IEEE double"));

    std::cout << "  \"l96_forced\": {\n";
    std::cout << "    \"N\": " << L96_N << ", \"dt\": " << std::fixed << std::setprecision(2) << L96_DT
              << ", \"f16_ball_NF2\": " << std::setprecision(1) << (double(L96_N) * 256.0) << ",\n";
    emit_arr("Fs", Fs, 1, true, "    ");
    emit_arr("f9_t", f9_t, 2, true, "    ");
    emit_arr("f16_t", f16_t, 2, true, "    ");
    emit_arr("f16_energy_ref", f16_en_ref, 2, true, "    ");
    std::cout << "    \"series\": [\n";
    for (size_t i = 0; i < l96.size(); ++i) {
        const auto &s = l96[i];
        std::cout << "      {\n";
        std::cout << "        \"name\": \"" << s.name << "\",\n";
        std::cout << "        \"is_sbp\": " << (s.is_sbp ? "true" : "false") << ",\n";
        emit_arr("f9_err", s.f9_err, 3, true, "        ");
        emit_arr("f16_err", s.f16_err, 3, true, "        ");
        emit_arr("f16_energy", s.f16_energy, 2, true, "        ");
        emit_arr("sweep_adv", s.sweep_adv, 3, true, "        ");
        emit_arr("sweep_tvalid", s.sweep_tvalid, 2, true, "        ");
        std::cout << "        \"sweep_ok\": [";
        for (size_t j = 0; j < s.sweep_ok.size(); ++j) std::cout << (j ? "," : "") << (s.sweep_ok[j] ? "true" : "false");
        std::cout << "]\n";
        std::cout << "      }" << (i + 1 < l96.size() ? "," : "") << "\n";
    }
    std::cout << "    ]\n";
    std::cout << "  }\n";
    std::cout << "}\n";
    return 0;
}
