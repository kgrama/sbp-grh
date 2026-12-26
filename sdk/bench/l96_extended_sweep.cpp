// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// Extended Lorenz-96 Benchmark Sweep (Responses A-E)
// Reuses the exact zero-float-in-RK4 SbpRhoTheta wrapper from export_complex_and_l96.cpp
// (SBP16, SBP32, SBP64 vs IEEE float, IEEE double against binary128 q128 truth).
//
//   A. Dimension scaling: N in {4, 8, 20, 40}, F in {8, 16, 24}, dt = 0.01, T = 5.0
//   B. Predictability horizon: E(t) = ||x - x_ref||_2 / ||x_ref||_2 <= 0.10
//   C. Time-step refinement: dt in {0.01, 0.005, 0.0025} vs same-dt & fine-dt (0.000625) q128
//   D. Long-horizon attractor stats: t in [10, 60] (mean, variance, energy/N, ACF, Benettin lambda_max)
//   E. Machine-readable JSON output for independent reproduction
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
#include <limits>
#include <quadmath.h>
#include <string>
#include <vector>

extern "C" {
#include "sbp.h"
}

static constexpr double PRED_THRESHOLD = 0.10; // E(t) = ||x(t) - x_ref(t)||_2 / ||x_ref(t)||_2

// Initial condition:
//   - N = 4: x(0) = [F+0.5, F-0.3, F+0.2, F-0.4] (matches existing site chart)
//   - N > 4: x_i(0) = F + (i == 0 ? 0.01 : 0.0) (symmetry-breaking standard L96 IC)
static std::vector<__float128> l96_initial_q128(size_t N, __float128 F) {
    if (N == 4) return { F + 0.5Q, F - 0.3Q, F + 0.2Q, F - 0.4Q };
    std::vector<__float128> x(N, F);
    x[0] = F + 0.01Q;
    return x;
}

// Exact SbpRhoTheta from sdk/bench/export_complex_and_l96.cpp (zero float/double inside RK4).
struct SbpRhoTheta {
    sbp_format_t fmt;
    uint64_t word;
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
        uint64_t pol = (pa.theta + pb.theta) & 1ULL;
        sbp_i128 mag_num = (sbp_i128)pa.rho * (sbp_i128)a.fmt.base.scale_num;
        mag_num *= (sbp_i128)pb.rho * (sbp_i128)b.fmt.base.scale_num;
        sbp_i128 mag_den = (sbp_i128)f0.rdx * (sbp_i128)a.fmt.base.scale_den * (sbp_i128)b.fmt.base.scale_den;
        sbp_i128 mag = sbp_round_half_away(mag_num, mag_den);
        if (mag <= 0) return pack(f0, 0ULL, 0ULL);
        uint64_t m_max = max_rho(f0);
        if ((sbp_u128)mag <= (sbp_u128)m_max) return pack(f0, (uint64_t)mag, pol);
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
        if (scaled <= (__float128)m_max) return pack(f0, (uint64_t)llroundq(scaled), pol);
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

struct SbpConst { sbp_format_t f0; SbpRhoTheta F, dt, dt2, dt6, two; };

static SbpConst make_sbp_const(sbp_preset_t p, double F_d, double dt_d) {
    sbp_format_t f0 = sbp_make_format(p, SBP_BASE_E);
    return {
        f0,
        SbpRhoTheta::encode_q128(f0, (__float128)F_d),
        SbpRhoTheta::encode_q128(f0, (__float128)dt_d),
        SbpRhoTheta::encode_q128(f0, 0.5Q * (__float128)dt_d),
        SbpRhoTheta::encode_q128(f0, (__float128)dt_d / 6.0Q),
        SbpRhoTheta::encode_q128(f0, 2.0Q),
    };
}

static void rk4_step_sbp(std::vector<SbpRhoTheta> &x, const SbpConst &c) {
    size_t N = x.size();
    std::vector<SbpRhoTheta> k1(N), k2(N), k3(N), k4(N), tmp(N);
    auto rhs = [&](const std::vector<SbpRhoTheta> &s, std::vector<SbpRhoTheta> &d) {
        for (size_t i = 0; i < N; ++i) {
            SbpRhoTheta diff = SbpRhoTheta::sub(s[(i + 1) % N], s[(i + N - 2) % N]);
            SbpRhoTheta adv  = SbpRhoTheta::mul(diff, s[(i + N - 1) % N], c.f0);
            d[i] = SbpRhoTheta::add(SbpRhoTheta::sub(adv, s[i]), c.F);
        }
    };
    rhs(x, k1);
    for (size_t i = 0; i < N; ++i) tmp[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(c.dt2, k1[i], c.f0));
    rhs(tmp, k2);
    for (size_t i = 0; i < N; ++i) tmp[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(c.dt2, k2[i], c.f0));
    rhs(tmp, k3);
    for (size_t i = 0; i < N; ++i) tmp[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(c.dt, k3[i], c.f0));
    rhs(tmp, k4);
    for (size_t i = 0; i < N; ++i) {
        SbpRhoTheta s1 = SbpRhoTheta::add(k1[i], SbpRhoTheta::mul(c.two, k2[i], c.f0));
        SbpRhoTheta s2 = SbpRhoTheta::add(SbpRhoTheta::mul(c.two, k3[i], c.f0), k4[i]);
        x[i] = SbpRhoTheta::add(x[i], SbpRhoTheta::mul(c.dt6, SbpRhoTheta::add(s1, s2), c.f0));
    }
}

static void rk4_step_q128(std::vector<__float128> &x, __float128 F, __float128 dt) {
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
static void rk4_step_fp(std::vector<T> &x, T F, T dt) {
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

static std::vector<std::vector<__float128>> run_ref(size_t N, double F_d, double dt_d, double T_d, double sample_dt) {
    int n_steps = (int)llround(T_d / dt_d), ev = (int)llround(sample_dt / dt_d);
    auto x = l96_initial_q128(N, (__float128)F_d);
    std::vector<std::vector<__float128>> out{x};
    for (int s = 1; s <= n_steps; ++s) {
        rk4_step_q128(x, (__float128)F_d, (__float128)dt_d);
        if (s % ev == 0) out.push_back(x);
    }
    return out;
}

struct HorizonResult { bool finite = true; double t_valid = 0.0, max_err = 0.0, final_err = 0.0; };

template <typename StepFn, typename DecodeFn>
static HorizonResult eval_horizon(size_t N, double dt_d, double T_d, double sample_dt,
                                  const std::vector<std::vector<__float128>> &refs,
                                  StepFn &&step_fn, DecodeFn &&decode_fn) {
    int n_steps = (int)llround(T_d / dt_d), ev = (int)llround(sample_dt / dt_d);
    HorizonResult r; r.t_valid = T_d; bool crossed = false;
    std::vector<__float128> dec(N);
    auto check = [&](size_t idx, double t_now) {
        decode_fn(dec);
        __float128 e2 = 0.0Q, r2 = 0.0Q;
        for (size_t i = 0; i < N; ++i) {
            if (!finiteq(dec[i])) { r.finite = false; if (!crossed) { r.t_valid = t_now; crossed = true; } return; }
            __float128 df = dec[i] - refs[idx][i];
            e2 += df * df; r2 += refs[idx][i] * refs[idx][i];
        }
        double e = (double)sqrtq(e2 / r2);
        r.final_err = e;
        if (e > r.max_err) r.max_err = e;
        if (!crossed && e > PRED_THRESHOLD) { r.t_valid = t_now; crossed = true; }
    };
    size_t idx = 0; check(idx++, 0.0);
    for (int s = 1; s <= n_steps; ++s) { step_fn(); if (s % ev == 0 && idx < refs.size()) check(idx++, s * dt_d); }
    return r;
}

struct AttractorStats {
    bool finite = true;
    double mean = 0.0, variance = 0.0, mean_energy_per_n = 0.0;
    double acf_005 = 0.0, acf_020 = 0.0, acf_050 = 0.0;
};

template <typename StepFn, typename DecodeFn>
static AttractorStats measure_attractor(size_t N, double dt_d, double t_spin, double t_end, double sample_dt,
                                        StepFn &&step_fn, DecodeFn &&decode_fn) {
    int n_spin = (int)llround(t_spin / dt_d), n_meas = (int)llround((t_end - t_spin) / dt_d), ev = (int)llround(sample_dt / dt_d);
    AttractorStats st;
    std::vector<__float128> dec(N);
    for (int s = 0; s < n_spin; ++s) step_fn();
    decode_fn(dec);
    for (size_t i = 0; i < N; ++i) if (!finiteq(dec[i])) { st.finite = false; return st; }

    std::vector<std::vector<double>> series(1, std::vector<double>(N));
    for (size_t i = 0; i < N; ++i) series.back()[i] = (double)dec[i];
    for (int s = 1; s <= n_meas; ++s) {
        step_fn();
        if (s % ev == 0) {
            decode_fn(dec);
            std::vector<double> row(N);
            for (size_t i = 0; i < N; ++i) {
                if (!finiteq(dec[i])) { st.finite = false; return st; }
                row[i] = (double)dec[i];
            }
            series.push_back(std::move(row));
        }
    }
    size_t M = series.size();
    double sum = 0.0, sum2 = 0.0;
    for (const auto &row : series) for (double v : row) { sum += v; sum2 += v * v; }
    double cnt = (double)(M * N);
    st.mean = sum / cnt;
    st.variance = (sum2 / cnt) - st.mean * st.mean;
    st.mean_energy_per_n = sum2 / cnt;
    auto acf_at = [&](int lag) {
        double num = 0.0, den = 0.0;
        for (size_t k = 0; k + (size_t)lag < M; ++k)
            for (size_t i = 0; i < N; ++i) {
                double a = series[k][i] - st.mean, b = series[k + (size_t)lag][i] - st.mean;
                num += a * b; den += a * a;
            }
        return (den > 0.0) ? (num / den) : 0.0;
    };
    st.acf_005 = acf_at((int)llround(0.05 / sample_dt));
    st.acf_020 = acf_at((int)llround(0.20 / sample_dt));
    st.acf_050 = acf_at((int)llround(0.50 / sample_dt));
    return st;
}

static double benettin_lyap_q128(size_t N, double F_d, double dt_d, double t_spin, double t_end, int renorm_every) {
    __float128 F = (__float128)F_d, dt = (__float128)dt_d, eps = 1e-7Q;
    auto x = l96_initial_q128(N, F);
    int n_spin = (int)llround(t_spin / dt_d), n_meas = (int)llround((t_end - t_spin) / dt_d);
    for (int s = 0; s < n_spin; ++s) rk4_step_q128(x, F, dt);
    auto y = x; y[0] += eps;
    __float128 log_sum = 0.0Q; int n_renorm = 0;
    for (int s = 1; s <= n_meas; ++s) {
        rk4_step_q128(x, F, dt); rk4_step_q128(y, F, dt);
        if (s % renorm_every == 0) {
            __float128 d2 = 0.0Q;
            for (size_t i = 0; i < N; ++i) { __float128 di = y[i] - x[i]; d2 += di * di; }
            __float128 d = sqrtq(d2);
            if (d > 0.0Q) {
                log_sum += logq(d / eps);
                __float128 scale = eps / d;
                for (size_t i = 0; i < N; ++i) y[i] = x[i] + (y[i] - x[i]) * scale;
                ++n_renorm;
            }
        }
    }
    return (double)(log_sum / (__float128)((double)(n_renorm * renorm_every) * dt_d));
}

static void emit_h(const std::string &nm, const HorizonResult &r, bool comma) {
    std::cout << "          {\"name\": \"" << nm << "\", \"finite\": " << (r.finite ? "true" : "false")
              << ", \"t_valid\": " << std::fixed << std::setprecision(2) << r.t_valid
              << ", \"max_err\": " << std::scientific << std::setprecision(3) << r.max_err
              << ", \"final_err\": " << r.final_err << "}" << (comma ? "," : "") << "\n";
}

static void run_all(size_t N, double F_d, double dt_d, double T_end, double sample_dt,
                    const std::vector<std::vector<__float128>> &refs) {
    auto x0q = l96_initial_q128(N, (__float128)F_d);
    auto do_sbp = [&](const std::string &nm, sbp_preset_t p, bool comma) {
        SbpConst c = make_sbp_const(p, F_d, dt_d);
        std::vector<SbpRhoTheta> x(N);
        for (size_t i = 0; i < N; ++i) x[i] = SbpRhoTheta::encode_q128(c.f0, x0q[i]);
        emit_h(nm, eval_horizon(N, dt_d, T_end, sample_dt, refs,
                                [&]() { rk4_step_sbp(x, c); },
                                [&](std::vector<__float128> &d) { for (size_t i = 0; i < N; ++i) d[i] = SbpRhoTheta::decode_q128(x[i]); }), comma);
    };
    auto do_fp = [&]<typename T>(const std::string &nm, bool comma) {
        std::vector<T> x(N);
        for (size_t i = 0; i < N; ++i) x[i] = static_cast<T>(x0q[i]);
        emit_h(nm, eval_horizon(N, dt_d, T_end, sample_dt, refs,
                                [&]() { rk4_step_fp(x, static_cast<T>(F_d), static_cast<T>(dt_d)); },
                                [&](std::vector<__float128> &d) { for (size_t i = 0; i < N; ++i) d[i] = (__float128)x[i]; }), comma);
    };
    do_sbp("SBP16 (rho,theta)", SBP_16, true);
    do_sbp("SBP32 (rho,theta)", SBP_32, true);
    do_sbp("SBP64 (rho,theta)", SBP_64, true);
    do_fp.template operator()<float>("IEEE float", true);
    do_fp.template operator()<double>("IEEE double", false);
}

int main() {
    std::cout << "{\n  \"meta\": {\n"
              << "    \"pred_threshold\": 0.10,\n"
              << "    \"pred_formula\": \"E(t) = ||x(t) - x_ref(t)||_2 / ||x_ref(t)||_2\",\n"
              << "    \"initial_condition_N4\": \"x(0) = [F+0.5, F-0.3, F+0.2, F-0.4] (matches site chart)\",\n"
              << "    \"initial_condition_N_gt_4\": \"x_i(0) = F + (i == 0 ? 0.01 : 0.0) (symmetry-breaking standard L96 IC)\",\n"
              << "    \"reference\": \"IEEE binary128 (__float128, 113-bit significand)\",\n"
              << "    \"sbp_implementation\": \"SbpRhoTheta from export_complex_and_l96.cpp (zero float/double/decode inside RK4)\"\n"
              << "  },\n  \"dim_scaling\": [\n";
    const std::vector<size_t> Ns = {4, 8, 20, 40};
    const std::vector<double> Fs = {8.0, 16.0, 24.0};
    size_t tot = Ns.size() * Fs.size(), k = 0;
    for (size_t N : Ns) for (double F : Fs) {
        ++k;
        auto refs = run_ref(N, F, 0.01, 5.0, 0.1);
        std::cout << "    {\"N\": " << N << ", \"F\": " << std::fixed << std::setprecision(1) << F << ", \"results\": [\n";
        run_all(N, F, 0.01, 5.0, 0.1, refs);
        std::cout << "    ]}" << (k < tot ? "," : "") << "\n";
    }
    std::cout << "  ],\n  \"dt_refinement\": [\n";
    struct C { size_t N; double F; };
    const std::vector<C> dt_cases = {{4, 24.0}, {40, 8.0}};
    const std::vector<double> dts = {0.01, 0.005, 0.0025};
    for (size_t ci = 0; ci < dt_cases.size(); ++ci) {
        auto fine = run_ref(dt_cases[ci].N, dt_cases[ci].F, 0.000625, 5.0, 0.1);
        std::cout << "    {\"N\": " << dt_cases[ci].N << ", \"F\": " << std::fixed << std::setprecision(1) << dt_cases[ci].F
                  << ", \"fine_ref_dt\": 0.000625, \"sweeps\": [\n";
        for (size_t di = 0; di < dts.size(); ++di) {
            auto same = run_ref(dt_cases[ci].N, dt_cases[ci].F, dts[di], 5.0, 0.1);
            std::cout << "      {\"dt\": " << std::fixed << std::setprecision(4) << dts[di] << ", \"vs_same_dt_q128\": [\n";
            run_all(dt_cases[ci].N, dt_cases[ci].F, dts[di], 5.0, 0.1, same);
            std::cout << "      ], \"vs_fine_dt_q128\": [\n";
            run_all(dt_cases[ci].N, dt_cases[ci].F, dts[di], 5.0, 0.1, fine);
            std::cout << "      ]}" << (di + 1 < dts.size() ? "," : "") << "\n";
        }
        std::cout << "    ]}" << (ci + 1 < dt_cases.size() ? "," : "") << "\n";
    }
    std::cout << "  ],\n  \"attractor_stats\": [\n";
    const std::vector<C> stat_cases = {{4, 16.0}, {40, 8.0}};
    for (size_t ci = 0; ci < stat_cases.size(); ++ci) {
        size_t N = stat_cases[ci].N; double F = stat_cases[ci].F;
        double dt = 0.01, t_spin = 10.0, t_end = 60.0, samp = 0.05;
        auto x0q = l96_initial_q128(N, (__float128)F);
        double lyap = benettin_lyap_q128(N, F, dt, t_spin, t_end, 10);
        auto emit_s = [&](const std::string &nm, const AttractorStats &s, bool has_l, bool comma) {
            std::cout << "        {\"name\": \"" << nm << "\", \"finite\": " << (s.finite ? "true" : "false");
            if (s.finite) std::cout << std::fixed << std::setprecision(4)
                << ", \"mean\": " << s.mean << ", \"variance\": " << s.variance
                << ", \"mean_energy_per_n\": " << s.mean_energy_per_n
                << ", \"acf_005\": " << s.acf_005 << ", \"acf_020\": " << s.acf_020 << ", \"acf_050\": " << s.acf_050;
            if (has_l) std::cout << ", \"lyap_max_benettin\": " << std::fixed << std::setprecision(4) << lyap;
            std::cout << "}" << (comma ? "," : "") << "\n";
        };
        std::cout << "    {\"N\": " << N << ", \"F\": " << std::fixed << std::setprecision(1) << F << ", \"stats\": [\n";
        {
            auto x = x0q;
            emit_s("q128 reference", measure_attractor(N, dt, t_spin, t_end, samp,
                   [&]() { rk4_step_q128(x, (__float128)F, (__float128)dt); },
                   [&](std::vector<__float128> &d) { d = x; }), true, true);
        }
        auto do_sbp_s = [&](const std::string &nm, sbp_preset_t p, bool comma) {
            SbpConst c = make_sbp_const(p, F, dt);
            std::vector<SbpRhoTheta> x(N);
            for (size_t i = 0; i < N; ++i) x[i] = SbpRhoTheta::encode_q128(c.f0, x0q[i]);
            emit_s(nm, measure_attractor(N, dt, t_spin, t_end, samp,
                   [&]() { rk4_step_sbp(x, c); },
                   [&](std::vector<__float128> &d) { for (size_t i = 0; i < N; ++i) d[i] = SbpRhoTheta::decode_q128(x[i]); }), false, comma);
        };
        auto do_fp_s = [&]<typename T>(const std::string &nm, bool comma) {
            std::vector<T> x(N);
            for (size_t i = 0; i < N; ++i) x[i] = static_cast<T>(x0q[i]);
            emit_s(nm, measure_attractor(N, dt, t_spin, t_end, samp,
                   [&]() { rk4_step_fp(x, static_cast<T>(F), static_cast<T>(dt)); },
                   [&](std::vector<__float128> &d) { for (size_t i = 0; i < N; ++i) d[i] = (__float128)x[i]; }), false, comma);
        };
        do_sbp_s("SBP16 (rho,theta)", SBP_16, true);
        do_sbp_s("SBP32 (rho,theta)", SBP_32, true);
        do_fp_s.template operator()<float>("IEEE float", true);
        do_fp_s.template operator()<double>("IEEE double", false);
        std::cout << "    ]}" << (ci + 1 < stat_cases.size() ? "," : "") << "\n";
    }
    std::cout << "  ]\n}\n";
    return 0;
}
