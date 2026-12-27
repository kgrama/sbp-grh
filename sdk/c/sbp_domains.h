// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// sbp_domains.h — C11 implementation of P00G_ReadingDomains.v.
//
// One integer number line, four native reading domains:
//   - SBP_DOM_INT : rd_int(d)     = d                            (Z, +, 0, -)
//   - SBP_DOM_LOG : rd_log(d)     = exp(lnB * d / Q)             (R>0, *, 1, /)
//   - SBP_DOM_LIN : rd_lin(d)     = lnB * d / Q                  (R, +, 0, -)
//   - SBP_DOM_ANG : rd_ang_mod(d) = d mod N  (Euclidean [0, N))  (Z/NZ, +, 0, -)
//
// Includes:
//   - Section 1-2: rpos, native line ops (add/sub/reflect/scale/integrate/sum)
//   - Section 3:   angular mod N & polar rho/theta lines
//   - Section 4:   integral_switches_domains (one line integral, 3 domains)
//   - Section 5:   cross-domain exact defects & bounds (log sum/diff, ang wrap)
//   - Section 6:   Log x Polar vector-scalar and vector-vector ops

#ifndef SBP_DOMAINS_H
#define SBP_DOMAINS_H

#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "sbp.h"

#ifdef __cplusplus
extern "C" {
#endif

#ifndef SBP_DOM_PI
#define SBP_DOM_PI 3.141592653589793238462643383279502884
#endif

typedef enum {
    SBP_DOM_INT = 0,
    SBP_DOM_LOG = 1,
    SBP_DOM_LIN = 2,
    SBP_DOM_ANG = 3
} sbp_domain_t;

typedef struct {
    sbp_domain_t domain;
    double Q;       /* > 0, typically (double)fmt->rdx */
    double lnB;     /* ln(base), e.g. fmt->base.ln_base */
    int64_t N;      /* > 0, angular modulus (e.g. 65536 for H16 polar) */
    int64_t mirror; /* M: msb / msb-1 for lin, one for log, 0 for int/ang */
} sbp_domain_ctx_t;

static inline sbp_domain_ctx_t sbp_domain_from_format(
    const sbp_format_t *fmt, sbp_domain_t domain, int64_t N) {
    sbp_domain_ctx_t ctx;
    ctx.domain = domain;
    ctx.Q = (double)fmt->rdx;
    ctx.lnB = fmt->base.ln_base;
    ctx.N = (N > 0) ? N : (int64_t)(fmt->mask + 1ULL);
    switch (domain) {
        case SBP_DOM_LOG: ctx.mirror = (int64_t)fmt->one; break;
        case SBP_DOM_LIN: ctx.mirror = (int64_t)fmt->msb; break;
        default:          ctx.mirror = 0;                 break;
    }
    return ctx;
}

/* Euclidean modulo: always in [0, N) for N > 0. */
static inline int64_t sbp_dom_emod(int64_t d, int64_t N) {
    int64_t r = d % N;
    return (r < 0) ? (r + N) : r;
}

/* ---- Core readings (P00G Sections 2 & 3) ---- */
static inline int64_t sbp_rd_int(int64_t d) { return d; }
static inline double  sbp_rd_lin(double Q, double lnB, int64_t d) { return (lnB * (double)d) / Q; }
static inline double  sbp_rd_log(double Q, double lnB, int64_t d) { return exp((lnB * (double)d) / Q); }
static inline int64_t sbp_rd_ang_mod(int64_t N, int64_t d) { return sbp_dom_emod(d, N); }

/* Position reading rpos(M, p) = rd(p - M). */
static inline double sbp_dom_rpos(const sbp_domain_ctx_t *ctx, int64_t p) {
    int64_t d = p - ctx->mirror;
    switch (ctx->domain) {
        case SBP_DOM_INT: return (double)sbp_rd_int(d);
        case SBP_DOM_LIN: return sbp_rd_lin(ctx->Q, ctx->lnB, d);
        case SBP_DOM_LOG: return sbp_rd_log(ctx->Q, ctx->lnB, d);
        case SBP_DOM_ANG: return (double)sbp_rd_ang_mod(ctx->N, d);
    }
    return 0.0;
}

/* ---- Native integer line operations (P00E / P00G Section 1) ---- */
static inline int64_t sbp_dom_line_add(int64_t M, int64_t p, int64_t q) {
    return p + q - M;
}
static inline int64_t sbp_dom_line_sub(int64_t M, int64_t p, int64_t q) {
    return p - q + M;
}
static inline int64_t sbp_dom_line_reflect(int64_t M, int64_t p) {
    return 2 * M - p;
}
static inline int64_t sbp_dom_line_scale(int64_t M, uint64_t n, int64_t p) {
    return M + (int64_t)n * (p - M);
}
static inline int64_t sbp_dom_line_integrate(int64_t p, uint64_t k) {
    return p + (int64_t)k;
}
static inline int64_t sbp_dom_line_sum(const int64_t *ds, size_t len) {
    int64_t acc = 0;
    for (size_t i = 0; i < len; i++) acc += ds[i];
    return acc;
}
static inline int64_t sbp_dom_line_add_mod(int64_t M, int64_t N, int64_t p, int64_t q) {
    return sbp_dom_emod(p + q - M, N);
}
static inline int64_t sbp_dom_line_sub_mod(int64_t M, int64_t N, int64_t p, int64_t q) {
    return sbp_dom_emod(p - q + M, N);
}
static inline int64_t sbp_dom_line_reflect_mod(int64_t M, int64_t N, int64_t p) {
    return sbp_dom_emod(2 * M - p, N);
}

/* ---- Integral domain switch (P00G Section 4: integral_switches_domains) ---- */
typedef struct {
    int64_t p_int;     /* line_integrate(p, k) */
    double  v_log;     /* rd_log(p + k) = rd_log(p) * rd_log(1)^k */
    double  v_lin;     /* rd_lin(p + k) = rd_lin(p) + k * rd_lin(1) */
    int64_t v_ang;     /* rd_ang_mod(N, p + k) */
} sbp_domain_switch_t;

static inline sbp_domain_switch_t sbp_dom_integral_switch(
    double Q, double lnB, int64_t N, int64_t p, uint64_t k) {
    sbp_domain_switch_t out;
    out.p_int = sbp_dom_line_integrate(p, k);
    out.v_log = sbp_rd_log(Q, lnB, out.p_int);
    out.v_lin = sbp_rd_lin(Q, lnB, out.p_int);
    out.v_ang = sbp_rd_ang_mod(N, out.p_int);
    return out;
}

/* ---- Cross-domain exact defects & bounds (P00G Section 5) ---- */
static inline double sbp_dom_eps(double Q, double lnB) {
    double s = exp(lnB / Q) - 1.0;
    return s * s;
}

/* cross_log_sum_defect: (rd_log(x + y) - 1) - (u + v) == u * v */
static inline double sbp_cross_log_sum_defect(double Q, double lnB, int64_t x, int64_t y) {
    double u = sbp_rd_log(Q, lnB, x) - 1.0;
    double v = sbp_rd_log(Q, lnB, y) - 1.0;
    return (sbp_rd_log(Q, lnB, x + y) - 1.0) - (u + v);
}

/* cross_log_sum_approx: returns 1 + u + v (valid within eps when |u|,|v| <= sqrt(eps)) */
static inline double sbp_cross_log_sum_approx(double Q, double lnB, int64_t x, int64_t y) {
    double u = sbp_rd_log(Q, lnB, x) - 1.0;
    double v = sbp_rd_log(Q, lnB, y) - 1.0;
    return 1.0 + u + v;
}

/* cross_log_diff_defect: (rd_log(x - y) - 1) - (u - v) == -(v * (u - v)) / (1 + v) */
static inline double sbp_cross_log_diff_defect(double Q, double lnB, int64_t x, int64_t y) {
    double u = sbp_rd_log(Q, lnB, x) - 1.0;
    double v = sbp_rd_log(Q, lnB, y) - 1.0;
    return (sbp_rd_log(Q, lnB, x - y) - 1.0) - (u - v);
}

/* cross_ang_sum_defect_mod: wrap = 0 or N such that rd_ang(x+y) = rd_ang(x)+rd_ang(y)-wrap */
typedef struct {
    int64_t result;
    int64_t wrap;
} sbp_ang_sum_t;

static inline sbp_ang_sum_t sbp_cross_ang_sum_defect_mod(int64_t N, int64_t x, int64_t y) {
    int64_t s = sbp_rd_ang_mod(N, x) + sbp_rd_ang_mod(N, y);
    int64_t wrap = (s < N) ? 0 : N;
    sbp_ang_sum_t out;
    out.result = s - wrap;
    out.wrap = wrap;
    return out;
}

/* ---- Log x Polar vector-scalar & vector-vector ops (P00G Section 6) ---- */
typedef struct {
    int64_t r;
    int64_t t;
} sbp_dom_vec_t;

typedef struct {
    double x;
    double y;
} sbp_dom_cart_t;

static inline double sbp_dom_ang_of(int64_t N, int64_t t) {
    return (2.0 * SBP_DOM_PI * (double)sbp_rd_ang_mod(N, t)) / (double)N;
}

static inline sbp_dom_cart_t sbp_dom_vec_to_cart(
    double Q, double lnB, int64_t N, sbp_dom_vec_t v) {
    double mag = sbp_rd_log(Q, lnB, v.r);
    double ang = sbp_dom_ang_of(N, v.t);
    sbp_dom_cart_t c;
    c.x = mag * cos(ang);
    c.y = mag * sin(ang);
    return c;
}

/* scalar_vector_mod: scale vector (r, t) by log scalar s -> (r + s, t) */
static inline sbp_dom_vec_t sbp_dom_scalar_vec(int64_t s, sbp_dom_vec_t v) {
    sbp_dom_vec_t out;
    out.r = v.r + s;
    out.t = v.t;
    return out;
}

/* vector_vector_mod: complex product (r1, t1) * (r2, t2) -> (r1 + r2, (t1 + t2) mod N) */
static inline sbp_dom_vec_t sbp_dom_vec_mul(int64_t N, sbp_dom_vec_t a, sbp_dom_vec_t b) {
    sbp_dom_vec_t out;
    out.r = a.r + b.r;
    out.t = sbp_dom_line_add_mod(0, N, a.t, b.t);
    return out;
}

/* ---- Squaring & halving accuracy primitives (P00G + P95 + P85d) ---- */

/* Exact line squaring: line_scale(M, 2, p) = 2p - M
 *   LOG: x -> x^2    LIN: x -> 2x    INT: d -> 2d */
static inline int64_t sbp_dom_line_square(int64_t M, int64_t p) {
    return sbp_dom_line_scale(M, 2, p);
}

/* Lossless line halving: M + q with remainder rem in {-1, 0, +1}
 *   LOG: x -> sqrt(x) (up to rem)    LIN: x -> x / 2 (up to rem) */
typedef struct {
    int64_t pos;
    int64_t rem;
} sbp_dom_halve_t;

static inline sbp_dom_halve_t sbp_dom_line_halve_exact(int64_t M, int64_t p) {
    int64_t d = p - M;
    int64_t q = d / 2;
    int64_t r = d - 2 * q;
    sbp_dom_halve_t out;
    out.pos = M + q;
    out.rem = r;
    return out;
}

static inline int64_t sbp_dom_line_halve(int64_t M, int64_t p) {
    return sbp_dom_line_halve_exact(M, p).pos;
}

/* Round-half-away halving (symmetric <= 0.5 LSB rounding error). */
static inline int64_t sbp_dom_line_halve_round(int64_t M, int64_t p) {
    int64_t d = p - M;
    int64_t q = (d >= 0) ? ((d + 1) / 2) : -(((-d) + 1) / 2);
    return M + q;
}

/* Repeated squaring (x^(2^k) in LOG, 2^k*x in LIN) and repeated halving. */
static inline int64_t sbp_dom_line_pow2k(int64_t M, int64_t p, unsigned k) {
    return M + ((p - M) << k);
}

static inline int64_t sbp_dom_line_root2k(int64_t M, int64_t p, unsigned k) {
    int64_t d = p - M;
    int64_t mag = (d < 0) ? -d : d;
    int64_t q = (k == 0) ? mag : ((mag + ((int64_t)1 << (k - 1))) >> k);
    return M + ((d < 0) ? -q : q);
}

/* P95_SquareWrappedAddSub.v:
 *   square_wrapped callback type: corr(is_sub, gap) -> signed integer position correction
 *   Implements exact O(1) cancellation, position squaring (line_scale M 2),
 *   and exact division (line_sub M num den) for A - B = (A^2 - B^2) / (A + B). */
typedef int64_t (*sbp_dom_corr_fn)(bool is_sub, int64_t gap, void *ctx);

static inline int64_t sbp_dom_square_wrapped_op(
    int64_t M, int64_t zero_word, bool is_sub, int64_t a, int64_t b,
    sbp_dom_corr_fn corr, void *ctx) {
    if (is_sub && a == b) return zero_word;
    int64_t big = (a >= b) ? a : b;
    int64_t sml = (a >= b) ? b : a;
    int64_t gap = big - sml;
    if (!is_sub) {
        return big + corr(false, gap, ctx);
    }
    /* Subtraction via squared-difference identity: A - B = (A^2 - B^2) / (A + B) */
    int64_t big_sq = sbp_dom_line_square(M, big);
    int64_t sml_sq = sbp_dom_line_square(M, sml);
    int64_t gap_sq = big_sq - sml_sq; /* = 2 * gap */
    int64_t num = big_sq + corr(true, gap_sq, ctx);
    int64_t den = big + corr(false, gap, ctx);
    return sbp_dom_line_sub(M, num, den);
}

/* P85d_HeterodyneDifference.v gap-doubling identity:
 *   ln(1 - e^-psi) = ln(1 - e^(-2^n * psi)) - sum_{k=0}^{n-1} ln(1 + e^(-2^k * psi))
 * Uses pure integer gap doubling (<< 1) to push near-cancellation away from the pole. */
static inline double sbp_dom_gap_double_diff_log1mexp(double psi, unsigned n_doublings) {
    double sum_logs = 0.0;
    double g = psi;
    for (unsigned k = 0; k < n_doublings; k++) {
        sum_logs += log1p(exp(-g));
        g *= 2.0;
    }
    return log(-expm1(-g)) - sum_logs;
}

/* Integer gap-doubled correction accumulator (for arbitrary pluggable sum corr). */
static inline int64_t sbp_dom_gap_double_diff_int(
    int64_t gap, unsigned n_doublings, sbp_dom_corr_fn corr, void *ctx) {
    int64_t sum_corr = 0;
    int64_t g = gap;
    for (unsigned k = 0; k < n_doublings; k++) {
        sum_corr += corr(false, g, ctx);
        g <<= 1;
    }
    return corr(true, g, ctx) - sum_corr;
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_DOMAINS_H */
