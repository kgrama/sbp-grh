/*
 * Honest FP64 vs IEEE32 vs real SBP C SDK (sdk/c/sbp.h ONLY) drift benchmark
 * on 3D discrete-coil Biot-Savart field-line tracing:
 *   - Tokamak: 15 discrete D-shaped TF coils (+ 32-seg plasma filament ring)
 *   - W7-X Stellarator: 50 discrete non-planar modular coils
 *
 * NO sbp_domains.h, NO sbp_dom_gap_double_diff_log1mexp, NO log1p(exp(-psi)),
 * NO sbp_dom_vec_to_cart. Uses ONLY sdk/c/sbp.h two-reading P00F ops:
 *   sbp_log_offset_add / sbp_log_offset_sub / sbp_convert_offset_format
 *   sbp_unit_mul / sbp_unit_recip / sbp_convert_format
 *   sbp_polar_pack / sbp_polar_unpack / sbp_polar_mul
 *   sbp_from_double / sbp_to_double (pure-integer offset disp, no sbp_linear_offset)
 *
 * Build:
 *   gcc -O2 -Wall -Wextra -I../c bench_fusion_drift.c ../c/sbp.c ../c/sbp_ieee.c -lm -o bench_fusion_drift
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

#include "../c/sbp.h"

#define B_PI         3.14159265358979323846
#define B_TWO_PI     6.28318530717958647692
#define B_MU0_OVER4P 1.0e-7
#define B_MAX_COILS  50
#define B_COIL_SEG   28
#define B_RING_SEG   32
#define B_NSTEPS     200

typedef struct {
    int    ncoils;
    int    has_ring;
    double r0;
    double ds;
    double k_coil;
    double k_ring;
    double eps2;
    double mx[B_MAX_COILS * B_COIL_SEG], my[B_MAX_COILS * B_COIL_SEG], mz[B_MAX_COILS * B_COIL_SEG];
    double dx[B_MAX_COILS * B_COIL_SEG], dy[B_MAX_COILS * B_COIL_SEG], dz[B_MAX_COILS * B_COIL_SEG];
    double rmx[B_RING_SEG], rmy[B_RING_SEG], rmz[B_RING_SEG];
    double rdx[B_RING_SEG], rdy[B_RING_SEG], rdz[B_RING_SEG];
} coil_set_t;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static void build_coil_set(coil_set_t *cs, int mode) {
    double cx[B_MAX_COILS * B_COIL_SEG], cy[B_MAX_COILS * B_COIL_SEG], cz[B_MAX_COILS * B_COIL_SEG];
    double rx[B_RING_SEG], ry[B_RING_SEG], rz[B_RING_SEG];
    cs->eps2 = 1.0e-4;

    if (mode == 0) {
        cs->ncoils = 15;
        cs->has_ring = 1;
        cs->r0 = 3.0;
        cs->ds = 0.20;
        cs->k_coil = B_MU0_OVER4P * 3.0e6;
        cs->k_ring = B_MU0_OVER4P * 0.625e6;
        double a_coil = 1.45;
        for (int c = 0; c < cs->ncoils; c++) {
            double phi_c = B_TWO_PI * (double)c / (double)cs->ncoils;
            double cp = cos(phi_c), sp = sin(phi_c);
            for (int k = 0; k < B_COIL_SEG; k++) {
                double th = B_TWO_PI * (double)k / (double)B_COIL_SEG;
                double R = 3.0 + a_coil * cos(th + 0.32 * sin(th));
                double Z = a_coil * 1.22 * sin(th);
                int idx = c * B_COIL_SEG + k;
                cx[idx] = R * cp; cy[idx] = R * sp; cz[idx] = Z;
            }
        }
        for (int k = 0; k < B_RING_SEG; k++) {
            double phi = B_TWO_PI * (double)k / (double)B_RING_SEG;
            rx[k] = 3.0 * cos(phi); ry[k] = 3.0 * sin(phi); rz[k] = 0.0;
        }
    } else {
        cs->ncoils = 50;
        cs->has_ring = 0;
        cs->r0 = 5.5;
        cs->ds = 0.24;
        cs->k_coil = B_MU0_OVER4P * 1.375e6;
        cs->k_ring = 0.0;
        double a_coil = 1.25, n_fp = 5.0;
        for (int c = 0; c < cs->ncoils; c++) {
            double phi_c = B_TWO_PI * (double)c / (double)cs->ncoils;
            double alpha = 0.5 * n_fp * phi_c;
            double ca = cos(alpha), sa = sin(alpha);
            double ell_r = a_coil * (1.0 + 0.12 * cos(n_fp * phi_c));
            double ell_z = a_coil * 1.32 * (1.0 - 0.08 * cos(n_fp * phi_c));
            for (int k = 0; k < B_COIL_SEG; k++) {
                double th = B_TWO_PI * (double)k / (double)B_COIL_SEG;
                double u = ell_r * cos(th), v = ell_z * sin(th);
                double R = 5.5 + (u * ca - v * sa);
                double Z = (u * sa + v * ca);
                double phi = phi_c + 0.085 * sin(2.0 * th - n_fp * phi_c);
                int idx = c * B_COIL_SEG + k;
                cx[idx] = R * cos(phi); cy[idx] = R * sin(phi); cz[idx] = Z;
            }
        }
    }

    for (int c = 0; c < cs->ncoils; c++) {
        int base = c * B_COIL_SEG;
        for (int k = 0; k < B_COIL_SEG; k++) {
            int i0 = base + k, i1 = base + ((k + 1) % B_COIL_SEG);
            cs->mx[i0] = 0.5 * (cx[i0] + cx[i1]);
            cs->my[i0] = 0.5 * (cy[i0] + cy[i1]);
            cs->mz[i0] = 0.5 * (cz[i0] + cz[i1]);
            cs->dx[i0] = cx[i1] - cx[i0];
            cs->dy[i0] = cy[i1] - cy[i0];
            cs->dz[i0] = cz[i1] - cz[i0];
        }
    }
    if (cs->has_ring) {
        for (int k = 0; k < B_RING_SEG; k++) {
            int k1 = (k + 1) % B_RING_SEG;
            cs->rmx[k] = 0.5 * (rx[k] + rx[k1]);
            cs->rmy[k] = 0.5 * (ry[k] + ry[k1]);
            cs->rmz[k] = 0.5 * (rz[k] + rz[k1]);
            cs->rdx[k] = rx[k1] - rx[k];
            cs->rdy[k] = ry[k1] - ry[k];
            cs->rdz[k] = rz[k1] - rz[k];
        }
    }
}

/* --- FP64 reference --- */
static void bs_f64(const coil_set_t *cs, double px, double py, double pz,
                   double *bx, double *by, double *bz) {
    double sx = 0.0, sy = 0.0, sz = 0.0;
    int nseg = cs->ncoils * B_COIL_SEG;
    for (int i = 0; i < nseg; i++) {
        double rx = px - cs->mx[i], ry = py - cs->my[i], rz = pz - cs->mz[i];
        double r2 = rx * rx + ry * ry + rz * rz + cs->eps2;
        double inv_r3 = 1.0 / (r2 * sqrt(r2));
        sx += (cs->dy[i] * rz - cs->dz[i] * ry) * inv_r3;
        sy += (cs->dz[i] * rx - cs->dx[i] * rz) * inv_r3;
        sz += (cs->dx[i] * ry - cs->dy[i] * rx) * inv_r3;
    }
    sx *= cs->k_coil; sy *= cs->k_coil; sz *= cs->k_coil;
    if (cs->has_ring) {
        double rsx = 0.0, rsy = 0.0, rsz = 0.0;
        for (int i = 0; i < B_RING_SEG; i++) {
            double rx = px - cs->rmx[i], ry = py - cs->rmy[i], rz = pz - cs->rmz[i];
            double r2 = rx * rx + ry * ry + rz * rz + cs->eps2;
            double inv_r3 = 1.0 / (r2 * sqrt(r2));
            rsx += (cs->rdy[i] * rz - cs->rdz[i] * ry) * inv_r3;
            rsy += (cs->rdz[i] * rx - cs->rdx[i] * rz) * inv_r3;
            rsz += (cs->rdx[i] * ry - cs->rdy[i] * rx) * inv_r3;
        }
        sx += rsx * cs->k_ring; sy += rsy * cs->k_ring; sz += rsz * cs->k_ring;
    }
    *bx = sx; *by = sy; *bz = sz;
}

/* --- IEEE32 --- */
static void bs_f32(const coil_set_t *cs, float px, float py, float pz,
                   float *bx, float *by, float *bz) {
    float sx = 0.0f, sy = 0.0f, sz = 0.0f;
    float eps2 = (float)cs->eps2;
    int nseg = cs->ncoils * B_COIL_SEG;
    for (int i = 0; i < nseg; i++) {
        float rx = px - (float)cs->mx[i], ry = py - (float)cs->my[i], rz = pz - (float)cs->mz[i];
        float r2 = rx * rx + ry * ry + rz * rz + eps2;
        float inv_r3 = 1.0f / (r2 * sqrtf(r2));
        float dx = (float)cs->dx[i], dy = (float)cs->dy[i], dz = (float)cs->dz[i];
        sx += (dy * rz - dz * ry) * inv_r3;
        sy += (dz * rx - dx * rz) * inv_r3;
        sz += (dx * ry - dy * rx) * inv_r3;
    }
    float kc = (float)cs->k_coil;
    sx *= kc; sy *= kc; sz *= kc;
    if (cs->has_ring) {
        float rsx = 0.0f, rsy = 0.0f, rsz = 0.0f;
        for (int i = 0; i < B_RING_SEG; i++) {
            float rx = px - (float)cs->rmx[i], ry = py - (float)cs->rmy[i], rz = pz - (float)cs->rmz[i];
            float r2 = rx * rx + ry * ry + rz * rz + eps2;
            float inv_r3 = 1.0f / (r2 * sqrtf(r2));
            float dx = (float)cs->rdx[i], dy = (float)cs->rdy[i], dz = (float)cs->rdz[i];
            rsx += (dy * rz - dz * ry) * inv_r3;
            rsy += (dz * rx - dx * rz) * inv_r3;
            rsz += (dx * ry - dy * rx) * inv_r3;
        }
        float kr = (float)cs->k_ring;
        sx += rsx * kr; sy += rsy * kr; sz += rsz * kr;
    }
    *bx = sx; *by = sy; *bz = sz;
}

/* --- Real SBP C SDK context (sdk/c/sbp.h ONLY) --- */
typedef struct {
    sbp_format_t fmt;
    uint64_t     rebases;
    uint64_t     ops;
} sbp_ctx_t;

static inline uint64_t off_encode(const sbp_format_t *fmt, double x) {
    if (isnan(x)) return fmt->nan;
    if (x == 0.0) return fmt->zero;
    if (isinf(x)) return x < 0.0 ? fmt->neg_inf : fmt->pos_inf;
    bool neg = x < 0.0;
    double scaled = fabs(x) * ((double)fmt->rdx / fmt->base.ln_base);
    uint64_t max_d = fmt->largest_pos - fmt->msb;
    if (scaled >= (double)max_d) return neg ? fmt->largest_neg : fmt->largest_pos;
    uint64_t d = (uint64_t)llround(scaled);
    if (d == 0ULL) return fmt->zero;
    if (d > max_d) d = max_d;
    return neg ? ((fmt->msb - 1ULL) - d) : (fmt->msb + d);
}
static inline bool off_to_disp(const sbp_format_t *fmt, uint64_t w, uint64_t *out_d, bool *out_neg) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) { *out_d = 0ULL; *out_neg = false; return true; }
    if (cls != SBP_CLS_FINITE_POS && cls != SBP_CLS_FINITE_NEG) return false;
    uint64_t c = w & fmt->mask;
    bool neg = c < fmt->msb;
    *out_d = neg ? ((fmt->msb - 1ULL) - c) : (c - fmt->msb);
    *out_neg = neg;
    return true;
}
static inline double off_decode(const sbp_format_t *fmt, uint64_t w) {
    uint64_t d = 0ULL;
    bool neg = false;
    if (!off_to_disp(fmt, w, &d, &neg)) {
        sbp_class_t cls = sbp_classify(fmt, w);
        if (cls == SBP_CLS_NEG_INF) return -INFINITY;
        if (cls == SBP_CLS_POS_INF) return INFINITY;
        return NAN;
    }
    if (d == 0ULL) return 0.0;
    sbp_u128 num = (sbp_u128)d * (sbp_u128)fmt->base.scale_num;
    sbp_u128 den = (sbp_u128)fmt->rdx * (sbp_u128)fmt->base.scale_den;
    double mag = (double)num / (double)den;
    return neg ? -mag : mag;
}
static inline uint64_t log_from_off(const sbp_format_t *fmt, uint64_t w_off) {
    return sbp_from_double(fmt, off_decode(fmt, w_off), fmt->base.ln_base);
}
static inline uint64_t off_from_log(const sbp_format_t *fmt, uint64_t w_log) {
    return off_encode(fmt, sbp_to_double(fmt, w_log, fmt->base.ln_base));
}
static inline uint64_t sc_add(sbp_ctx_t *c, uint64_t a, uint64_t b) {
    c->ops++;
    sbp_op_result_t r = sbp_log_offset_add(&c->fmt, a, b);
    if (r.rebased) { c->rebases++; return sbp_convert_offset_format(&r.fmt, &c->fmt, r.word); }
    return r.word;
}
static inline uint64_t sc_sub(sbp_ctx_t *c, uint64_t a, uint64_t b) {
    c->ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&c->fmt, a, b);
    if (r.rebased) { c->rebases++; return sbp_convert_offset_format(&r.fmt, &c->fmt, r.word); }
    return r.word;
}
static inline uint64_t sc_log_mul(sbp_ctx_t *c, uint64_t a, uint64_t b) {
    c->ops++;
    sbp_op_result_t r = sbp_unit_mul(&c->fmt, a, b);
    if (r.rebased) { c->rebases++; return sbp_convert_format(&r.fmt, &c->fmt, r.word); }
    return r.word;
}
static inline uint64_t sc_log_recip(sbp_ctx_t *c, uint64_t a) {
    c->ops++;
    sbp_op_result_t r = sbp_unit_recip(&c->fmt, a);
    if (r.rebased) { c->rebases++; return sbp_convert_format(&r.fmt, &c->fmt, r.word); }
    return r.word;
}
static inline uint64_t sc_mul(sbp_ctx_t *c, uint64_t a_off, uint64_t b_off) {
    return off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, a_off), log_from_off(&c->fmt, b_off)));
}
static inline uint64_t sc_log_sqrt_pos(sbp_ctx_t *c, uint64_t a_log) {
    c->ops++;
    sbp_class_t cl = sbp_classify(&c->fmt, a_log);
    if (cl == SBP_CLS_ZERO) return c->fmt.zero;
    if (cl != SBP_CLS_FINITE_POS) return c->fmt.nan;
    int64_t d = (int64_t)(a_log & c->fmt.mask) - (int64_t)c->fmt.one;
    int64_t half_d = (d >= 0) ? ((d + 1) >> 1) : -(((-d) + 1) >> 1);
    return (uint64_t)((int64_t)c->fmt.one + half_d);
}
static inline uint64_t sc_inv_r3_log(sbp_ctx_t *c, uint64_t r2_off) {
    uint64_t r2_l = log_from_off(&c->fmt, r2_off);
    uint64_t r_l = sc_log_sqrt_pos(c, r2_l);
    return sc_log_mul(c, sc_log_recip(c, r_l), sc_log_recip(c, r2_l));
}

typedef struct {
    uint64_t mx[B_MAX_COILS * B_COIL_SEG], my[B_MAX_COILS * B_COIL_SEG], mz[B_MAX_COILS * B_COIL_SEG];
    uint64_t dx[B_MAX_COILS * B_COIL_SEG], dy[B_MAX_COILS * B_COIL_SEG], dz[B_MAX_COILS * B_COIL_SEG];
    uint64_t rmx[B_RING_SEG], rmy[B_RING_SEG], rmz[B_RING_SEG];
    uint64_t rdx[B_RING_SEG], rdy[B_RING_SEG], rdz[B_RING_SEG];
    uint64_t kl_coil, kl_ring, eps2;
} sbp_coils_t;

static void encode_coils_sbp(const coil_set_t *cs, const sbp_ctx_t *c, sbp_coils_t *sc) {
    int nseg = cs->ncoils * B_COIL_SEG;
    for (int i = 0; i < nseg; i++) {
        sc->mx[i] = off_encode(&c->fmt, cs->mx[i]); sc->my[i] = off_encode(&c->fmt, cs->my[i]); sc->mz[i] = off_encode(&c->fmt, cs->mz[i]);
        sc->dx[i] = off_encode(&c->fmt, cs->dx[i]); sc->dy[i] = off_encode(&c->fmt, cs->dy[i]); sc->dz[i] = off_encode(&c->fmt, cs->dz[i]);
    }
    for (int i = 0; i < B_RING_SEG; i++) {
        sc->rmx[i] = off_encode(&c->fmt, cs->rmx[i]); sc->rmy[i] = off_encode(&c->fmt, cs->rmy[i]); sc->rmz[i] = off_encode(&c->fmt, cs->rmz[i]);
        sc->rdx[i] = off_encode(&c->fmt, cs->rdx[i]); sc->rdy[i] = off_encode(&c->fmt, cs->rdy[i]); sc->rdz[i] = off_encode(&c->fmt, cs->rdz[i]);
    }
    sc->kl_coil = sbp_from_double(&c->fmt, cs->k_coil, c->fmt.base.ln_base);
    sc->kl_ring = sbp_from_double(&c->fmt, cs->k_ring, c->fmt.base.ln_base);
    sc->eps2    = off_encode(&c->fmt, cs->eps2);
}

static void bs_sbp(sbp_ctx_t *c, const coil_set_t *cs, const sbp_coils_t *sc,
                   uint64_t px, uint64_t py, uint64_t pz,
                   uint64_t *bx, uint64_t *by, uint64_t *bz) {
    uint64_t sx = c->fmt.zero, sy = c->fmt.zero, sz = c->fmt.zero;
    int nseg = cs->ncoils * B_COIL_SEG;
    for (int i = 0; i < nseg; i++) {
        uint64_t rx = sc_sub(c, px, sc->mx[i]);
        uint64_t ry = sc_sub(c, py, sc->my[i]);
        uint64_t rz = sc_sub(c, pz, sc->mz[i]);
        uint64_t r2 = sc_add(c, sc_add(c, sc_mul(c, rx, rx), sc_mul(c, ry, ry)),
                                sc_add(c, sc_mul(c, rz, rz), sc->eps2));
        uint64_t inv_r3_l = sc_inv_r3_log(c, r2);
        uint64_t cx = sc_sub(c, sc_mul(c, sc->dy[i], rz), sc_mul(c, sc->dz[i], ry));
        uint64_t cy = sc_sub(c, sc_mul(c, sc->dz[i], rx), sc_mul(c, sc->dx[i], rz));
        uint64_t cz = sc_sub(c, sc_mul(c, sc->dx[i], ry), sc_mul(c, sc->dy[i], rx));
        sx = sc_add(c, sx, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, cx), inv_r3_l)));
        sy = sc_add(c, sy, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, cy), inv_r3_l)));
        sz = sc_add(c, sz, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, cz), inv_r3_l)));
    }
    sx = off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, sx), sc->kl_coil));
    sy = off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, sy), sc->kl_coil));
    sz = off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, sz), sc->kl_coil));
    if (cs->has_ring) {
        uint64_t rsx = c->fmt.zero, rsy = c->fmt.zero, rsz = c->fmt.zero;
        for (int i = 0; i < B_RING_SEG; i++) {
            uint64_t rx = sc_sub(c, px, sc->rmx[i]);
            uint64_t ry = sc_sub(c, py, sc->rmy[i]);
            uint64_t rz = sc_sub(c, pz, sc->rmz[i]);
            uint64_t r2 = sc_add(c, sc_add(c, sc_mul(c, rx, rx), sc_mul(c, ry, ry)),
                                    sc_add(c, sc_mul(c, rz, rz), sc->eps2));
            uint64_t inv_r3_l = sc_inv_r3_log(c, r2);
            uint64_t cx = sc_sub(c, sc_mul(c, sc->rdy[i], rz), sc_mul(c, sc->rdz[i], ry));
            uint64_t cy = sc_sub(c, sc_mul(c, sc->rdz[i], rx), sc_mul(c, sc->rdx[i], rz));
            uint64_t cz = sc_sub(c, sc_mul(c, sc->rdx[i], ry), sc_mul(c, sc->rdy[i], rx));
            rsx = sc_add(c, rsx, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, cx), inv_r3_l)));
            rsy = sc_add(c, rsy, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, cy), inv_r3_l)));
            rsz = sc_add(c, rsz, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, cz), inv_r3_l)));
        }
        sx = sc_add(c, sx, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, rsx), sc->kl_ring)));
        sy = sc_add(c, sy, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, rsy), sc->kl_ring)));
        sz = sc_add(c, sz, off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, rsz), sc->kl_ring)));
    }
    *bx = sx; *by = sy; *bz = sz;
}

static double sbp_dir(sbp_ctx_t *c, uint64_t bx, uint64_t by, uint64_t bz,
                      uint64_t *ux, uint64_t *uy, uint64_t *uz) {
    uint64_t b2 = sc_add(c, sc_add(c, sc_mul(c, bx, bx), sc_mul(c, by, by)), sc_mul(c, bz, bz));
    uint64_t bm_l = sc_log_sqrt_pos(c, log_from_off(&c->fmt, b2));
    uint64_t inv_b_l = sc_log_recip(c, bm_l);
    *ux = off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, bx), inv_b_l));
    *uy = off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, by), inv_b_l));
    *uz = off_from_log(&c->fmt, sc_log_mul(c, log_from_off(&c->fmt, bz), inv_b_l));
    return sbp_to_double(&c->fmt, bm_l, c->fmt.base.ln_base);
}

static void polar16_scale_xy(sbp_ctx_t *c, uint64_t bx_off, uint64_t by_off, uint64_t scale_log16,
                             double *dx_out, double *dy_out) {
    double bx_d = off_decode(&c->fmt, bx_off), by_d = off_decode(&c->fmt, by_off);
    double bxy = sqrt(bx_d * bx_d + by_d * by_d);
    if (bxy == 0.0) { *dx_out = 0.0; *dy_out = 0.0; return; }
    int64_t th = (int64_t)llround(atan2(by_d, bx_d) * (65536.0 / B_TWO_PI)) & 65535LL;
    uint64_t rho_b = sbp_from_double(&c->fmt, bxy, c->fmt.base.ln_base);
    uint64_t d_b = (uint64_t)((int64_t)rho_b - (int64_t)c->fmt.one);
    uint64_t d_s = (uint64_t)((int64_t)scale_log16 - (int64_t)c->fmt.one);
    uint64_t mr = 1ULL << 15;
    uint64_t z_b = sbp_polar_pack(16, 16, (mr + d_b) & 65535ULL, (uint64_t)th);
    uint64_t z_s = sbp_polar_pack(16, 16, (mr + d_s) & 65535ULL, 0ULL);
    uint64_t z_p = sbp_polar_mul(16, 16, z_b, z_s);
    c->ops++;
    sbp_polar_t up = sbp_polar_unpack(16, 16, z_p);
    int64_t d_out = (int64_t)up.rho - (int64_t)mr;
    uint64_t rho_out = (uint64_t)((int64_t)c->fmt.one + d_out);
    double mag = sbp_to_double(&c->fmt, rho_out, c->fmt.base.ln_base);
    double ang = (B_TWO_PI * (double)up.theta) / 65536.0;
    *dx_out = mag * cos(ang); *dy_out = mag * sin(ang);
}

static void run_case(const char *label, int mode) {
    coil_set_t cs;
    build_coil_set(&cs, mode);
    double x0 = cs.r0 + (mode == 0 ? 0.45 : 0.34);
    double y0 = 0.0, z0 = 0.0;
    double h = cs.ds;

    double ref_x[B_NSTEPS + 1], ref_y[B_NSTEPS + 1], ref_z[B_NSTEPS + 1];
    double ref_bmin = 1e30, ref_bmax = 0.0;
    ref_x[0] = x0; ref_y[0] = y0; ref_z[0] = z0;

    double t0 = now_ms();
    for (int s = 0; s < B_NSTEPS; s++) {
        double x = ref_x[s], y = ref_y[s], z = ref_z[s];
        double bx, by, bz, bm;
        bs_f64(&cs, x, y, z, &bx, &by, &bz);
        bm = sqrt(bx*bx+by*by+bz*bz);
        if (bm < ref_bmin) ref_bmin = bm;
        if (bm > ref_bmax) ref_bmax = bm;
        double k1x=bx/bm, k1y=by/bm, k1z=bz/bm;
        bs_f64(&cs, x+0.5*h*k1x, y+0.5*h*k1y, z+0.5*h*k1z, &bx, &by, &bz); bm = sqrt(bx*bx+by*by+bz*bz);
        double k2x=bx/bm, k2y=by/bm, k2z=bz/bm;
        bs_f64(&cs, x+0.5*h*k2x, y+0.5*h*k2y, z+0.5*h*k2z, &bx, &by, &bz); bm = sqrt(bx*bx+by*by+bz*bz);
        double k3x=bx/bm, k3y=by/bm, k3z=bz/bm;
        bs_f64(&cs, x+h*k3x, y+h*k3y, z+h*k3z, &bx, &by, &bz); bm = sqrt(bx*bx+by*by+bz*bz);
        double k4x=bx/bm, k4y=by/bm, k4z=bz/bm;
        ref_x[s+1] = x + (h/6.0)*(k1x + 2*k2x + 2*k3x + k4x);
        ref_y[s+1] = y + (h/6.0)*(k1y + 2*k2y + 2*k3y + k4y);
        ref_z[s+1] = z + (h/6.0)*(k1z + 2*k2z + 2*k3z + k4z);
    }
    double dt_f64 = now_ms() - t0;

    printf("\n=== %s (%d discrete coils, %d RK4 steps, arc=%.1f m) ===\n",
           label, cs.ncoils, B_NSTEPS, B_NSTEPS * h);
    printf("%-10s | %11s | %11s | %13s | %6s | %8s | %8s\n",
           "Engine", "max_err(m)", "end_err(m)", "B range (T)", "nonfin", "time(ms)", "rebases");
    printf("-----------+-------------+-------------+---------------+--------+----------+---------\n");
    printf("%-10s | %11.3e | %11.3e | %5.3f..%5.3f  | %6d | %8.2f | %8llu\n",
           "FP64", 0.0, 0.0, ref_bmin, ref_bmax, 0, dt_f64, 0ULL);

    /* IEEE32 */
    {
        float x = (float)x0, y = (float)y0, z = (float)z0, fh = (float)h;
        double max_e = 0.0, end_e = 0.0, bmin = 1e30, bmax = 0.0;
        int nonfin = 0;
        t0 = now_ms();
        for (int s = 0; s < B_NSTEPS; s++) {
            float bx, by, bz, bm;
            bs_f32(&cs, x, y, z, &bx, &by, &bz);
            bm = sqrtf(bx*bx+by*by+bz*bz);
            if (bm < bmin) bmin = bm;
            if (bm > bmax) bmax = bm;
            float k1x=bx/bm, k1y=by/bm, k1z=bz/bm;
            bs_f32(&cs, x+0.5f*fh*k1x, y+0.5f*fh*k1y, z+0.5f*fh*k1z, &bx, &by, &bz); bm = sqrtf(bx*bx+by*by+bz*bz);
            float k2x=bx/bm, k2y=by/bm, k2z=bz/bm;
            bs_f32(&cs, x+0.5f*fh*k2x, y+0.5f*fh*k2y, z+0.5f*fh*k2z, &bx, &by, &bz); bm = sqrtf(bx*bx+by*by+bz*bz);
            float k3x=bx/bm, k3y=by/bm, k3z=bz/bm;
            bs_f32(&cs, x+fh*k3x, y+fh*k3y, z+fh*k3z, &bx, &by, &bz); bm = sqrtf(bx*bx+by*by+bz*bz);
            float k4x=bx/bm, k4y=by/bm, k4z=bz/bm;
            x += (fh/6.0f)*(k1x + 2.0f*k2x + 2.0f*k3x + k4x);
            y += (fh/6.0f)*(k1y + 2.0f*k2y + 2.0f*k3y + k4y);
            z += (fh/6.0f)*(k1z + 2.0f*k2z + 2.0f*k3z + k4z);
            if (!isfinite(x) || !isfinite(y) || !isfinite(z)) { nonfin++; continue; }
            double e = sqrt(pow((double)x - ref_x[s+1], 2) + pow((double)y - ref_y[s+1], 2) + pow((double)z - ref_z[s+1], 2));
            if (e > max_e) max_e = e;
            end_e = e;
        }
        double dt = now_ms() - t0;
        printf("%-10s | %11.3e | %11.3e | %5.3f..%5.3f  | %6d | %8.2f | %8llu\n",
               "IEEE32", max_e, end_e, bmin, bmax, nonfin, dt, 0ULL);
    }

    /* Real SBP32 (sdk/c/sbp.h ONLY: sbp_log_offset_add/sub + sbp_unit_mul/recip) */
    {
        sbp_ctx_t ctx = { sbp_make_format(SBP_32, SBP_BASE_E), 0, 0 };
        static sbp_coils_t sc;
        encode_coils_sbp(&cs, &ctx, &sc);
        uint64_t sx = off_encode(&ctx.fmt, x0), sy = off_encode(&ctx.fmt, y0), sz = off_encode(&ctx.fmt, z0);
        uint64_t sh = off_encode(&ctx.fmt, h), sh2 = off_encode(&ctx.fmt, 0.5*h);
        uint64_t s6 = off_encode(&ctx.fmt, h/6.0), s2 = off_encode(&ctx.fmt, 2.0);
        double max_e = 0.0, end_e = 0.0, bmin = 1e30, bmax = 0.0;
        int nonfin = 0;
        t0 = now_ms();
        for (int s = 0; s < B_NSTEPS; s++) {
            uint64_t bx, by, bz;
            uint64_t k1x, k1y, k1z, k2x, k2y, k2z, k3x, k3y, k3z, k4x, k4y, k4z;
            bs_sbp(&ctx, &cs, &sc, sx, sy, sz, &bx, &by, &bz);
            double bm = sbp_dir(&ctx, bx, by, bz, &k1x, &k1y, &k1z);
            if (bm < bmin) bmin = bm;
            if (bm > bmax) bmax = bm;
            bs_sbp(&ctx, &cs, &sc, sc_add(&ctx, sx, sc_mul(&ctx, sh2, k1x)),
                                   sc_add(&ctx, sy, sc_mul(&ctx, sh2, k1y)),
                                   sc_add(&ctx, sz, sc_mul(&ctx, sh2, k1z)), &bx, &by, &bz);
            (void)sbp_dir(&ctx, bx, by, bz, &k2x, &k2y, &k2z);
            bs_sbp(&ctx, &cs, &sc, sc_add(&ctx, sx, sc_mul(&ctx, sh2, k2x)),
                                   sc_add(&ctx, sy, sc_mul(&ctx, sh2, k2y)),
                                   sc_add(&ctx, sz, sc_mul(&ctx, sh2, k2z)), &bx, &by, &bz);
            (void)sbp_dir(&ctx, bx, by, bz, &k3x, &k3y, &k3z);
            bs_sbp(&ctx, &cs, &sc, sc_add(&ctx, sx, sc_mul(&ctx, sh, k3x)),
                                   sc_add(&ctx, sy, sc_mul(&ctx, sh, k3y)),
                                   sc_add(&ctx, sz, sc_mul(&ctx, sh, k3z)), &bx, &by, &bz);
            (void)sbp_dir(&ctx, bx, by, bz, &k4x, &k4y, &k4z);
            sx = sc_add(&ctx, sx, sc_mul(&ctx, s6, sc_add(&ctx, sc_add(&ctx, k1x, k4x), sc_mul(&ctx, s2, sc_add(&ctx, k2x, k3x)))));
            sy = sc_add(&ctx, sy, sc_mul(&ctx, s6, sc_add(&ctx, sc_add(&ctx, k1y, k4y), sc_mul(&ctx, s2, sc_add(&ctx, k2y, k3y)))));
            sz = sc_add(&ctx, sz, sc_mul(&ctx, s6, sc_add(&ctx, sc_add(&ctx, k1z, k4z), sc_mul(&ctx, s2, sc_add(&ctx, k2z, k3z)))));
            double x = off_decode(&ctx.fmt, sx), y = off_decode(&ctx.fmt, sy), z = off_decode(&ctx.fmt, sz);
            if (!isfinite(x) || !isfinite(y) || !isfinite(z)) { nonfin++; continue; }
            double e = sqrt(pow(x - ref_x[s+1], 2) + pow(y - ref_y[s+1], 2) + pow(z - ref_z[s+1], 2));
            if (e > max_e) max_e = e;
            end_e = e;
        }
        double dt = now_ms() - t0;
        printf("%-10s | %11.3e | %11.3e | %5.3f..%5.3f  | %6d | %8.2f | %8llu\n",
               "SBP32", max_e, end_e, bmin, bmax, nonfin, dt, (unsigned long long)ctx.rebases);
    }

    /* Real Polar16 (sdk/c/sbp.h ONLY: SBP_16 base e^16 + sbp_polar_pack/unpack/mul) */
    {
        sbp_format_t f16 = sbp_make_format(SBP_16, SBP_BASE_E);
        sbp_ctx_t ctx = { sbp_scale_format(&f16, 16ULL), 0, 0 };
        static sbp_coils_t sc;
        encode_coils_sbp(&cs, &ctx, &sc);
        double x = x0, y = y0, z = z0;
        double max_e = 0.0, end_e = 0.0, bmin = 1e30, bmax = 0.0;
        int nonfin = 0;
        t0 = now_ms();
        for (int s = 0; s < B_NSTEPS; s++) {
            uint64_t bx, by, bz, ux, uy, uz;
            bs_sbp(&ctx, &cs, &sc, off_encode(&ctx.fmt, x), off_encode(&ctx.fmt, y), off_encode(&ctx.fmt, z), &bx, &by, &bz);
            double bm = sbp_dir(&ctx, bx, by, bz, &ux, &uy, &uz);
            if (bm < bmin) bmin = bm;
            if (bm > bmax) bmax = bm;
            double dmx = 0.0, dmy = 0.0;
            polar16_scale_xy(&ctx, bx, by, sbp_from_double(&ctx.fmt, 0.5*h/bm, ctx.fmt.base.ln_base), &dmx, &dmy);
            double dmz = 0.5 * h * off_decode(&ctx.fmt, uz);
            bs_sbp(&ctx, &cs, &sc, off_encode(&ctx.fmt, x+dmx), off_encode(&ctx.fmt, y+dmy), off_encode(&ctx.fmt, z+dmz), &bx, &by, &bz);
            double bm2 = sbp_dir(&ctx, bx, by, bz, &ux, &uy, &uz);
            double dx1 = 0.0, dy1 = 0.0;
            polar16_scale_xy(&ctx, bx, by, sbp_from_double(&ctx.fmt, h/bm2, ctx.fmt.base.ln_base), &dx1, &dy1);
            x += dx1; y += dy1; z += h * off_decode(&ctx.fmt, uz);
            if (!isfinite(x) || !isfinite(y) || !isfinite(z)) { nonfin++; continue; }
            double e = sqrt(pow(x - ref_x[s+1], 2) + pow(y - ref_y[s+1], 2) + pow(z - ref_z[s+1], 2));
            if (e > max_e) max_e = e;
            end_e = e;
        }
        double dt = now_ms() - t0;
        printf("%-10s | %11.3e | %11.3e | %5.3f..%5.3f  | %6d | %8.2f | %8llu\n",
               "Polar16", max_e, end_e, bmin, bmax, nonfin, dt, (unsigned long long)ctx.rebases);
    }
}

int main(void) {
    run_case("Tokamak", 0);
    run_case("W7-X Stellarator", 1);
    return 0;
}
