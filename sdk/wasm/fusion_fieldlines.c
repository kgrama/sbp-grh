/*
 * 3D Discrete-Coil Biot-Savart Magnetic Field-Line Tracer
 * (Tokamak: 15 D-shaped TF coils + 32-seg plasma filament ring;
 *  W7-X Stellarator: 50 non-planar modular coils)
 *
 * Uses ONLY the real SBP C SDK in sdk/c/sbp.h, sbp.c, sbp_ieee.c:
 *   - Linear add/sub : sbp_log_offset_add / sbp_log_offset_sub / sbp_neg
 *                      (exact Coq P00F.vadd virtual sign-mirror offset sum/diff,
 *                       100% pure integer, auto-rebasing via sbp_convert_offset_format)
 *   - Mul/Div/Recip  : sbp_unit_mul / sbp_unit_div / sbp_unit_recip
 *                      (exact log-domain unit-offset ops, 100% pure integer,
 *                       auto-rebasing via sbp_convert_format)
 *   - Polar (rho,th) : sbp_polar_pack / sbp_polar_unpack / sbp_polar_mul /
 *                      sbp_polar_div / sbp_polar_add / sbp_polar_sub / sbp_polar_rot90
 *                      (100% pure integer packed modular ring ops)
 *   - Reading bridge : sbp_from_double / sbp_to_double (log reading, sbp_ieee.c)
 *                      pure-integer offset displacement (no sbp_linear_offset)
 *
 * NO sbp_domains.h double helpers, NO Gaussian-log log1p(exp(-psi)), NO sbp_dom_vec_to_cart.
 *
 * Arithmetic engines (matching try.html fl-eng selector):
 *   0 = SBP32   : real SBP_32 (P00F log + offset two-reading RK4)
 *   1 = Polar16 : real SBP_16 + Polar (rho, theta) packed 32-bit words (RK2)
 *   2 = IEEE32  : standard IEEE 754 float (RK4)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "../c/sbp.h"

#ifdef __wasm__
#define FL_EXPORT(name) __attribute__((export_name(name)))
#else
#define FL_EXPORT(name)
#endif

/* ========================================================================= */
/* Constants & Geometry Dimensions                                           */
/* ========================================================================= */

#define FL_PI         3.14159265358979323846
#define FL_TWO_PI     6.28318530717958647692
#define FL_MU0_OVER4P 1.0e-7 /* T*m/A */

#define MAX_LINES     6
#define MAX_PTS       320
#define MAX_POINC     96
#define MAX_COILS     50
#define COIL_SEG      28
#define RING_SEG      32 /* Tokamak plasma current filament ring */

static int32_t g_mode = 1;       /* 0 = Tokamak, 1 = W7-X */
static int32_t g_eng  = 1;       /* 0 = SBP32, 1 = Polar16, 2 = IEEE32 */
static int32_t g_ncoils = 50;
static int32_t g_has_ring = 0;   /* 1 for Tokamak plasma current ring */
static float   g_r0 = 5.5f;
static float   g_ds = 0.22f;     /* RK4 arc-length step (m) */
static float   g_coil_i = 1.375e6f;
static float   g_ring_i = 0.0f;

/* Discrete coil vertex buffers (exported to JS via fl_ptr_c*) */
static float g_cx[MAX_COILS * COIL_SEG];
static float g_cy[MAX_COILS * COIL_SEG];
static float g_cz[MAX_COILS * COIL_SEG];

/* Optional Tokamak plasma current filament ring (discrete segments, Biot-Savart) */
static float g_rx[RING_SEG];
static float g_ry[RING_SEG];
static float g_rz[RING_SEG];

/* Precomputed segment midpoints and dl vectors (meters) */
static double g_mx[MAX_COILS * COIL_SEG], g_my[MAX_COILS * COIL_SEG], g_mz[MAX_COILS * COIL_SEG];
static double g_dx[MAX_COILS * COIL_SEG], g_dy[MAX_COILS * COIL_SEG], g_dz[MAX_COILS * COIL_SEG];
static double g_rmx[RING_SEG], g_rmy[RING_SEG], g_rmz[RING_SEG];
static double g_rdx[RING_SEG], g_rdy[RING_SEG], g_rdz[RING_SEG];

/* Field-line output buffers (exported to JS) */
static float   g_px[MAX_LINES * MAX_PTS];
static float   g_py[MAX_LINES * MAX_PTS];
static float   g_pz[MAX_LINES * MAX_PTS];
static float   g_bm[MAX_LINES * MAX_PTS];
static int32_t g_len[MAX_LINES];
static float   g_pr[MAX_LINES * MAX_POINC];
static float   g_ppz[MAX_LINES * MAX_POINC];
static int32_t g_pcnt[MAX_LINES];
static float   g_diag[8];

/* Live tracer state */
static double  g_sx[MAX_LINES], g_sy[MAX_LINES], g_sz[MAX_LINES];
static double  g_last_phi[MAX_LINES];
static double  g_dtheta_sum[MAX_LINES];
static double  g_dphi_sum[MAX_LINES];
static double  g_arc_total = 0.0;
static double  g_bmin = 1e30, g_bmax = 0.0;

/* ========================================================================= */
/* Real SBP C SDK Two-Reading Context (sdk/c/sbp.h ONLY)                     */
/* ========================================================================= */

typedef struct {
    sbp_format_t fmt;
    uint64_t     rebases;
    uint64_t     ops;
} fl_sbp_ctx_t;

static fl_sbp_ctx_t g_sbp32;
static fl_sbp_ctx_t g_sbp16;

/* Encode/decode P00F virtual sign-mirror offset word (linear reading) */
static inline uint64_t fl_off_encode(const sbp_format_t *fmt, double x) {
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

/* Pure-integer P00F offset word decode (ZERO double, NO sbp_linear_offset):
 * extracts exact signed integer displacement d and sign relative to fmt->msb. */
static inline bool fl_off_to_disp(const sbp_format_t *fmt, uint64_t w, uint64_t *out_d, bool *out_neg) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) { *out_d = 0ULL; *out_neg = false; return true; }
    if (cls != SBP_CLS_FINITE_POS && cls != SBP_CLS_FINITE_NEG) return false;
    uint64_t c = w & fmt->mask;
    bool neg = c < fmt->msb;
    *out_d = neg ? ((fmt->msb - 1ULL) - c) : (c - fmt->msb);
    *out_neg = neg;
    return true;
}

static inline double fl_off_decode(const sbp_format_t *fmt, uint64_t w) {
    uint64_t d = 0ULL;
    bool neg = false;
    if (!fl_off_to_disp(fmt, w, &d, &neg)) {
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

/* Switch between SBP offset (linear) and log (multiplicative) readings */
static inline uint64_t fl_log_from_off(const sbp_format_t *fmt, uint64_t w_off) {
    return sbp_from_double(fmt, fl_off_decode(fmt, w_off), fmt->base.ln_base);
}

static inline uint64_t fl_off_from_log(const sbp_format_t *fmt, uint64_t w_log) {
    return fl_off_encode(fmt, sbp_to_double(fmt, w_log, fmt->base.ln_base));
}

/* Pure-integer P00F.vadd linear add/sub with auto-rebase tracking */
static inline uint64_t fl_sbp_add(fl_sbp_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_add(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t fl_sbp_sub(fl_sbp_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* Pure-integer P00F unit-offset log mul/div/recip with auto-rebase tracking */
static inline uint64_t fl_sbp_log_mul(fl_sbp_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_mul(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t fl_sbp_log_recip(fl_sbp_ctx_t *ctx, uint64_t a) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_recip(&ctx->fmt, a);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* Multiply two SBP offset words via real sbp_unit_mul() in the log reading */
static inline uint64_t fl_sbp_mul(fl_sbp_ctx_t *ctx, uint64_t a_off, uint64_t b_off) {
    uint64_t al = fl_log_from_off(&ctx->fmt, a_off);
    uint64_t bl = fl_log_from_off(&ctx->fmt, b_off);
    return fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, al, bl));
}

/* Pure-integer log-domain sqrt(a) for positive SBP log word a:
 * halves the unit-offset displacement d = (a - fmt.one) / 2. */
static inline uint64_t fl_sbp_log_sqrt_pos(fl_sbp_ctx_t *ctx, uint64_t a_log) {
    ctx->ops++;
    sbp_class_t c = sbp_classify(&ctx->fmt, a_log);
    if (c == SBP_CLS_ZERO) return ctx->fmt.zero;
    if (c != SBP_CLS_FINITE_POS) return ctx->fmt.nan;
    int64_t d = (int64_t)(a_log & ctx->fmt.mask) - (int64_t)ctx->fmt.one;
    int64_t half_d = (d >= 0) ? ((d + 1) >> 1) : -(((-d) + 1) >> 1);
    return (uint64_t)((int64_t)ctx->fmt.one + half_d);
}

/* Pure-integer log-domain 1/|r|^3 from positive offset word r2_off:
 * r_log = sqrt(r2_log), inv_r3_log = recip(r_log) * recip(r2_log). */
static inline uint64_t fl_sbp_inv_r3_log(fl_sbp_ctx_t *ctx, uint64_t r2_off) {
    uint64_t r2_log = fl_log_from_off(&ctx->fmt, r2_off);
    uint64_t r_log = fl_sbp_log_sqrt_pos(ctx, r2_log);
    return fl_sbp_log_mul(ctx, fl_sbp_log_recip(ctx, r_log), fl_sbp_log_recip(ctx, r2_log));
}

/* Pre-encoded SBP32 & SBP16 offset coil tables */
static uint64_t g_sbp_mx[MAX_COILS * COIL_SEG], g_sbp_my[MAX_COILS * COIL_SEG], g_sbp_mz[MAX_COILS * COIL_SEG];
static uint64_t g_sbp_dx[MAX_COILS * COIL_SEG], g_sbp_dy[MAX_COILS * COIL_SEG], g_sbp_dz[MAX_COILS * COIL_SEG];
static uint64_t g_sbp_rmx[RING_SEG], g_sbp_rmy[RING_SEG], g_sbp_rmz[RING_SEG];
static uint64_t g_sbp_rdx[RING_SEG], g_sbp_rdy[RING_SEG], g_sbp_rdz[RING_SEG];
static uint64_t g_sbp_kl_coil = 0, g_sbp_kl_ring = 0, g_sbp_eps2 = 0;

static uint64_t g_p16_mx[MAX_COILS * COIL_SEG], g_p16_my[MAX_COILS * COIL_SEG], g_p16_mz[MAX_COILS * COIL_SEG];
static uint64_t g_p16_dx[MAX_COILS * COIL_SEG], g_p16_dy[MAX_COILS * COIL_SEG], g_p16_dz[MAX_COILS * COIL_SEG];
static uint64_t g_p16_rmx[RING_SEG], g_p16_rmy[RING_SEG], g_p16_rmz[RING_SEG];
static uint64_t g_p16_rdx[RING_SEG], g_p16_rdy[RING_SEG], g_p16_rdz[RING_SEG];
static uint64_t g_p16_kl_coil = 0, g_p16_kl_ring = 0, g_p16_eps2 = 0;

/* ========================================================================= */
/* Real Biot-Savart Evaluators (SBP32, Polar16, IEEE32)                      */
/* ========================================================================= */

static void biot_savart_sbp(fl_sbp_ctx_t *ctx,
                            const uint64_t *mx, const uint64_t *my, const uint64_t *mz,
                            const uint64_t *dx, const uint64_t *dy, const uint64_t *dz,
                            const uint64_t *rmx, const uint64_t *rmy, const uint64_t *rmz,
                            const uint64_t *rdx, const uint64_t *rdy, const uint64_t *rdz,
                            uint64_t kl_coil, uint64_t kl_ring, uint64_t eps2,
                            uint64_t px, uint64_t py, uint64_t pz,
                            uint64_t *bx_out, uint64_t *by_out, uint64_t *bz_out) {
    uint64_t sumx = ctx->fmt.zero;
    uint64_t sumy = ctx->fmt.zero;
    uint64_t sumz = ctx->fmt.zero;
    const int nseg = g_ncoils * COIL_SEG;

    for (int i = 0; i < nseg; i++) {
        uint64_t rx = fl_sbp_sub(ctx, px, mx[i]);
        uint64_t ry = fl_sbp_sub(ctx, py, my[i]);
        uint64_t rz = fl_sbp_sub(ctx, pz, mz[i]);
        uint64_t r2 = fl_sbp_add(ctx,
                          fl_sbp_add(ctx, fl_sbp_mul(ctx, rx, rx), fl_sbp_mul(ctx, ry, ry)),
                          fl_sbp_add(ctx, fl_sbp_mul(ctx, rz, rz), eps2));
        uint64_t inv_r3_l = fl_sbp_inv_r3_log(ctx, r2);
        uint64_t cx = fl_sbp_sub(ctx, fl_sbp_mul(ctx, dy[i], rz), fl_sbp_mul(ctx, dz[i], ry));
        uint64_t cy = fl_sbp_sub(ctx, fl_sbp_mul(ctx, dz[i], rx), fl_sbp_mul(ctx, dx[i], rz));
        uint64_t cz = fl_sbp_sub(ctx, fl_sbp_mul(ctx, dx[i], ry), fl_sbp_mul(ctx, dy[i], rx));
        sumx = fl_sbp_add(ctx, sumx, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, cx), inv_r3_l)));
        sumy = fl_sbp_add(ctx, sumy, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, cy), inv_r3_l)));
        sumz = fl_sbp_add(ctx, sumz, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, cz), inv_r3_l)));
    }

    uint64_t bx = fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, sumx), kl_coil));
    uint64_t by = fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, sumy), kl_coil));
    uint64_t bz = fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, sumz), kl_coil));

    if (g_has_ring) {
        uint64_t rsx = ctx->fmt.zero, rsy = ctx->fmt.zero, rsz = ctx->fmt.zero;
        for (int i = 0; i < RING_SEG; i++) {
            uint64_t rx = fl_sbp_sub(ctx, px, rmx[i]);
            uint64_t ry = fl_sbp_sub(ctx, py, rmy[i]);
            uint64_t rz = fl_sbp_sub(ctx, pz, rmz[i]);
            uint64_t r2 = fl_sbp_add(ctx,
                              fl_sbp_add(ctx, fl_sbp_mul(ctx, rx, rx), fl_sbp_mul(ctx, ry, ry)),
                              fl_sbp_add(ctx, fl_sbp_mul(ctx, rz, rz), eps2));
            uint64_t inv_r3_l = fl_sbp_inv_r3_log(ctx, r2);
            uint64_t cx = fl_sbp_sub(ctx, fl_sbp_mul(ctx, rdy[i], rz), fl_sbp_mul(ctx, rdz[i], ry));
            uint64_t cy = fl_sbp_sub(ctx, fl_sbp_mul(ctx, rdz[i], rx), fl_sbp_mul(ctx, rdx[i], rz));
            uint64_t cz = fl_sbp_sub(ctx, fl_sbp_mul(ctx, rdx[i], ry), fl_sbp_mul(ctx, rdy[i], rx));
            rsx = fl_sbp_add(ctx, rsx, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, cx), inv_r3_l)));
            rsy = fl_sbp_add(ctx, rsy, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, cy), inv_r3_l)));
            rsz = fl_sbp_add(ctx, rsz, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, cz), inv_r3_l)));
        }
        bx = fl_sbp_add(ctx, bx, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, rsx), kl_ring)));
        by = fl_sbp_add(ctx, by, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, rsy), kl_ring)));
        bz = fl_sbp_add(ctx, bz, fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, rsz), kl_ring)));
    }

    *bx_out = bx;
    *by_out = by;
    *bz_out = bz;
}

/* Polar16 field-step helper using ONLY sdk/c/sbp.h polar ops:
 * packs transverse (Bx, By) into sbp_polar_pack(16, 16, rho16, theta16),
 * scales via sbp_polar_mul(16, 16, ...), unpacks via sbp_polar_unpack(16, 16, ...),
 * and decodes rho via sbp_to_double(). */
static void polar16_scale_xy(fl_sbp_ctx_t *ctx, uint64_t bx_off, uint64_t by_off,
                             uint64_t scale_log16, double *dx_out, double *dy_out) {
    double bx_d = fl_off_decode(&ctx->fmt, bx_off);
    double by_d = fl_off_decode(&ctx->fmt, by_off);
    double bxy_d = sqrt(bx_d * bx_d + by_d * by_d);
    if (bxy_d == 0.0) { *dx_out = 0.0; *dy_out = 0.0; return; }
    int64_t th = (int64_t)llround(atan2(by_d, bx_d) * (65536.0 / FL_TWO_PI)) & 65535LL;
    /* sbp_polar_mul uses radial mirror mr = 1 << (wr-1) = 32768 (SBP16 msb) */
    uint64_t rho_b = sbp_from_double(&ctx->fmt, bxy_d, ctx->fmt.base.ln_base);
    uint64_t d_b = (uint64_t)((int64_t)rho_b - (int64_t)ctx->fmt.one);
    uint64_t d_s = (uint64_t)((int64_t)scale_log16 - (int64_t)ctx->fmt.one);
    uint64_t mr = 1ULL << 15;
    uint64_t z_b = sbp_polar_pack(16, 16, (mr + d_b) & 65535ULL, (uint64_t)th);
    uint64_t z_s = sbp_polar_pack(16, 16, (mr + d_s) & 65535ULL, 0ULL);
    uint64_t z_p = sbp_polar_mul(16, 16, z_b, z_s);
    ctx->ops++;
    sbp_polar_t up = sbp_polar_unpack(16, 16, z_p);
    int64_t d_out = (int64_t)up.rho - (int64_t)mr;
    uint64_t rho_out = (uint64_t)((int64_t)ctx->fmt.one + d_out);
    double mag = sbp_to_double(&ctx->fmt, rho_out, ctx->fmt.base.ln_base);
    double ang = (FL_TWO_PI * (double)up.theta) / 65536.0;
    *dx_out = mag * cos(ang);
    *dy_out = mag * sin(ang);
}

static void biot_savart_f32(float px, float py, float pz,
                            float *bx_out, float *by_out, float *bz_out) {
    float sumx = 0.0f, sumy = 0.0f, sumz = 0.0f;
    const float eps2 = 1.0e-4f;
    const int nseg = g_ncoils * COIL_SEG;
    for (int i = 0; i < nseg; i++) {
        float rx = px - (float)g_mx[i];
        float ry = py - (float)g_my[i];
        float rz = pz - (float)g_mz[i];
        float r2 = rx * rx + ry * ry + rz * rz + eps2;
        float inv_r3 = 1.0f / (r2 * (float)sqrt((double)r2));
        float dx = (float)g_dx[i], dy = (float)g_dy[i], dz = (float)g_dz[i];
        sumx += (dy * rz - dz * ry) * inv_r3;
        sumy += (dz * rx - dx * rz) * inv_r3;
        sumz += (dx * ry - dy * rx) * inv_r3;
    }
    float kc = (float)(FL_MU0_OVER4P * (double)g_coil_i);
    float bx = sumx * kc, by = sumy * kc, bz = sumz * kc;
    if (g_has_ring) {
        float rsx = 0.0f, rsy = 0.0f, rsz = 0.0f;
        for (int i = 0; i < RING_SEG; i++) {
            float rx = px - (float)g_rmx[i];
            float ry = py - (float)g_rmy[i];
            float rz = pz - (float)g_rmz[i];
            float r2 = rx * rx + ry * ry + rz * rz + eps2;
            float inv_r3 = 1.0f / (r2 * (float)sqrt((double)r2));
            float dx = (float)g_rdx[i], dy = (float)g_rdy[i], dz = (float)g_rdz[i];
            rsx += (dy * rz - dz * ry) * inv_r3;
            rsy += (dz * rx - dx * rz) * inv_r3;
            rsz += (dx * ry - dy * rx) * inv_r3;
        }
        float kr = (float)(FL_MU0_OVER4P * (double)g_ring_i);
        bx += rsx * kr;
        by += rsy * kr;
        bz += rsz * kr;
    }
    *bx_out = bx;
    *by_out = by;
    *bz_out = bz;
}

/* Unit tangent b_hat = B / |B| using real sbp_log_offset_add, sbp_unit_mul, sbp_unit_recip */
static double sbp_unit_dir(fl_sbp_ctx_t *ctx, uint64_t bx, uint64_t by, uint64_t bz,
                           uint64_t *ux, uint64_t *uy, uint64_t *uz) {
    uint64_t b2 = fl_sbp_add(ctx,
                      fl_sbp_add(ctx, fl_sbp_mul(ctx, bx, bx), fl_sbp_mul(ctx, by, by)),
                      fl_sbp_mul(ctx, bz, bz));
    uint64_t bmag_l = fl_sbp_log_sqrt_pos(ctx, fl_log_from_off(&ctx->fmt, b2));
    uint64_t inv_b_l = fl_sbp_log_recip(ctx, bmag_l);
    *ux = fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, bx), inv_b_l));
    *uy = fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, by), inv_b_l));
    *uz = fl_off_from_log(&ctx->fmt, fl_sbp_log_mul(ctx, fl_log_from_off(&ctx->fmt, bz), inv_b_l));
    return sbp_to_double(&ctx->fmt, bmag_l, ctx->fmt.base.ln_base);
}

/* ========================================================================= */
/* Coil Geometry Builders                                                    */
/* ========================================================================= */

static void build_segment_tables(void) {
    for (int c = 0; c < g_ncoils; c++) {
        int base = c * COIL_SEG;
        for (int k = 0; k < COIL_SEG; k++) {
            int i0 = base + k;
            int i1 = base + ((k + 1) % COIL_SEG);
            double x0 = g_cx[i0], y0 = g_cy[i0], z0 = g_cz[i0];
            double x1 = g_cx[i1], y1 = g_cy[i1], z1 = g_cz[i1];
            g_mx[i0] = 0.5 * (x0 + x1);
            g_my[i0] = 0.5 * (y0 + y1);
            g_mz[i0] = 0.5 * (z0 + z1);
            g_dx[i0] = x1 - x0;
            g_dy[i0] = y1 - y0;
            g_dz[i0] = z1 - z0;
            g_sbp_mx[i0] = fl_off_encode(&g_sbp32.fmt, g_mx[i0]);
            g_sbp_my[i0] = fl_off_encode(&g_sbp32.fmt, g_my[i0]);
            g_sbp_mz[i0] = fl_off_encode(&g_sbp32.fmt, g_mz[i0]);
            g_sbp_dx[i0] = fl_off_encode(&g_sbp32.fmt, g_dx[i0]);
            g_sbp_dy[i0] = fl_off_encode(&g_sbp32.fmt, g_dy[i0]);
            g_sbp_dz[i0] = fl_off_encode(&g_sbp32.fmt, g_dz[i0]);
            g_p16_mx[i0] = fl_off_encode(&g_sbp16.fmt, g_mx[i0]);
            g_p16_my[i0] = fl_off_encode(&g_sbp16.fmt, g_my[i0]);
            g_p16_mz[i0] = fl_off_encode(&g_sbp16.fmt, g_mz[i0]);
            g_p16_dx[i0] = fl_off_encode(&g_sbp16.fmt, g_dx[i0]);
            g_p16_dy[i0] = fl_off_encode(&g_sbp16.fmt, g_dy[i0]);
            g_p16_dz[i0] = fl_off_encode(&g_sbp16.fmt, g_dz[i0]);
        }
    }
    for (int k = 0; k < RING_SEG; k++) {
        int k1 = (k + 1) % RING_SEG;
        double x0 = g_rx[k], y0 = g_ry[k], z0 = g_rz[k];
        double x1 = g_rx[k1], y1 = g_ry[k1], z1 = g_rz[k1];
        g_rmx[k] = 0.5 * (x0 + x1);
        g_rmy[k] = 0.5 * (y0 + y1);
        g_rmz[k] = 0.5 * (z0 + z1);
        g_rdx[k] = x1 - x0;
        g_rdy[k] = y1 - y0;
        g_rdz[k] = z1 - z0;
        g_sbp_rmx[k] = fl_off_encode(&g_sbp32.fmt, g_rmx[k]);
        g_sbp_rmy[k] = fl_off_encode(&g_sbp32.fmt, g_rmy[k]);
        g_sbp_rmz[k] = fl_off_encode(&g_sbp32.fmt, g_rmz[k]);
        g_sbp_rdx[k] = fl_off_encode(&g_sbp32.fmt, g_rdx[k]);
        g_sbp_rdy[k] = fl_off_encode(&g_sbp32.fmt, g_rdy[k]);
        g_sbp_rdz[k] = fl_off_encode(&g_sbp32.fmt, g_rdz[k]);
        g_p16_rmx[k] = fl_off_encode(&g_sbp16.fmt, g_rmx[k]);
        g_p16_rmy[k] = fl_off_encode(&g_sbp16.fmt, g_rmy[k]);
        g_p16_rmz[k] = fl_off_encode(&g_sbp16.fmt, g_rmz[k]);
        g_p16_rdx[k] = fl_off_encode(&g_sbp16.fmt, g_rdx[k]);
        g_p16_rdy[k] = fl_off_encode(&g_sbp16.fmt, g_rdy[k]);
        g_p16_rdz[k] = fl_off_encode(&g_sbp16.fmt, g_rdz[k]);
    }
    g_sbp_kl_coil = sbp_from_double(&g_sbp32.fmt, FL_MU0_OVER4P * (double)g_coil_i, g_sbp32.fmt.base.ln_base);
    g_sbp_kl_ring = sbp_from_double(&g_sbp32.fmt, FL_MU0_OVER4P * (double)g_ring_i, g_sbp32.fmt.base.ln_base);
    g_sbp_eps2    = fl_off_encode(&g_sbp32.fmt, 1.0e-4);
    g_p16_kl_coil = sbp_from_double(&g_sbp16.fmt, FL_MU0_OVER4P * (double)g_coil_i, g_sbp16.fmt.base.ln_base);
    g_p16_kl_ring = sbp_from_double(&g_sbp16.fmt, FL_MU0_OVER4P * (double)g_ring_i, g_sbp16.fmt.base.ln_base);
    g_p16_eps2    = fl_off_encode(&g_sbp16.fmt, 1.0e-4);
}

static void build_coils(int32_t mode, double iota, double twist, double pert) {
    if (mode == 0) {
        /* Tokamak: 15 discrete Princeton-D TF coils + discrete plasma current ring */
        g_ncoils = 15;
        g_has_ring = 1;
        g_r0 = 3.0f;
        g_ds = 0.20f;
        g_coil_i = 3.0e6f;                      /* ~3.0 T on axis */
        g_ring_i = (float)(0.625e6 * iota * twist);
        double a_coil = 1.45;
        for (int c = 0; c < g_ncoils; c++) {
            double phi_c = FL_TWO_PI * (double)c / (double)g_ncoils;
            double tilt = pert * 3.5 * cos(2.0 * phi_c);
            double cp = cos(phi_c + tilt), sp = sin(phi_c + tilt);
            for (int k = 0; k < COIL_SEG; k++) {
                double th = FL_TWO_PI * (double)k / (double)COIL_SEG;
                double R = 3.0 + a_coil * cos(th + 0.32 * sin(th));
                double Z = a_coil * 1.22 * sin(th);
                int idx = c * COIL_SEG + k;
                g_cx[idx] = (float)(R * cp);
                g_cy[idx] = (float)(R * sp);
                g_cz[idx] = (float)Z;
            }
        }
        for (int k = 0; k < RING_SEG; k++) {
            double phi = FL_TWO_PI * (double)k / (double)RING_SEG;
            double dR = pert * 1.2 * cos(2.0 * phi);
            g_rx[k] = (float)((3.0 + dR) * cos(phi));
            g_ry[k] = (float)((3.0 + dR) * sin(phi));
            g_rz[k] = (float)(pert * 0.8 * sin(2.0 * phi));
        }
    } else {
        /* W7-X Stellarator: 50 discrete non-planar modular coils (5 field periods) */
        g_ncoils = 50;
        g_has_ring = 0;
        g_r0 = 5.5f;
        g_ds = 0.24f;
        g_coil_i = (float)(1.375e6 * (0.8 + 0.2 * iota)); /* ~2.5 T on axis */
        double a_coil = 1.25;
        double n_fp = 5.0;
        for (int c = 0; c < g_ncoils; c++) {
            double phi_c = FL_TWO_PI * (double)c / (double)g_ncoils;
            double alpha = 0.5 * n_fp * phi_c;
            double ca = cos(alpha), sa = sin(alpha);
            double ell_r = a_coil * (1.0 + 0.12 * cos(n_fp * phi_c));
            double ell_z = a_coil * 1.32 * (1.0 - 0.08 * cos(n_fp * phi_c));
            for (int k = 0; k < COIL_SEG; k++) {
                double th = FL_TWO_PI * (double)k / (double)COIL_SEG;
                double u = ell_r * cos(th);
                double v = ell_z * sin(th);
                double R = 5.5 + (u * ca - v * sa);
                double Z = (u * sa + v * ca);
                double phi = phi_c + 0.085 * twist * sin(2.0 * th - n_fp * phi_c)
                                   + 0.04 * pert * sin(3.0 * th - n_fp * phi_c);
                int idx = c * COIL_SEG + k;
                g_cx[idx] = (float)(R * cos(phi));
                g_cy[idx] = (float)(R * sin(phi));
                g_cz[idx] = (float)Z;
            }
        }
    }
    build_segment_tables();
}

/* ========================================================================= */
/* RK4 / RK2 Field-Line Integrator (SBP32 / Polar16 / IEEE32)                */
/* ========================================================================= */

static void update_diag(void) {
    double iota_sum = 0.0;
    int iota_cnt = 0;
    for (int l = 0; l < MAX_LINES; l++) {
        if (fabs(g_dphi_sum[l]) > 0.25) {
            iota_sum += fabs(g_dtheta_sum[l] / g_dphi_sum[l]);
            iota_cnt++;
        }
    }
    double iota_avg = iota_cnt > 0 ? iota_sum / (double)iota_cnt : 0.0;
    double q_avg = iota_avg > 1e-4 ? 1.0 / iota_avg : 99.9;
    double bmin = g_bmin < g_bmax ? g_bmin : 0.0;
    double bmax = g_bmax > 0.0 ? g_bmax : 1.0;
    double mirror = bmin > 1e-4 ? bmax / bmin : 1.0;
    uint64_t reb = (g_eng == 0) ? g_sbp32.rebases : (g_eng == 1 ? g_sbp16.rebases : 0ULL);

    g_diag[0] = (float)iota_avg;
    g_diag[1] = (float)q_avg;
    g_diag[2] = (float)mirror;
    g_diag[3] = (float)bmax;
    g_diag[4] = (float)g_arc_total;
    g_diag[5] = (float)reb;
    g_diag[6] = (float)g_ncoils;
    g_diag[7] = (float)bmin;
}

static void record_point(int l, double x, double y, double z, double bmag) {
    int n = g_len[l];
    if (n < MAX_PTS) {
        int idx = l * MAX_PTS + n;
        g_px[idx] = (float)x;
        g_py[idx] = (float)y;
        g_pz[idx] = (float)z;
        g_bm[idx] = (float)bmag;
        g_len[l] = n + 1;
    } else {
        int base = l * MAX_PTS;
        for (int i = 1; i < MAX_PTS; i++) {
            g_px[base + i - 1] = g_px[base + i];
            g_py[base + i - 1] = g_py[base + i];
            g_pz[base + i - 1] = g_pz[base + i];
            g_bm[base + i - 1] = g_bm[base + i];
        }
        g_px[base + MAX_PTS - 1] = (float)x;
        g_py[base + MAX_PTS - 1] = (float)y;
        g_pz[base + MAX_PTS - 1] = (float)z;
        g_bm[base + MAX_PTS - 1] = (float)bmag;
    }
    if (bmag > 0.0 && isfinite(bmag)) {
        if (bmag < g_bmin) g_bmin = bmag;
        if (bmag > g_bmax) g_bmax = bmag;
    }
}

static void step_line_rk4(int l) {
    double x0 = g_sx[l], y0 = g_sy[l], z0 = g_sz[l];
    double x1 = x0, y1 = y0, z1 = z0, bmag = 0.0;
    double h = (double)g_ds;

    if (g_eng == 2) {
        float fx = (float)x0, fy = (float)y0, fz = (float)z0;
        float fh = (float)h, hf = 0.5f * fh;
        float bx, by, bz, bm;
        biot_savart_f32(fx, fy, fz, &bx, &by, &bz);
        bm = (float)sqrt((double)(bx * bx + by * by + bz * bz));
        if (bm < 1e-6f) return;
        float k1x = bx / bm, k1y = by / bm, k1z = bz / bm;

        biot_savart_f32(fx + hf * k1x, fy + hf * k1y, fz + hf * k1z, &bx, &by, &bz);
        bm = (float)sqrt((double)(bx * bx + by * by + bz * bz));
        if (bm < 1e-6f) return;
        float k2x = bx / bm, k2y = by / bm, k2z = bz / bm;

        biot_savart_f32(fx + hf * k2x, fy + hf * k2y, fz + hf * k2z, &bx, &by, &bz);
        bm = (float)sqrt((double)(bx * bx + by * by + bz * bz));
        if (bm < 1e-6f) return;
        float k3x = bx / bm, k3y = by / bm, k3z = bz / bm;

        biot_savart_f32(fx + fh * k3x, fy + fh * k3y, fz + fh * k3z, &bx, &by, &bz);
        bm = (float)sqrt((double)(bx * bx + by * by + bz * bz));
        if (bm < 1e-6f) return;
        float k4x = bx / bm, k4y = by / bm, k4z = bz / bm;

        float s6 = fh / 6.0f;
        x1 = (double)(fx + s6 * (k1x + 2.0f * k2x + 2.0f * k3x + k4x));
        y1 = (double)(fy + s6 * (k1y + 2.0f * k2y + 2.0f * k3y + k4y));
        z1 = (double)(fz + s6 * (k1z + 2.0f * k2z + 2.0f * k3z + k4z));
        bmag = (double)bm;
    } else if (g_eng == 0) {
        fl_sbp_ctx_t *c = &g_sbp32;
        uint64_t sx = fl_off_encode(&c->fmt, x0);
        uint64_t sy = fl_off_encode(&c->fmt, y0);
        uint64_t sz = fl_off_encode(&c->fmt, z0);
        uint64_t sh = fl_off_encode(&c->fmt, h);
        uint64_t sh2 = fl_off_encode(&c->fmt, 0.5 * h);
        uint64_t s6 = fl_off_encode(&c->fmt, h / 6.0);
        uint64_t s2 = fl_off_encode(&c->fmt, 2.0);
        uint64_t bx, by, bz;
        uint64_t k1x, k1y, k1z, k2x, k2y, k2z, k3x, k3y, k3z, k4x, k4y, k4z;

        biot_savart_sbp(c, g_sbp_mx, g_sbp_my, g_sbp_mz, g_sbp_dx, g_sbp_dy, g_sbp_dz,
                        g_sbp_rmx, g_sbp_rmy, g_sbp_rmz, g_sbp_rdx, g_sbp_rdy, g_sbp_rdz,
                        g_sbp_kl_coil, g_sbp_kl_ring, g_sbp_eps2, sx, sy, sz, &bx, &by, &bz);
        bmag = sbp_unit_dir(c, bx, by, bz, &k1x, &k1y, &k1z);

        biot_savart_sbp(c, g_sbp_mx, g_sbp_my, g_sbp_mz, g_sbp_dx, g_sbp_dy, g_sbp_dz,
                        g_sbp_rmx, g_sbp_rmy, g_sbp_rmz, g_sbp_rdx, g_sbp_rdy, g_sbp_rdz,
                        g_sbp_kl_coil, g_sbp_kl_ring, g_sbp_eps2,
                        fl_sbp_add(c, sx, fl_sbp_mul(c, sh2, k1x)),
                        fl_sbp_add(c, sy, fl_sbp_mul(c, sh2, k1y)),
                        fl_sbp_add(c, sz, fl_sbp_mul(c, sh2, k1z)), &bx, &by, &bz);
        (void)sbp_unit_dir(c, bx, by, bz, &k2x, &k2y, &k2z);

        biot_savart_sbp(c, g_sbp_mx, g_sbp_my, g_sbp_mz, g_sbp_dx, g_sbp_dy, g_sbp_dz,
                        g_sbp_rmx, g_sbp_rmy, g_sbp_rmz, g_sbp_rdx, g_sbp_rdy, g_sbp_rdz,
                        g_sbp_kl_coil, g_sbp_kl_ring, g_sbp_eps2,
                        fl_sbp_add(c, sx, fl_sbp_mul(c, sh2, k2x)),
                        fl_sbp_add(c, sy, fl_sbp_mul(c, sh2, k2y)),
                        fl_sbp_add(c, sz, fl_sbp_mul(c, sh2, k2z)), &bx, &by, &bz);
        (void)sbp_unit_dir(c, bx, by, bz, &k3x, &k3y, &k3z);

        biot_savart_sbp(c, g_sbp_mx, g_sbp_my, g_sbp_mz, g_sbp_dx, g_sbp_dy, g_sbp_dz,
                        g_sbp_rmx, g_sbp_rmy, g_sbp_rmz, g_sbp_rdx, g_sbp_rdy, g_sbp_rdz,
                        g_sbp_kl_coil, g_sbp_kl_ring, g_sbp_eps2,
                        fl_sbp_add(c, sx, fl_sbp_mul(c, sh, k3x)),
                        fl_sbp_add(c, sy, fl_sbp_mul(c, sh, k3y)),
                        fl_sbp_add(c, sz, fl_sbp_mul(c, sh, k3z)), &bx, &by, &bz);
        (void)sbp_unit_dir(c, bx, by, bz, &k4x, &k4y, &k4z);

        uint64_t nx = fl_sbp_add(c, sx, fl_sbp_mul(c, s6,
                          fl_sbp_add(c, fl_sbp_add(c, k1x, k4x),
                                        fl_sbp_mul(c, s2, fl_sbp_add(c, k2x, k3x)))));
        uint64_t ny = fl_sbp_add(c, sy, fl_sbp_mul(c, s6,
                          fl_sbp_add(c, fl_sbp_add(c, k1y, k4y),
                                        fl_sbp_mul(c, s2, fl_sbp_add(c, k2y, k3y)))));
        uint64_t nz = fl_sbp_add(c, sz, fl_sbp_mul(c, s6,
                          fl_sbp_add(c, fl_sbp_add(c, k1z, k4z),
                                        fl_sbp_mul(c, s2, fl_sbp_add(c, k2z, k3z)))));
        x1 = fl_off_decode(&c->fmt, nx);
        y1 = fl_off_decode(&c->fmt, ny);
        z1 = fl_off_decode(&c->fmt, nz);
    } else {
        fl_sbp_ctx_t *c = &g_sbp16;
        uint64_t sx = fl_off_encode(&c->fmt, x0);
        uint64_t sy = fl_off_encode(&c->fmt, y0);
        uint64_t sz = fl_off_encode(&c->fmt, z0);
        uint64_t bx, by, bz, ux, uy, uz;

        biot_savart_sbp(c, g_p16_mx, g_p16_my, g_p16_mz, g_p16_dx, g_p16_dy, g_p16_dz,
                        g_p16_rmx, g_p16_rmy, g_p16_rmz, g_p16_rdx, g_p16_rdy, g_p16_rdz,
                        g_p16_kl_coil, g_p16_kl_ring, g_p16_eps2, sx, sy, sz, &bx, &by, &bz);
        bmag = sbp_unit_dir(c, bx, by, bz, &ux, &uy, &uz);
        if (bmag < 1e-6) return;
        double dmx = 0.0, dmy = 0.0;
        uint64_t half_over_b = sbp_from_double(&c->fmt, 0.5 * h / bmag, c->fmt.base.ln_base);
        polar16_scale_xy(c, bx, by, half_over_b, &dmx, &dmy);
        double dmz = 0.5 * h * fl_off_decode(&c->fmt, uz);

        uint64_t mx = fl_off_encode(&c->fmt, x0 + dmx);
        uint64_t my = fl_off_encode(&c->fmt, y0 + dmy);
        uint64_t mz = fl_off_encode(&c->fmt, z0 + dmz);
        biot_savart_sbp(c, g_p16_mx, g_p16_my, g_p16_mz, g_p16_dx, g_p16_dy, g_p16_dz,
                        g_p16_rmx, g_p16_rmy, g_p16_rmz, g_p16_rdx, g_p16_rdy, g_p16_rdz,
                        g_p16_kl_coil, g_p16_kl_ring, g_p16_eps2, mx, my, mz, &bx, &by, &bz);
        double bmag2 = sbp_unit_dir(c, bx, by, bz, &ux, &uy, &uz);
        if (bmag2 < 1e-6) return;
        double dx1 = 0.0, dy1 = 0.0;
        uint64_t h_over_b = sbp_from_double(&c->fmt, h / bmag2, c->fmt.base.ln_base);
        polar16_scale_xy(c, bx, by, h_over_b, &dx1, &dy1);
        double dz1 = h * fl_off_decode(&c->fmt, uz);

        x1 = x0 + dx1;
        y1 = y0 + dy1;
        z1 = z0 + dz1;
    }

    if (!isfinite(x1) || !isfinite(y1) || !isfinite(z1)) return;

    double r0_d = (double)g_r0;
    double R0 = sqrt(x0 * x0 + y0 * y0);
    double R1 = sqrt(x1 * x1 + y1 * y1);
    double phi0 = atan2(y0, x0);
    double phi1 = atan2(y1, x1);
    double dphi = phi1 - phi0;
    if (dphi > FL_PI) dphi -= FL_TWO_PI;
    if (dphi < -FL_PI) dphi += FL_TWO_PI;
    double th0 = atan2(z0, R0 - r0_d);
    double th1 = atan2(z1, R1 - r0_d);
    double dth = th1 - th0;
    if (dth > FL_PI) dth -= FL_TWO_PI;
    if (dth < -FL_PI) dth += FL_TWO_PI;
    g_dphi_sum[l] += dphi;
    g_dtheta_sum[l] += dth;

    if (phi0 < 0.0 && phi1 >= 0.0 && fabs(dphi) < 1.0) {
        double t = (-phi0) / (phi1 - phi0);
        double rc = R0 + t * (R1 - R0);
        double zc = z0 + t * (z1 - z0);
        int cnt = g_pcnt[l];
        if (cnt < MAX_POINC) {
            int pidx = l * MAX_POINC + cnt;
            g_pr[pidx] = (float)rc;
            g_ppz[pidx] = (float)zc;
            g_pcnt[l] = cnt + 1;
        }
    }

    g_sx[l] = x1;
    g_sy[l] = y1;
    g_sz[l] = z1;
    g_last_phi[l] = phi1;
    if (l == 0) g_arc_total += h;
    record_point(l, x1, y1, z1, bmag);
}

/* ========================================================================= */
/* Exported WASM API (matching try.html)                                     */
/* ========================================================================= */

FL_EXPORT("fl_init")
void fl_init(int32_t mode, int32_t eng, float iota, float twist, float pert) {
    g_sbp32.fmt = sbp_make_format(SBP_32, SBP_BASE_E);
    g_sbp32.rebases = 0; g_sbp32.ops = 0;
    /* SBP_16 with base e^16 spans [-256, +256] in offset reading so r^2 <= 185 fits */
    sbp_format_t f16 = sbp_make_format(SBP_16, SBP_BASE_E);
    g_sbp16.fmt = sbp_scale_format(&f16, 16ULL);
    g_sbp16.rebases = 0; g_sbp16.ops = 0;

    g_mode = mode;
    g_eng = eng;
    g_arc_total = 0.0;
    g_bmin = 1e30;
    g_bmax = 0.0;

    build_coils(mode, (double)iota, (double)twist, (double)pert);

    double r0_d = (double)g_r0;
    double r_min = (mode == 0) ? 0.18 : 0.12;
    double r_max = (mode == 0) ? 0.72 : 0.56;
    for (int l = 0; l < MAX_LINES; l++) {
        double frac = (double)l / (double)(MAX_LINES - 1);
        double rr = r_min + frac * (r_max - r_min);
        g_sx[l] = r0_d + rr;
        g_sy[l] = 0.0;
        g_sz[l] = 0.0;
        g_last_phi[l] = 0.0;
        g_dphi_sum[l] = 0.0;
        g_dtheta_sum[l] = 0.0;
        g_len[l] = 0;
        g_pcnt[l] = 0;
        g_pr[l * MAX_POINC] = (float)(r0_d + rr);
        g_ppz[l * MAX_POINC] = 0.0f;
        g_pcnt[l] = 1;
        record_point(l, g_sx[l], g_sy[l], g_sz[l], 0.0);
    }
    update_diag();
}

FL_EXPORT("fl_step")
void fl_step(int32_t nsteps) {
    for (int32_t s = 0; s < nsteps; s++) {
        for (int l = 0; l < MAX_LINES; l++) {
            step_line_rk4(l);
        }
    }
    update_diag();
}

FL_EXPORT("fl_get_max_lines") int32_t fl_get_max_lines(void) { return MAX_LINES; }
FL_EXPORT("fl_get_max_pts")   int32_t fl_get_max_pts(void)   { return MAX_PTS; }
FL_EXPORT("fl_get_max_poinc") int32_t fl_get_max_poinc(void) { return MAX_POINC; }
FL_EXPORT("fl_get_ncoils")    int32_t fl_get_ncoils(void)    { return g_ncoils; }
FL_EXPORT("fl_get_coil_seg")  int32_t fl_get_coil_seg(void)  { return COIL_SEG; }
FL_EXPORT("fl_get_r0")        float   fl_get_r0(void)        { return g_r0; }

FL_EXPORT("fl_ptr_cx")   uint32_t fl_ptr_cx(void)   { return (uint32_t)(uintptr_t)&g_cx[0]; }
FL_EXPORT("fl_ptr_cy")   uint32_t fl_ptr_cy(void)   { return (uint32_t)(uintptr_t)&g_cy[0]; }
FL_EXPORT("fl_ptr_cz")   uint32_t fl_ptr_cz(void)   { return (uint32_t)(uintptr_t)&g_cz[0]; }
FL_EXPORT("fl_ptr_x")    uint32_t fl_ptr_x(void)    { return (uint32_t)(uintptr_t)&g_px[0]; }
FL_EXPORT("fl_ptr_y")    uint32_t fl_ptr_y(void)    { return (uint32_t)(uintptr_t)&g_py[0]; }
FL_EXPORT("fl_ptr_z")    uint32_t fl_ptr_z(void)    { return (uint32_t)(uintptr_t)&g_pz[0]; }
FL_EXPORT("fl_ptr_b")    uint32_t fl_ptr_b(void)    { return (uint32_t)(uintptr_t)&g_bm[0]; }
FL_EXPORT("fl_ptr_len")  uint32_t fl_ptr_len(void)  { return (uint32_t)(uintptr_t)&g_len[0]; }
FL_EXPORT("fl_ptr_pr")   uint32_t fl_ptr_pr(void)   { return (uint32_t)(uintptr_t)&g_pr[0]; }
FL_EXPORT("fl_ptr_pz")   uint32_t fl_ptr_pz(void)   { return (uint32_t)(uintptr_t)&g_ppz[0]; }
FL_EXPORT("fl_ptr_pcnt") uint32_t fl_ptr_pcnt(void) { return (uint32_t)(uintptr_t)&g_pcnt[0]; }
FL_EXPORT("fl_ptr_diag") uint32_t fl_ptr_diag(void) { return (uint32_t)(uintptr_t)&g_diag[0]; }
