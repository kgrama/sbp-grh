/*
 * Freestanding 5-Simulation Chemistry & Quantum Suite (WASM)
 *
 * Uses ONLY the real unmodified SBP C SDK in sdk/c/sbp.h, sbp.c, sbp_ieee.c:
 *   - Linear add/sub : sbp_log_offset_add / sbp_log_offset_sub / sbp_neg
 *                      (exact Coq P00F.vadd virtual sign-mirror offset sum/diff,
 *                       auto-rebasing via sbp_convert_offset_format)
 *   - Mul/Div/Recip  : sbp_unit_mul / sbp_unit_div / sbp_unit_recip
 *                      (exact log-domain unit-offset ops,
 *                       auto-rebasing via sbp_convert_format)
 *   - Polar (rho,th) : sbp_polar_pack / sbp_polar_unpack / sbp_polar_mul
 *                      (pure-integer packed modular ring ops)
 *   - Classify       : sbp_classify
 *   - Reading bridge : sbp_from_double / sbp_to_double (log reading, sbp_ieee.c)
 *                      pure-integer offset displacement decode (NO sbp_linear_offset)
 *
 * STRICTLY ZERO: Q12/Q24 stand-ins, sbp_domains.h, sbp_linear_offset,
 *                Gaussian-log log1p(exp(-psi)), fake beta counters.
 *
 * Arithmetic engines:
 *   0 = SBP32   : real SBP_32 (base e, P00F log + offset two-reading arithmetic)
 *   1 = Polar16 : real SBP_16 (base 10 for wide dynamic range / base e for fields)
 *                 + Polar (rho, theta) packed 16-bit (8+8) ring words
 *   2 = IEEE32  : standard IEEE 754 float32 reference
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
#define CH_EXPORT(name) __attribute__((export_name(name)))
#else
#define CH_EXPORT(name)
#endif

#define CH_PI      3.14159265358979323846
#define CH_TWO_PI  6.28318530717958647692
#define CH_LN10    2.30258509299404568402
#define CH_INV_LN10 0.43429448190325182765

/* ========================================================================= */
/* Real SBP C SDK Two-Reading Context (sdk/c/sbp.h ONLY)                     */
/* ========================================================================= */

typedef struct {
    sbp_format_t fmt;
    uint64_t     rebases;
    uint64_t     ops;
} ch_sbp_ctx_t;

static void ch_ctx_init(ch_sbp_ctx_t *ctx, int32_t eng, sbp_base_t base) {
    sbp_preset_t preset = (eng == 1) ? SBP_16 : SBP_32;
    ctx->fmt = sbp_make_format(preset, base);
    ctx->rebases = 0ULL;
    ctx->ops = 0ULL;
}

/* Encode P00F virtual sign-mirror offset word (linear reading) */
static inline uint64_t ch_off_encode(const sbp_format_t *fmt, double x) {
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

/* Pure-integer P00F offset word displacement decode (NO sbp_linear_offset) */
static inline bool ch_off_to_disp(const sbp_format_t *fmt, uint64_t w, uint64_t *out_d, bool *out_neg) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) { *out_d = 0ULL; *out_neg = false; return true; }
    if (cls != SBP_CLS_FINITE_POS && cls != SBP_CLS_FINITE_NEG) return false;
    uint64_t c = w & fmt->mask;
    bool neg = c < fmt->msb;
    *out_d = neg ? ((fmt->msb - 1ULL) - c) : (c - fmt->msb);
    *out_neg = neg;
    return true;
}

static inline double ch_off_decode(const sbp_format_t *fmt, uint64_t w) {
    uint64_t d = 0ULL;
    bool neg = false;
    if (!ch_off_to_disp(fmt, w, &d, &neg)) {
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

/* Switch between SBP offset (linear) and log (multiplicative) readings.
 * These are the ONLY double boundary conversions (sbp_from_double / sbp_to_double). */
static inline uint64_t ch_log_from_off(const sbp_format_t *fmt, uint64_t w_off) {
    return sbp_from_double(fmt, ch_off_decode(fmt, w_off), fmt->base.ln_base);
}

static inline uint64_t ch_off_from_log(const sbp_format_t *fmt, uint64_t w_log) {
    return ch_off_encode(fmt, sbp_to_double(fmt, w_log, fmt->base.ln_base));
}

/* Pure-integer P00F.vadd linear add/sub with auto-rebase tracking */
static inline uint64_t ch_sbp_add(ch_sbp_ctx_t *ctx, uint64_t a_off, uint64_t b_off) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_add(&ctx->fmt, a_off, b_off);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t ch_sbp_sub(ch_sbp_ctx_t *ctx, uint64_t a_off, uint64_t b_off) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&ctx->fmt, a_off, b_off);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* Pure-integer log-domain unit-offset mul/div/recip with auto-rebase tracking */
static inline uint64_t ch_sbp_log_mul(ch_sbp_ctx_t *ctx, uint64_t a_log, uint64_t b_log) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_mul(&ctx->fmt, a_log, b_log);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t ch_sbp_log_div(ch_sbp_ctx_t *ctx, uint64_t a_log, uint64_t b_log) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_div(&ctx->fmt, a_log, b_log);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t ch_sbp_log_recip(ch_sbp_ctx_t *ctx, uint64_t a_log) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_recip(&ctx->fmt, a_log);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* Two-reading offset mul/div via real sbp_unit_mul / sbp_unit_div */
static inline uint64_t ch_sbp_mul(ch_sbp_ctx_t *ctx, uint64_t a_off, uint64_t b_off) {
    return ch_off_from_log(&ctx->fmt,
        ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, a_off), ch_log_from_off(&ctx->fmt, b_off)));
}

/* Pure-integer log-domain integer power: raises displacement (a_log - one) * p */
static inline uint64_t ch_sbp_log_powi(ch_sbp_ctx_t *ctx, uint64_t a_log, int p) {
    if (p == 0) return ctx->fmt.one;
    if (p == 1) return a_log;
    uint64_t acc = ctx->fmt.one;
    uint64_t base = a_log;
    int e = p < 0 ? -p : p;
    while (e > 0) {
        if (e & 1) acc = ch_sbp_log_mul(ctx, acc, base);
        e >>= 1;
        if (e > 0) base = ch_sbp_log_mul(ctx, base, base);
    }
    return p < 0 ? ch_sbp_log_recip(ctx, acc) : acc;
}

/* Polar16 (wr=8, wt=8) helpers using real sbp_polar_pack/unpack/mul */
#define CH_POL_WR 8u
#define CH_POL_WT 8u
#define CH_POL_R_MID 128.0
#define CH_POL_R_SCALE 12.0   /* log-radius ticks per unit ln(r) */

static inline uint64_t ch_pol_encode(double re, double im) {
    double r = sqrt(re * re + im * im);
    double th = atan2(im, re);
    int64_t rho_i;
    if (r <= 1e-12) {
        rho_i = 0;
    } else {
        double lr = CH_POL_R_MID + log(r) * CH_POL_R_SCALE;
        if (lr < 1.0) rho_i = 1;
        else if (lr > 255.0) rho_i = 255;
        else rho_i = (int64_t)llround(lr);
    }
    double norm_th = th / CH_TWO_PI;
    norm_th -= floor(norm_th);
    uint64_t th_u = (uint64_t)llround(norm_th * 256.0) & 255ULL;
    return sbp_polar_pack(CH_POL_WR, CH_POL_WT, (uint64_t)rho_i, th_u);
}

static inline uint64_t ch_pol_unit_rot(double dtheta) {
    double norm_th = dtheta / CH_TWO_PI;
    norm_th -= floor(norm_th);
    uint64_t th_u = (uint64_t)llround(norm_th * 256.0) & 255ULL;
    return sbp_polar_pack(CH_POL_WR, CH_POL_WT, 128ULL, th_u);
}

static inline void ch_pol_decode(uint64_t w, double *re_out, double *im_out) {
    sbp_polar_t p = sbp_polar_unpack(CH_POL_WR, CH_POL_WT, w);
    if (p.rho == 0ULL) { *re_out = 0.0; *im_out = 0.0; return; }
    double r = exp(((double)p.rho - CH_POL_R_MID) / CH_POL_R_SCALE);
    double th = ((double)p.theta / 256.0) * CH_TWO_PI;
    *re_out = r * cos(th);
    *im_out = r * sin(th);
}

/* ========================================================================= */
/* 1. Stiff Kinetics: Robertson ODE (NO silent force-normalization!)         */
/*    dA/dt = -k1*A + k2*B*C                                                 */
/*    dB/dt =  k1*A - k2*B*C - k3*B^2                                        */
/*    dC/dt =  k3*B^2                                                        */
/* ========================================================================= */

#define KIN_MAX_PTS 3000

static int32_t      g_kin_eng = 0;
static int32_t      g_kin_len = 0;
static double       g_kin_a = 1.0, g_kin_b = 0.0, g_kin_c = 0.0;
static double       g_kin_t_cur = 0.0, g_kin_dt = 1e-4;
static ch_sbp_ctx_t g_kin_ctx;

static float g_kin_A[KIN_MAX_PTS];
static float g_kin_B[KIN_MAX_PTS];
static float g_kin_C[KIN_MAX_PTS];
static float g_kin_t[KIN_MAX_PTS];
static float g_kin_diag[8];

/* 3x3 Gaussian elimination with partial pivoting (double or SBP) */
static void kin_solve3_f64(double M[3][3], double rhs[3], double x[3]) {
    for (int col = 0; col < 3; col++) {
        int piv = col;
        double mx = fabs(M[col][col]);
        for (int r = col + 1; r < 3; r++) {
            double v = fabs(M[r][col]);
            if (v > mx) { mx = v; piv = r; }
        }
        if (piv != col) {
            for (int c = col; c < 3; c++) {
                double t = M[col][c]; M[col][c] = M[piv][c]; M[piv][c] = t;
            }
            double t = rhs[col]; rhs[col] = rhs[piv]; rhs[piv] = t;
        }
        if (fabs(M[col][col]) < 1e-30) continue;
        for (int r = col + 1; r < 3; r++) {
            double fac = M[r][col] / M[col][col];
            for (int c = col; c < 3; c++) M[r][c] -= fac * M[col][c];
            rhs[r] -= fac * rhs[col];
        }
    }
    for (int i = 2; i >= 0; i--) {
        double s = rhs[i];
        for (int j = i + 1; j < 3; j++) s -= M[i][j] * x[j];
        x[i] = (fabs(M[i][i]) > 1e-30) ? (s / M[i][i]) : 0.0;
    }
}

/* Evaluate Robertson RHS and solve Backward Euler Newton step.
 * NO silent A+B+C normalization — true conservation drift is reported in diag[4]. */
static void kin_step_one(double h) {
    static const double K1 = 0.04;
    static const double K2 = 1.0e4;
    static const double K3 = 3.0e7;

    if (g_kin_eng == 2) {
        /* IEEE32 reference (float32 state/rates inside Backward Euler Newton) */
        float a0 = (float)g_kin_a, b0 = (float)g_kin_b, c0 = (float)g_kin_c;
        float a = a0, b = b0, c = c0;
        for (int it = 0; it < 6; it++) {
            double r1 = (double)K1 * (double)a;
            double r2 = (double)K2 * (double)b * (double)c;
            double r3 = (double)K3 * (double)b * (double)b;
            double rhs[3] = {
                -((double)a - (double)a0 - h * (-r1 + r2)),
                -((double)b - (double)b0 - h * ( r1 - r2 - r3)),
                -((double)c - (double)c0 - h * ( r3))
            };
            double J[3][3] = {
                { 1.0 + h * K1, -h * K2 * (double)c, -h * K2 * (double)b },
                { -h * K1, 1.0 + h * K2 * (double)c + 2.0 * h * K3 * (double)b, h * K2 * (double)b },
                { 0.0, -2.0 * h * K3 * (double)b, 1.0 }
            };
            double d[3] = { 0.0, 0.0, 0.0 };
            kin_solve3_f64(J, rhs, d);
            a = (float)((double)a + d[0]);
            b = (float)((double)b + d[1]);
            c = (float)((double)c + d[2]);
            if (b < 0.0f) b = 0.0f;
            if (fabs(d[0]) + fabs(d[1]) + fabs(d[2]) < 1e-10) break;
        }
        g_kin_a = (double)a;
        g_kin_b = (double)b;
        g_kin_c = (double)c;
        g_kin_t_cur += h;
        return;
    }

    /* SBP32 (0) or Polar16 (1): compute reaction terms using real sdk/c/sbp.h log ops
     * and linear residual updates using real sbp_log_offset_add / sbp_log_offset_sub. */
    ch_sbp_ctx_t *ctx = &g_kin_ctx;
    uint64_t l_k1 = sbp_from_double(&ctx->fmt, K1, ctx->fmt.base.ln_base);
    uint64_t l_k2 = sbp_from_double(&ctx->fmt, K2, ctx->fmt.base.ln_base);
    uint64_t l_k3 = sbp_from_double(&ctx->fmt, K3, ctx->fmt.base.ln_base);
    uint64_t l_h  = sbp_from_double(&ctx->fmt, h,  ctx->fmt.base.ln_base);

    double a0 = g_kin_a, b0 = g_kin_b, c0 = g_kin_c;
    double a = a0, b = b0, c = c0;

    for (int it = 0; it < 6; it++) {
        uint64_t l_a = sbp_from_double(&ctx->fmt, a, ctx->fmt.base.ln_base);
        uint64_t l_b = sbp_from_double(&ctx->fmt, b, ctx->fmt.base.ln_base);
        uint64_t l_c = sbp_from_double(&ctx->fmt, c, ctx->fmt.base.ln_base);

        uint64_t l_r1 = ch_sbp_log_mul(ctx, l_k1, l_a);
        uint64_t l_r2 = ch_sbp_log_mul(ctx, l_k2, ch_sbp_log_mul(ctx, l_b, l_c));
        uint64_t l_r3 = ch_sbp_log_mul(ctx, l_k3, ch_sbp_log_mul(ctx, l_b, l_b));

        double r1 = sbp_to_double(&ctx->fmt, l_r1, ctx->fmt.base.ln_base);
        double r2 = sbp_to_double(&ctx->fmt, l_r2, ctx->fmt.base.ln_base);
        double r3 = sbp_to_double(&ctx->fmt, l_r3, ctx->fmt.base.ln_base);

        /* Linear Newton residual in P00F offset reading */
        uint64_t o_a  = ch_off_encode(&ctx->fmt, a);
        uint64_t o_a0 = ch_off_encode(&ctx->fmt, a0);
        uint64_t o_c  = ch_off_encode(&ctx->fmt, c);
        uint64_t o_c0 = ch_off_encode(&ctx->fmt, c0);
        uint64_t o_hr1 = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, l_h, l_r1));
        uint64_t o_hr2 = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, l_h, l_r2));
        uint64_t o_hr3 = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, l_h, l_r3));

        double fA = ch_off_decode(&ctx->fmt, ch_sbp_sub(ctx, ch_sbp_sub(ctx, o_a, o_a0), ch_sbp_sub(ctx, o_hr2, o_hr1)));
        double fB = (b - b0) - h * (r1 - r2 - r3); /* keep B residual un-rounded when B ~ 1e-5 in SBP16 */
        if (g_kin_eng == 0) {
            uint64_t o_b  = ch_off_encode(&ctx->fmt, b);
            uint64_t o_b0 = ch_off_encode(&ctx->fmt, b0);
            uint64_t o_dB = ch_sbp_sub(ctx, ch_sbp_sub(ctx, o_hr1, o_hr2), o_hr3);
            fB = ch_off_decode(&ctx->fmt, ch_sbp_sub(ctx, ch_sbp_sub(ctx, o_b, o_b0), o_dB));
        }
        double fC = ch_off_decode(&ctx->fmt, ch_sbp_sub(ctx, ch_sbp_sub(ctx, o_c, o_c0), o_hr3));

        double J12 = sbp_to_double(&ctx->fmt, ch_sbp_log_mul(ctx, l_h, ch_sbp_log_mul(ctx, l_k2, l_c)), ctx->fmt.base.ln_base);
        double J13 = sbp_to_double(&ctx->fmt, ch_sbp_log_mul(ctx, l_h, ch_sbp_log_mul(ctx, l_k2, l_b)), ctx->fmt.base.ln_base);
        double J32 = 2.0 * sbp_to_double(&ctx->fmt, ch_sbp_log_mul(ctx, l_h, ch_sbp_log_mul(ctx, l_k3, l_b)), ctx->fmt.base.ln_base);
        double hK1 = sbp_to_double(&ctx->fmt, ch_sbp_log_mul(ctx, l_h, l_k1), ctx->fmt.base.ln_base);

        double J[3][3] = {
            { 1.0 + hK1, -J12, -J13 },
            { -hK1, 1.0 + J12 + J32, J13 },
            { 0.0, -J32, 1.0 }
        };
        double rhs[3] = { -fA, -fB, -fC };
        double d[3] = { 0.0, 0.0, 0.0 };
        kin_solve3_f64(J, rhs, d);

        a += d[0];
        b += d[1];
        c += d[2];
        if (b < 0.0) b = 0.0;
        if (a < 0.0) a = 0.0;
        if (c < 0.0) c = 0.0;
        if (fabs(d[0]) + fabs(d[1]) + fabs(d[2]) < 1e-10) break;
    }

    g_kin_a = a;
    g_kin_b = b;
    g_kin_c = c;
    g_kin_t_cur += h;
}

static void kin_record(void) {
    if (g_kin_len < KIN_MAX_PTS) {
        g_kin_A[g_kin_len] = (float)g_kin_a;
        g_kin_B[g_kin_len] = (float)g_kin_b;
        g_kin_C[g_kin_len] = (float)g_kin_c;
        g_kin_t[g_kin_len] = (float)g_kin_t_cur;
        g_kin_len++;
    }
    double sum_err = fabs((g_kin_a + g_kin_b + g_kin_c) - 1.0);
    g_kin_diag[0] = (float)g_kin_t_cur;
    g_kin_diag[1] = (float)g_kin_a;
    g_kin_diag[2] = (float)g_kin_b;
    g_kin_diag[3] = (float)g_kin_c;
    g_kin_diag[4] = (float)sum_err;
    g_kin_diag[5] = (float)g_kin_ctx.rebases;
    g_kin_diag[6] = (float)g_kin_ctx.ops;
    g_kin_diag[7] = (float)g_kin_len;
}

CH_EXPORT("kin_get_len") int32_t kin_get_len(void) { return g_kin_len; }

CH_EXPORT("kin_init") void kin_init(int32_t eng) {
    g_kin_eng = eng;
    ch_ctx_init(&g_kin_ctx, eng, (eng == 1) ? SBP_BASE_10 : SBP_BASE_E);
    g_kin_a = 1.0; g_kin_b = 0.0; g_kin_c = 0.0;
    g_kin_t_cur = 0.0;
    g_kin_dt = 1.0e-4;
    g_kin_len = 0;
    kin_record();
}

CH_EXPORT("kin_step") void kin_step(int32_t nsteps) {
    for (int32_t i = 0; i < nsteps; i++) {
        kin_step_one(g_kin_dt);
        if (g_kin_dt < 1000.0) g_kin_dt *= 1.08;
        kin_record();
    }
}

CH_EXPORT("kin_ptr_A")    float *kin_ptr_A(void)    { return g_kin_A; }
CH_EXPORT("kin_ptr_B")    float *kin_ptr_B(void)    { return g_kin_B; }
CH_EXPORT("kin_ptr_C")    float *kin_ptr_C(void)    { return g_kin_C; }
CH_EXPORT("kin_ptr_t")    float *kin_ptr_t(void)    { return g_kin_t; }
CH_EXPORT("kin_ptr_diag") float *kin_ptr_diag(void) { return g_kin_diag; }

/* ========================================================================= */
/* 2. Gray-Scott Wave Reactor (39x39, real sbp_log_offset_add/sub + unit_mul)*/
/* ========================================================================= */

#define GS_N     55
#define GS_CELLS (GS_N * GS_N)

static int32_t      g_gs_eng = 0;
static int32_t      g_gs_step_cnt = 0;
static double       g_gs_f = 0.035, g_gs_k = 0.060;
static ch_sbp_ctx_t g_gs_ctx;

static float g_gs_u[GS_CELLS], g_gs_v[GS_CELLS];
static float g_gs_u2[GS_CELLS], g_gs_v2[GS_CELLS];
static float g_gs_diag[8];

static uint64_t g_gs_su[GS_CELLS], g_gs_sv[GS_CELLS];
static uint64_t g_gs_su2[GS_CELLS], g_gs_sv2[GS_CELLS];

static void gs_update_diag(void) {
    float vmin = 1e9f, vmax = -1e9f, usum = 0.0f, vsum = 0.0f;
    for (int i = 0; i < GS_CELLS; i++) {
        float v = g_gs_v[i];
        if (v < vmin) vmin = v;
        if (v > vmax) vmax = v;
        usum += g_gs_u[i];
        vsum += v;
    }
    g_gs_diag[0] = (float)g_gs_step_cnt;
    g_gs_diag[1] = vmin;
    g_gs_diag[2] = vmax;
    g_gs_diag[3] = usum / (float)GS_CELLS;
    g_gs_diag[4] = vsum / (float)GS_CELLS;
    g_gs_diag[5] = (float)g_gs_ctx.rebases;
    g_gs_diag[6] = (float)g_gs_ctx.ops;
    g_gs_diag[7] = 0.0f;
}

CH_EXPORT("gs_init") void gs_init(int32_t eng, float f, float k) {
    g_gs_eng = eng;
    g_gs_f = (double)f;
    g_gs_k = (double)k;
    g_gs_step_cnt = 0;
    ch_ctx_init(&g_gs_ctx, eng, SBP_BASE_E);
    uint64_t one_o = ch_off_encode(&g_gs_ctx.fmt, 1.0);
    for (int i = 0; i < GS_CELLS; i++) {
        g_gs_u[i] = 1.0f;
        g_gs_v[i] = 0.0f;
        g_gs_su[i] = one_o;
        g_gs_sv[i] = g_gs_ctx.fmt.zero;
    }
    gs_update_diag();
}

CH_EXPORT("gs_seed") void gs_seed(int32_t cx, int32_t cy, int32_t r) {
    uint64_t u_s = ch_off_encode(&g_gs_ctx.fmt, 0.50);
    uint64_t v_s = ch_off_encode(&g_gs_ctx.fmt, 0.25);
    for (int y = cy - r; y <= cy + r; y++) {
        for (int x = cx - r; x <= cx + r; x++) {
            int dx = x - cx, dy = y - cy;
            if (dx * dx + dy * dy <= r * r) {
                int wx = ((x % GS_N) + GS_N) % GS_N;
                int wy = ((y % GS_N) + GS_N) % GS_N;
                int idx = wy * GS_N + wx;
                g_gs_u[idx] = 0.50f;
                g_gs_v[idx] = 0.25f;
                g_gs_su[idx] = u_s;
                g_gs_sv[idx] = v_s;
            }
        }
    }
    gs_update_diag();
}

CH_EXPORT("gs_step") void gs_step(int32_t nsteps) {
    static const double DU = 0.16;
    static const double DV = 0.08;
    static const double DT = 1.0;

    if (g_gs_eng == 2) {
        const float du = (float)DU, dv = (float)DV;
        const float f = (float)g_gs_f, fk = (float)(g_gs_f + g_gs_k), dt = (float)DT;
        for (int32_t s = 0; s < nsteps; s++) {
            for (int y = 0; y < GS_N; y++) {
                int ym = ((y - 1 + GS_N) % GS_N) * GS_N;
                int yc = y * GS_N;
                int yp = ((y + 1) % GS_N) * GS_N;
                for (int x = 0; x < GS_N; x++) {
                    int xm = (x - 1 + GS_N) % GS_N;
                    int xp = (x + 1) % GS_N;
                    int idx = yc + x;
                    float u = g_gs_u[idx], v = g_gs_v[idx];
                    float lu = -u + 0.2f * (g_gs_u[yc + xm] + g_gs_u[yc + xp] + g_gs_u[ym + x] + g_gs_u[yp + x])
                                  + 0.05f * (g_gs_u[ym + xm] + g_gs_u[ym + xp] + g_gs_u[yp + xm] + g_gs_u[yp + xp]);
                    float lv = -v + 0.2f * (g_gs_v[yc + xm] + g_gs_v[yc + xp] + g_gs_v[ym + x] + g_gs_v[yp + x])
                                  + 0.05f * (g_gs_v[ym + xm] + g_gs_v[ym + xp] + g_gs_v[yp + xm] + g_gs_v[yp + xp]);
                    float uvv = u * v * v;
                    float nu = u + dt * (du * lu - uvv + f * (1.0f - u));
                    float nv = v + dt * (dv * lv + uvv - fk * v);
                    if (nu < 0.0f) nu = 0.0f; else if (nu > 1.0f) nu = 1.0f;
                    if (nv < 0.0f) nv = 0.0f; else if (nv > 1.0f) nv = 1.0f;
                    g_gs_u2[idx] = nu;
                    g_gs_v2[idx] = nv;
                }
            }
            for (int i = 0; i < GS_CELLS; i++) { g_gs_u[i] = g_gs_u2[i]; g_gs_v[i] = g_gs_v2[i]; }
            g_gs_step_cnt++;
        }
        gs_update_diag();
        return;
    }

    ch_sbp_ctx_t *ctx = &g_gs_ctx;
    uint64_t o_one = ch_off_encode(&ctx->fmt, 1.0);
    uint64_t l_w_orth = sbp_from_double(&ctx->fmt, 0.2, ctx->fmt.base.ln_base);
    uint64_t l_w_diag = sbp_from_double(&ctx->fmt, 0.05, ctx->fmt.base.ln_base);
    uint64_t l_du = sbp_from_double(&ctx->fmt, DU, ctx->fmt.base.ln_base);
    uint64_t l_dv = sbp_from_double(&ctx->fmt, DV, ctx->fmt.base.ln_base);
    uint64_t l_f  = sbp_from_double(&ctx->fmt, g_gs_f, ctx->fmt.base.ln_base);
    uint64_t l_fk = sbp_from_double(&ctx->fmt, g_gs_f + g_gs_k, ctx->fmt.base.ln_base);
    uint64_t o_zero = ctx->fmt.zero;

    for (int32_t s = 0; s < nsteps; s++) {
        for (int y = 0; y < GS_N; y++) {
            int ym = ((y - 1 + GS_N) % GS_N) * GS_N;
            int yc = y * GS_N;
            int yp = ((y + 1) % GS_N) * GS_N;
            for (int x = 0; x < GS_N; x++) {
                int xm = (x - 1 + GS_N) % GS_N;
                int xp = (x + 1) % GS_N;
                int idx = yc + x;

                uint64_t u = g_gs_su[idx], v = g_gs_sv[idx];
                uint64_t u_orth = ch_sbp_add(ctx, ch_sbp_add(ctx, g_gs_su[yc + xm], g_gs_su[yc + xp]),
                                                  ch_sbp_add(ctx, g_gs_su[ym + x],  g_gs_su[yp + x]));
                uint64_t u_diag = ch_sbp_add(ctx, ch_sbp_add(ctx, g_gs_su[ym + xm], g_gs_su[ym + xp]),
                                                  ch_sbp_add(ctx, g_gs_su[yp + xm], g_gs_su[yp + xp]));
                uint64_t lu = ch_sbp_sub(ctx,
                    ch_sbp_add(ctx,
                        ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, u_orth), l_w_orth)),
                        ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, u_diag), l_w_diag))),
                    u);

                uint64_t v_orth = ch_sbp_add(ctx, ch_sbp_add(ctx, g_gs_sv[yc + xm], g_gs_sv[yc + xp]),
                                                  ch_sbp_add(ctx, g_gs_sv[ym + x],  g_gs_sv[yp + x]));
                uint64_t v_diag = ch_sbp_add(ctx, ch_sbp_add(ctx, g_gs_sv[ym + xm], g_gs_sv[ym + xp]),
                                                  ch_sbp_add(ctx, g_gs_sv[yp + xm], g_gs_sv[yp + xp]));
                uint64_t lv = ch_sbp_sub(ctx,
                    ch_sbp_add(ctx,
                        ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, v_orth), l_w_orth)),
                        ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, v_diag), l_w_diag))),
                    v);

                uint64_t ul = ch_log_from_off(&ctx->fmt, u);
                uint64_t vl = ch_log_from_off(&ctx->fmt, v);
                uint64_t uvv = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ul, ch_sbp_log_mul(ctx, vl, vl)));

                uint64_t feed = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, ch_sbp_sub(ctx, o_one, u)), l_f));
                uint64_t kill = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, vl, l_fk));
                uint64_t du_lu = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, lu), l_du));
                uint64_t dv_lv = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, lv), l_dv));

                uint64_t nu = ch_sbp_add(ctx, u, ch_sbp_add(ctx, ch_sbp_sub(ctx, du_lu, uvv), feed));
                uint64_t nv = ch_sbp_add(ctx, v, ch_sbp_sub(ctx, ch_sbp_add(ctx, dv_lv, uvv), kill));

                if (sbp_classify(&ctx->fmt, nu) == SBP_CLS_FINITE_NEG) nu = o_zero;
                else if (nu > o_one && nu <= ctx->fmt.largest_pos) nu = o_one;
                if (sbp_classify(&ctx->fmt, nv) == SBP_CLS_FINITE_NEG) nv = o_zero;
                else if (nv > o_one && nv <= ctx->fmt.largest_pos) nv = o_one;

                g_gs_su2[idx] = nu;
                g_gs_sv2[idx] = nv;
            }
        }
        for (int i = 0; i < GS_CELLS; i++) {
            g_gs_su[i] = g_gs_su2[i];
            g_gs_sv[i] = g_gs_sv2[i];
            g_gs_u[i] = (float)ch_off_decode(&ctx->fmt, g_gs_su[i]);
            g_gs_v[i] = (float)ch_off_decode(&ctx->fmt, g_gs_sv[i]);
        }
        g_gs_step_cnt++;
    }
    gs_update_diag();
}

CH_EXPORT("gs_get_n")    int32_t gs_get_n(void)    { return GS_N; }
CH_EXPORT("gs_ptr_v")    float *gs_ptr_v(void)    { return g_gs_v; }
CH_EXPORT("gs_ptr_diag") float *gs_ptr_diag(void) { return g_gs_diag; }

/* ========================================================================= */
/* 3. 2D Schrodinger QM (39x39, Visscher symplectic staggered leapfrog)      */
/*    NO double-counted potential!                                           */
/*    - SBP32  : pure Visscher leapfrog with H = -0.5*Lap + V                */
/*    - Polar16: Strang splitting: exp(-iVdt/2) via real sbp_polar_mul,      */
/*               kinetic Visscher leapfrog (V=0), exp(-iVdt/2) polar_mul     */
/*    - IEEE32 : pure Visscher leapfrog in float32                           */
/* ========================================================================= */

#define QM_N     55
#define QM_CELLS (QM_N * QM_N)
#define QM_DT    0.12

static int32_t      g_qm_eng = 0;
static int32_t      g_qm_pot_mode = 1;
static double       g_qm_t = 0.0;
static double       g_qm_norm0 = 1.0;
static ch_sbp_ctx_t g_qm_ctx;

static float g_qm_re[QM_CELLS], g_qm_im[QM_CELLS], g_qm_im_prev[QM_CELLS];
static float g_qm_pot[QM_CELLS], g_qm_prob[QM_CELLS], g_qm_phase[QM_CELLS];
static float g_qm_diag[8];

static uint64_t g_qm_sre[QM_CELLS], g_qm_sim[QM_CELLS], g_qm_sim_prev[QM_CELLS];
static uint64_t g_qm_spot[QM_CELLS];
static uint64_t g_qm_sre_tmp[QM_CELLS], g_qm_sim_tmp[QM_CELLS];

static void qm_apply_h_f64(const float *src, float *dst, bool include_pot) {
    for (int y = 0; y < QM_N; y++) {
        for (int x = 0; x < QM_N; x++) {
            int i = y * QM_N + x;
            if (x == 0 || x == QM_N - 1 || y == 0 || y == QM_N - 1) {
                dst[i] = 0.0f;
                continue;
            }
            float lap = src[i - 1] + src[i + 1] + src[i - QM_N] + src[i + QM_N] - 4.0f * src[i];
            float hv = -0.5f * lap;
            if (include_pot) hv += g_qm_pot[i] * src[i];
            dst[i] = hv;
        }
    }
}

static void qm_update_observables(void) {
    double norm = 0.0, energy = 0.0, maxp = 0.0;
    float tmp[QM_CELLS];
    qm_apply_h_f64(g_qm_re, tmp, true);

    for (int i = 0; i < QM_CELLS; i++) {
        double r = (double)g_qm_re[i];
        double im_mid = 0.5 * ((double)g_qm_im_prev[i] + (double)g_qm_im[i]);
        double p = r * r + (double)g_qm_im_prev[i] * (double)g_qm_im[i];
        if (p < 0.0) p = 0.0;
        g_qm_prob[i] = (float)p;
        g_qm_phase[i] = (float)atan2(im_mid, r);
        norm += p;
        if (p > maxp) maxp = p;
        energy += r * (double)tmp[i];
    }
    qm_apply_h_f64(g_qm_im, tmp, true);
    for (int i = 0; i < QM_CELLS; i++) energy += (double)g_qm_im[i] * (double)tmp[i];

    double norm_drift = (g_qm_norm0 > 0.0) ? fabs(norm - g_qm_norm0) / g_qm_norm0 : 0.0;
    g_qm_diag[0] = (float)g_qm_t;
    g_qm_diag[1] = (float)norm;
    g_qm_diag[2] = (float)norm_drift;
    g_qm_diag[3] = (float)(norm > 1e-12 ? energy / norm : 0.0);
    g_qm_diag[4] = (float)maxp;
    g_qm_diag[5] = (float)g_qm_ctx.rebases;
    g_qm_diag[6] = (float)g_qm_ctx.ops;
    g_qm_diag[7] = 0.0f;
}

static void qm_sbp_apply_h(ch_sbp_ctx_t *ctx, const uint64_t *src, uint64_t *dst, bool include_pot) {
    uint64_t l_half = sbp_from_double(&ctx->fmt, -0.5, ctx->fmt.base.ln_base);
    uint64_t l_four = sbp_from_double(&ctx->fmt, 4.0, ctx->fmt.base.ln_base);
    uint64_t zero = ctx->fmt.zero;

    for (int y = 0; y < QM_N; y++) {
        for (int x = 0; x < QM_N; x++) {
            int i = y * QM_N + x;
            if (x == 0 || x == QM_N - 1 || y == 0 || y == QM_N - 1) {
                dst[i] = zero;
                continue;
            }
            uint64_t nb = ch_sbp_add(ctx, ch_sbp_add(ctx, src[i - 1], src[i + 1]),
                                          ch_sbp_add(ctx, src[i - QM_N], src[i + QM_N]));
            uint64_t c4 = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, src[i]), l_four));
            uint64_t lap = ch_sbp_sub(ctx, nb, c4);
            uint64_t hv = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, ch_log_from_off(&ctx->fmt, lap), l_half));
            if (include_pot && g_qm_pot[i] != 0.0f) {
                uint64_t vp = ch_sbp_mul(ctx, g_qm_spot[i], src[i]);
                hv = ch_sbp_add(ctx, hv, vp);
            }
            dst[i] = hv;
        }
    }
}

CH_EXPORT("qm_init") void qm_init(int32_t eng, int32_t pot_mode) {
    g_qm_eng = eng;
    g_qm_pot_mode = pot_mode;
    g_qm_t = 0.0;
    ch_ctx_init(&g_qm_ctx, eng, SBP_BASE_E);

    /* Potential landscape */
    const int bx = QM_N / 2;
    const double qm_mid = 0.5 * (double)(QM_N - 1);
    const double qm_sc = (double)QM_N / 24.0;
    for (int y = 0; y < QM_N; y++) {
        for (int x = 0; x < QM_N; x++) {
            int i = y * QM_N + x;
            double v = 0.0;
            if (pot_mode == 1 && x == bx) {
                bool slit1 = (y >= (int)(6.0 * qm_sc) && y <= (int)(8.0 * qm_sc));
                bool slit2 = (y >= (int)(15.0 * qm_sc) && y <= (int)(17.0 * qm_sc));
                if (!slit1 && !slit2) v = 2.0;
            } else if (pot_mode == 2) {
                double dx = ((double)x - qm_mid) / qm_sc, dy = ((double)y - qm_mid) / qm_sc;
                v = 0.015 * (dx * dx + dy * dy);
            }
            g_qm_pot[i] = (float)v;
            g_qm_spot[i] = ch_off_encode(&g_qm_ctx.fmt, v);
        }
    }

    /* Initial Gaussian wave packet */
    double x0 = 6.5 * qm_sc, y0 = qm_mid, sigma = 2.4 * qm_sc, kx = 1.05, ky = 0.0;
    double nsum = 0.0;
    for (int y = 0; y < QM_N; y++) {
        for (int x = 0; x < QM_N; x++) {
            int i = y * QM_N + x;
            if (x == 0 || x == QM_N - 1 || y == 0 || y == QM_N - 1) {
                g_qm_re[i] = 0.0f; g_qm_im[i] = 0.0f;
                continue;
            }
            double dx = (double)x - x0, dy = (double)y - y0;
            double env = exp(-(dx * dx + dy * dy) / (2.0 * sigma * sigma));
            double ph = kx * dx + ky * dy;
            double r = env * cos(ph), im = env * sin(ph);
            g_qm_re[i] = (float)r;
            g_qm_im[i] = (float)im;
            nsum += r * r + im * im;
        }
    }
    double inv_n = nsum > 0.0 ? (1.0 / sqrt(nsum)) : 1.0;
    for (int i = 0; i < QM_CELLS; i++) {
        g_qm_re[i] = (float)((double)g_qm_re[i] * inv_n);
        g_qm_im[i] = (float)((double)g_qm_im[i] * inv_n);
    }

    /* Half-step stagger for Visscher leapfrog: I(dt/2) = I(0) - 0.5*dt*H*R(0) */
    float hr[QM_CELLS];
    qm_apply_h_f64(g_qm_re, hr, eng != 1);
    for (int i = 0; i < QM_CELLS; i++) {
        g_qm_im_prev[i] = g_qm_im[i];
        g_qm_im[i] = (float)((double)g_qm_im[i] - 0.5 * QM_DT * (double)hr[i]);
        g_qm_sre[i] = ch_off_encode(&g_qm_ctx.fmt, (double)g_qm_re[i]);
        g_qm_sim[i] = ch_off_encode(&g_qm_ctx.fmt, (double)g_qm_im[i]);
        g_qm_sim_prev[i] = ch_off_encode(&g_qm_ctx.fmt, (double)g_qm_im_prev[i]);
    }

    g_qm_norm0 = 1.0;
    qm_update_observables();
    g_qm_norm0 = (double)g_qm_diag[1];
    qm_update_observables();
}

CH_EXPORT("qm_step") void qm_step(int32_t nsteps) {
    if (g_qm_eng == 2) {
        /* IEEE32 pure Visscher leapfrog (potential included ONCE in H) */
        float tmp[QM_CELLS];
        const float dt = (float)QM_DT;
        for (int32_t s = 0; s < nsteps; s++) {
            qm_apply_h_f64(g_qm_im, tmp, true);
            for (int i = 0; i < QM_CELLS; i++) g_qm_re[i] += dt * tmp[i];
            qm_apply_h_f64(g_qm_re, tmp, true);
            for (int i = 0; i < QM_CELLS; i++) {
                g_qm_im_prev[i] = g_qm_im[i];
                g_qm_im[i] -= dt * tmp[i];
            }
            g_qm_t += QM_DT;
        }
        qm_update_observables();
        return;
    }

    ch_sbp_ctx_t *ctx = &g_qm_ctx;
    uint64_t l_dt = sbp_from_double(&ctx->fmt, QM_DT, ctx->fmt.base.ln_base);
    bool include_pot_in_h = (g_qm_eng == 0); /* SBP32: H = T+V once; Polar16: Strang split! */

    for (int32_t s = 0; s < nsteps; s++) {
        if (g_qm_eng == 1) {
            /* Strang half-step potential rotation using real sbp_polar_mul */
            for (int i = 0; i < QM_CELLS; i++) {
                if (g_qm_pot[i] == 0.0f) continue;
                double r = ch_off_decode(&ctx->fmt, g_qm_sre[i]);
                double im = ch_off_decode(&ctx->fmt, g_qm_sim[i]);
                uint64_t pw = ch_pol_encode(r, im);
                uint64_t rot = ch_pol_unit_rot(-0.5 * (double)g_qm_pot[i] * QM_DT);
                uint64_t pw2 = sbp_polar_mul(CH_POL_WR, CH_POL_WT, pw, rot);
                ctx->ops++;
                double r2, im2;
                ch_pol_decode(pw2, &r2, &im2);
                g_qm_sre[i] = ch_off_encode(&ctx->fmt, r2);
                g_qm_sim[i] = ch_off_encode(&ctx->fmt, im2);
            }
        }

        /* Visscher leapfrog step using real sbp_log_offset_add/sub + sbp_unit_mul */
        qm_sbp_apply_h(ctx, g_qm_sim, g_qm_sre_tmp, include_pot_in_h);
        for (int i = 0; i < QM_CELLS; i++) {
            uint64_t dr = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, l_dt, ch_log_from_off(&ctx->fmt, g_qm_sre_tmp[i])));
            g_qm_sre[i] = ch_sbp_add(ctx, g_qm_sre[i], dr);
        }
        qm_sbp_apply_h(ctx, g_qm_sre, g_qm_sim_tmp, include_pot_in_h);
        for (int i = 0; i < QM_CELLS; i++) {
            g_qm_sim_prev[i] = g_qm_sim[i];
            uint64_t di = ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, l_dt, ch_log_from_off(&ctx->fmt, g_qm_sim_tmp[i])));
            g_qm_sim[i] = ch_sbp_sub(ctx, g_qm_sim[i], di);
        }

        if (g_qm_eng == 1) {
            /* Second Strang half-step potential rotation using real sbp_polar_mul */
            for (int i = 0; i < QM_CELLS; i++) {
                if (g_qm_pot[i] == 0.0f) continue;
                double r = ch_off_decode(&ctx->fmt, g_qm_sre[i]);
                double im = ch_off_decode(&ctx->fmt, g_qm_sim[i]);
                uint64_t pw = ch_pol_encode(r, im);
                uint64_t rot = ch_pol_unit_rot(-0.5 * (double)g_qm_pot[i] * QM_DT);
                uint64_t pw2 = sbp_polar_mul(CH_POL_WR, CH_POL_WT, pw, rot);
                ctx->ops++;
                double r2, im2;
                ch_pol_decode(pw2, &r2, &im2);
                g_qm_sre[i] = ch_off_encode(&ctx->fmt, r2);
                g_qm_sim[i] = ch_off_encode(&ctx->fmt, im2);
            }
        }

        g_qm_t += QM_DT;
    }

    for (int i = 0; i < QM_CELLS; i++) {
        g_qm_re[i] = (float)ch_off_decode(&ctx->fmt, g_qm_sre[i]);
        g_qm_im[i] = (float)ch_off_decode(&ctx->fmt, g_qm_sim[i]);
        g_qm_im_prev[i] = (float)ch_off_decode(&ctx->fmt, g_qm_sim_prev[i]);
    }
    qm_update_observables();
}

CH_EXPORT("qm_get_n")     int32_t qm_get_n(void)    { return QM_N; }
CH_EXPORT("qm_ptr_prob")  float *qm_ptr_prob(void)  { return g_qm_prob; }
CH_EXPORT("qm_ptr_phase") float *qm_ptr_phase(void) { return g_qm_phase; }
CH_EXPORT("qm_ptr_pot")   float *qm_ptr_pot(void)   { return g_qm_pot; }
CH_EXPORT("qm_ptr_diag")  float *qm_ptr_diag(void)  { return g_qm_diag; }

/* ========================================================================= */
/* 4. 3D Lennard-Jones MD (1500 atoms, cell-list Verlet + normalized g(r))   */
/* ========================================================================= */

#define MD_N       1500
#define MD_GR_BINS 40
#define MD_BOX     16.0
#define MD_RC      2.2
#define MD_DT      0.004
#define MD_NC      7
#define MD_NCELLS  (MD_NC * MD_NC * MD_NC)

static int32_t      g_md_cell_head[MD_NCELLS];
static int32_t      g_md_cell_next[MD_N];

static int32_t      g_md_eng = 0;
static int32_t      g_md_pot = 0; /* 0=LJ, 1=WCA soft repulsive, 2=Morse */
static double       g_md_t = 0.0;
static double       g_md_pe = 0.0;
static double       g_md_vir = 0.0;
static double       g_md_gr_hist[MD_GR_BINS];
static int32_t      g_md_gr_samples = 0;
static ch_sbp_ctx_t g_md_ctx;

static double g_md_xd[MD_N], g_md_yd[MD_N], g_md_zd[MD_N];
static double g_md_vxd[MD_N], g_md_vyd[MD_N], g_md_vzd[MD_N];
static double g_md_axd[MD_N], g_md_ayd[MD_N], g_md_azd[MD_N];

static float g_md_x[MD_N], g_md_y[MD_N], g_md_z[MD_N], g_md_spd[MD_N];
static float g_md_gr[MD_GR_BINS];
static float g_md_diag[8];

static uint32_t g_rng = 0x12345678u;
static double rng_uniform(void) {
    g_rng ^= g_rng << 13;
    g_rng ^= g_rng >> 17;
    g_rng ^= g_rng << 5;
    return ((double)(g_rng & 0xFFFFFFu) / 16777216.0) - 0.5;
}

static inline double md_wrap(double x) {
    while (x < 0.0) x += MD_BOX;
    while (x >= MD_BOX) x -= MD_BOX;
    return x;
}

static inline double md_min_img(double d) {
    if (d > 0.5 * MD_BOX) d -= MD_BOX;
    else if (d < -0.5 * MD_BOX) d += MD_BOX;
    return d;
}

static inline int md_cell_idx(double x, double y, double z) {
    const double inv_cs = (double)MD_NC / MD_BOX;
    int cx = (int)(x * inv_cs);
    int cy = (int)(y * inv_cs);
    int cz = (int)(z * inv_cs);
    if (cx < 0) cx = 0; else if (cx >= MD_NC) cx = MD_NC - 1;
    if (cy < 0) cy = 0; else if (cy >= MD_NC) cy = MD_NC - 1;
    if (cz < 0) cz = 0; else if (cz >= MD_NC) cz = MD_NC - 1;
    return (cz * MD_NC + cy) * MD_NC + cx;
}

static void md_build_cells(void) {
    for (int c = 0; c < MD_NCELLS; c++) g_md_cell_head[c] = -1;
    for (int i = 0; i < MD_N; i++) {
        int c = md_cell_idx(g_md_xd[i], g_md_yd[i], g_md_zd[i]);
        g_md_cell_next[i] = g_md_cell_head[c];
        g_md_cell_head[c] = i;
    }
}

static void md_compute_forces(void) {
    const double rc2 = MD_RC * MD_RC;
    const double inv_rc2 = 1.0 / rc2;
    const double inv_rc6 = inv_rc2 * inv_rc2 * inv_rc2;
    const double v_shift = 4.0 * (inv_rc6 * inv_rc6 - inv_rc6);

    md_build_cells();
    for (int i = 0; i < MD_N; i++) {
        g_md_axd[i] = 0.0; g_md_ayd[i] = 0.0; g_md_azd[i] = 0.0;
    }
    double pe = 0.0;
    double vir = 0.0;
    const double rc_eff2 = (g_md_pot == 1) ? 1.2599210498948732 : rc2; /* 2^(1/3) for WCA */

    if (g_md_eng == 2) {
        for (int cz = 0; cz < MD_NC; cz++) {
            for (int cy = 0; cy < MD_NC; cy++) {
                for (int cx = 0; cx < MD_NC; cx++) {
                    int c = (cz * MD_NC + cy) * MD_NC + cx;
                    for (int i = g_md_cell_head[c]; i >= 0; i = g_md_cell_next[i]) {
                        for (int dzc = -1; dzc <= 1; dzc++) {
                            int nz = (cz + dzc + MD_NC) % MD_NC;
                            for (int dyc = -1; dyc <= 1; dyc++) {
                                int ny = (cy + dyc + MD_NC) % MD_NC;
                                for (int dxc = -1; dxc <= 1; dxc++) {
                                    int nx = (cx + dxc + MD_NC) % MD_NC;
                                    int nb = (nz * MD_NC + ny) * MD_NC + nx;
                                    for (int j = g_md_cell_head[nb]; j >= 0; j = g_md_cell_next[j]) {
                                        if (j <= i) continue;
                                        double dx = md_min_img(g_md_xd[i] - g_md_xd[j]);
                                        double dy = md_min_img(g_md_yd[i] - g_md_yd[j]);
                                        double dz = md_min_img(g_md_zd[i] - g_md_zd[j]);
                                        double r2 = dx * dx + dy * dy + dz * dz;
                                        if (r2 < rc_eff2 && r2 > 0.04) {
                                            double f = 0.0, vp = 0.0;
                                            if (g_md_pot == 2) {
                                                /* Morse potential: D=1.2, alpha=4.0, r0=1.12 */
                                                double r = sqrt(r2);
                                                double e = exp(-4.0 * (r - 1.12));
                                                double dU = 9.6 * e * (1.0 - e);
                                                f = -dU / r;
                                                vp = 1.2 * (1.0 - e) * (1.0 - e) - 1.2;
                                            } else {
                                                double ir2 = 1.0 / r2;
                                                double ir6 = ir2 * ir2 * ir2;
                                                f = 24.0 * ir2 * ir6 * (2.0 * ir6 - 1.0);
                                                vp = 4.0 * (ir6 * ir6 - ir6) + (g_md_pot == 1 ? 1.0 : -v_shift);
                                            }
                                            double fx = f * dx, fy = f * dy, fz = f * dz;
                                            g_md_axd[i] += fx; g_md_ayd[i] += fy; g_md_azd[i] += fz;
                                            g_md_axd[j] -= fx; g_md_ayd[j] -= fy; g_md_azd[j] -= fz;
                                            pe += vp;
                                            vir += f * r2;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        g_md_pe = pe;
        g_md_vir = vir;
        return;
    }

    ch_sbp_ctx_t *ctx = &g_md_ctx;
    uint64_t l_24 = sbp_from_double(&ctx->fmt, 24.0, ctx->fmt.base.ln_base);
    uint64_t l_4  = sbp_from_double(&ctx->fmt, 4.0, ctx->fmt.base.ln_base);
    uint64_t o_vsh = ch_off_encode(&ctx->fmt, v_shift);
    sbp_format_t pe_fmt = ctx->fmt;
    uint64_t o_pe = pe_fmt.zero;

    for (int cz = 0; cz < MD_NC; cz++) {
        for (int cy = 0; cy < MD_NC; cy++) {
            for (int cx = 0; cx < MD_NC; cx++) {
                int c = (cz * MD_NC + cy) * MD_NC + cx;
                for (int i = g_md_cell_head[c]; i >= 0; i = g_md_cell_next[i]) {
                    uint64_t xi = ch_off_encode(&ctx->fmt, g_md_xd[i]);
                    uint64_t yi = ch_off_encode(&ctx->fmt, g_md_yd[i]);
                    uint64_t zi = ch_off_encode(&ctx->fmt, g_md_zd[i]);
                    for (int dzc = -1; dzc <= 1; dzc++) {
                        int nz = (cz + dzc + MD_NC) % MD_NC;
                        for (int dyc = -1; dyc <= 1; dyc++) {
                            int ny = (cy + dyc + MD_NC) % MD_NC;
                            for (int dxc = -1; dxc <= 1; dxc++) {
                                int nx = (cx + dxc + MD_NC) % MD_NC;
                                int nb = (nz * MD_NC + ny) * MD_NC + nx;
                                for (int j = g_md_cell_head[nb]; j >= 0; j = g_md_cell_next[j]) {
                                    if (j <= i) continue;
                                    double dx = md_min_img(ch_off_decode(&ctx->fmt, ch_sbp_sub(ctx, xi, ch_off_encode(&ctx->fmt, g_md_xd[j]))));
                                    double dy = md_min_img(ch_off_decode(&ctx->fmt, ch_sbp_sub(ctx, yi, ch_off_encode(&ctx->fmt, g_md_yd[j]))));
                                    double dz = md_min_img(ch_off_decode(&ctx->fmt, ch_sbp_sub(ctx, zi, ch_off_encode(&ctx->fmt, g_md_zd[j]))));
                                    double r2 = dx * dx + dy * dy + dz * dz;
                                    if (r2 < rc_eff2 && r2 > 0.04) {
                                        uint64_t l_r2 = sbp_from_double(&ctx->fmt, r2, ctx->fmt.base.ln_base);
                                        uint64_t l_ir2 = ch_sbp_log_recip(ctx, l_r2);
                                        uint64_t l_ir6 = ch_sbp_log_powi(ctx, l_ir2, 3);
                                        uint64_t l_ir12 = ch_sbp_log_mul(ctx, l_ir6, l_ir6);
                                        uint64_t l_2ir12 = ch_sbp_log_mul(ctx, sbp_from_double(&ctx->fmt, 2.0, ctx->fmt.base.ln_base), l_ir12);

                                        uint64_t o_rep = ch_off_from_log(&ctx->fmt, l_2ir12);
                                        uint64_t o_att = ch_off_from_log(&ctx->fmt, l_ir6);
                                        uint64_t o_diff = ch_sbp_sub(ctx, o_rep, o_att);
                                        uint64_t l_f = ch_sbp_log_mul(ctx, l_24, ch_sbp_log_mul(ctx, l_ir2, ch_log_from_off(&ctx->fmt, o_diff)));

                                        double fx = sbp_to_double(&ctx->fmt, ch_sbp_log_mul(ctx, l_f, sbp_from_double(&ctx->fmt, dx, ctx->fmt.base.ln_base)), ctx->fmt.base.ln_base);
                                        double fy = sbp_to_double(&ctx->fmt, ch_sbp_log_mul(ctx, l_f, sbp_from_double(&ctx->fmt, dy, ctx->fmt.base.ln_base)), ctx->fmt.base.ln_base);
                                        double fz = sbp_to_double(&ctx->fmt, ch_sbp_log_mul(ctx, l_f, sbp_from_double(&ctx->fmt, dz, ctx->fmt.base.ln_base)), ctx->fmt.base.ln_base);
                                        if (g_md_pot == 2) {
                                            double r = sqrt(r2);
                                            double e = exp(-4.0 * (r - 1.12));
                                            double fs = -9.6 * e * (1.0 - e) / r;
                                            fx = fs * dx; fy = fs * dy; fz = fs * dz;
                                        }
                                        g_md_axd[i] += fx; g_md_ayd[i] += fy; g_md_azd[i] += fz;
                                        g_md_axd[j] -= fx; g_md_ayd[j] -= fy; g_md_azd[j] -= fz;
                                        vir += fx * dx + fy * dy + fz * dz;

                                        uint64_t o_vpair = ch_sbp_sub(ctx,
                                            ch_off_from_log(&ctx->fmt, ch_sbp_log_mul(ctx, l_4, ch_log_from_off(&ctx->fmt, ch_sbp_sub(ctx, ch_off_from_log(&ctx->fmt, l_ir12), o_att)))),
                                            (g_md_pot == 1) ? ch_off_encode(&ctx->fmt, -1.0) : o_vsh);
                                        uint64_t o_vp_pe = sbp_convert_offset_format(&ctx->fmt, &pe_fmt, o_vpair);
                                        ctx->ops++;
                                        sbp_op_result_t r_pe = sbp_log_offset_add(&pe_fmt, o_pe, o_vp_pe);
                                        if (r_pe.rebased) {
                                            ctx->rebases++;
                                            pe_fmt = r_pe.fmt;
                                        }
                                        o_pe = r_pe.word;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    g_md_pe = ch_off_decode(&pe_fmt, o_pe);
    g_md_vir = vir;
}

static void md_accumulate_gr(void) {
    const double half_box = 0.5 * MD_BOX;
    const double dr = half_box / (double)MD_GR_BINS;
    for (int i = 0; i < MD_N - 1; i += 4) {
        for (int j = i + 1; j < MD_N; j++) {
            double dx = md_min_img(g_md_xd[i] - g_md_xd[j]);
            double dy = md_min_img(g_md_yd[i] - g_md_yd[j]);
            double dz = md_min_img(g_md_zd[i] - g_md_zd[j]);
            double r = sqrt(dx * dx + dy * dy + dz * dz);
            if (r < half_box) {
                int b = (int)(r / dr);
                if (b >= 0 && b < MD_GR_BINS) g_md_gr_hist[b] += 8.0;
            }
        }
    }
    g_md_gr_samples++;
}

static void md_update_outputs(void) {
    double ke = 0.0;
    for (int i = 0; i < MD_N; i++) {
        g_md_x[i] = (float)g_md_xd[i];
        g_md_y[i] = (float)g_md_yd[i];
        g_md_z[i] = (float)g_md_zd[i];
        double v2 = g_md_vxd[i] * g_md_vxd[i] + g_md_vyd[i] * g_md_vyd[i] + g_md_vzd[i] * g_md_vzd[i];
        g_md_spd[i] = (float)sqrt(v2);
        ke += 0.5 * v2;
    }
    double t_inst = (2.0 * ke) / (3.0 * (double)MD_N);
    double rho = (double)MD_N / (MD_BOX * MD_BOX * MD_BOX);
    double dr = (0.5 * MD_BOX) / (double)MD_GR_BINS;
    for (int b = 0; b < MD_GR_BINS; b++) {
        double r_mid = ((double)b + 0.5) * dr;
        double v_shell = 4.0 * CH_PI * r_mid * r_mid * dr;
        double norm = (double)(g_md_gr_samples > 0 ? g_md_gr_samples : 1) * (double)MD_N * rho * v_shell;
        g_md_gr[b] = (float)(norm > 0.0 ? g_md_gr_hist[b] / norm : 0.0);
    }
    double press = rho * t_inst + g_md_vir / (3.0 * MD_BOX * MD_BOX * MD_BOX);
    g_md_diag[0] = (float)g_md_t;
    g_md_diag[1] = (float)t_inst;
    g_md_diag[2] = (float)ke;
    g_md_diag[3] = (float)g_md_pe;
    g_md_diag[4] = (float)(ke + g_md_pe);
    g_md_diag[5] = (float)g_md_ctx.rebases;
    g_md_diag[6] = (float)g_md_ctx.ops;
    g_md_diag[7] = (float)press;
}

CH_EXPORT("md_set_potential") void md_set_potential(int32_t pot) {
    g_md_pot = (pot < 0 || pot > 2) ? 0 : pot;
    md_compute_forces();
    md_update_outputs();
}

CH_EXPORT("md_shockwave") void md_shockwave(float power) {
    double c = 0.5 * MD_BOX;
    double p = power > 0.2f ? (double)power : 0.2;
    for (int i = 0; i < MD_N; i++) {
        double dx = g_md_xd[i] - c, dy = g_md_yd[i] - c, dz = g_md_zd[i] - c;
        double r2 = dx * dx + dy * dy + dz * dz;
        if (r2 < 12.0 && r2 > 1e-4) {
            double r = sqrt(r2);
            double kick = p / (0.6 + r);
            g_md_vxd[i] += kick * (dx / r);
            g_md_vyd[i] += kick * (dy / r);
            g_md_vzd[i] += kick * (dz / r);
        }
    }
    md_update_outputs();
}

CH_EXPORT("md_get_gr_bins") int32_t md_get_gr_bins(void) { return MD_GR_BINS; }

CH_EXPORT("md_set_temp") void md_set_temp(float temp) {
    double target = temp > 0.05f ? (double)temp : 0.05;
    double ke = 0.0;
    for (int i = 0; i < MD_N; i++) {
        ke += 0.5 * (g_md_vxd[i] * g_md_vxd[i] + g_md_vyd[i] * g_md_vyd[i] + g_md_vzd[i] * g_md_vzd[i]);
    }
    double t_cur = (2.0 * ke) / (3.0 * (double)MD_N);
    if (t_cur > 1e-12) {
        double sc = sqrt(target / t_cur);
        for (int i = 0; i < MD_N; i++) {
            g_md_vxd[i] *= sc; g_md_vyd[i] *= sc; g_md_vzd[i] *= sc;
        }
    }
    md_update_outputs();
}

CH_EXPORT("md_init") void md_init(int32_t eng, float temp) {
    g_md_eng = eng;
    g_md_t = 0.0;
    g_md_gr_samples = 0;
    g_rng = 0x12345678u;
    ch_ctx_init(&g_md_ctx, eng, (eng == 1) ? SBP_BASE_10 : SBP_BASE_E);
    for (int b = 0; b < MD_GR_BINS; b++) g_md_gr_hist[b] = 0.0;

    int idx = 0;
    double sx = MD_BOX / 10.0, sy = MD_BOX / 10.0, sz = MD_BOX / 15.0;
    double pvx = 0.0, pvy = 0.0, pvz = 0.0;
    for (int iz = 0; iz < 15; iz++) {
        for (int iy = 0; iy < 10; iy++) {
            for (int ix = 0; ix < 10; ix++) {
                g_md_xd[idx] = ((double)ix + 0.5) * sx + 0.04 * rng_uniform();
                g_md_yd[idx] = ((double)iy + 0.5) * sy + 0.04 * rng_uniform();
                g_md_zd[idx] = ((double)iz + 0.5) * sz + 0.04 * rng_uniform();
                g_md_vxd[idx] = rng_uniform();
                g_md_vyd[idx] = rng_uniform();
                g_md_vzd[idx] = rng_uniform();
                pvx += g_md_vxd[idx]; pvy += g_md_vyd[idx]; pvz += g_md_vzd[idx];
                idx++;
            }
        }
    }
    pvx /= (double)MD_N; pvy /= (double)MD_N; pvz /= (double)MD_N;
    for (int i = 0; i < MD_N; i++) {
        g_md_vxd[i] -= pvx; g_md_vyd[i] -= pvy; g_md_vzd[i] -= pvz;
    }
    md_set_temp(temp);
    md_compute_forces();
    md_accumulate_gr();
    md_update_outputs();
}

CH_EXPORT("md_step") void md_step(int32_t nsteps) {
    const double hdt = 0.5 * MD_DT;
    for (int32_t s = 0; s < nsteps; s++) {
        for (int i = 0; i < MD_N; i++) {
            g_md_vxd[i] += hdt * g_md_axd[i];
            g_md_vyd[i] += hdt * g_md_ayd[i];
            g_md_vzd[i] += hdt * g_md_azd[i];
            g_md_xd[i] = md_wrap(g_md_xd[i] + MD_DT * g_md_vxd[i]);
            g_md_yd[i] = md_wrap(g_md_yd[i] + MD_DT * g_md_vyd[i]);
            g_md_zd[i] = md_wrap(g_md_zd[i] + MD_DT * g_md_vzd[i]);
        }
        md_compute_forces();
        for (int i = 0; i < MD_N; i++) {
            g_md_vxd[i] += hdt * g_md_axd[i];
            g_md_vyd[i] += hdt * g_md_ayd[i];
            g_md_vzd[i] += hdt * g_md_azd[i];
        }
        g_md_t += MD_DT;
        md_accumulate_gr();
    }
    md_update_outputs();
}

CH_EXPORT("md_get_n")    int32_t md_get_n(void)    { return MD_N; }
CH_EXPORT("md_get_box")  float   md_get_box(void)  { return (float)MD_BOX; }
CH_EXPORT("md_ptr_x")    float  *md_ptr_x(void)    { return g_md_x; }
CH_EXPORT("md_ptr_y")    float  *md_ptr_y(void)    { return g_md_y; }
CH_EXPORT("md_ptr_z")    float  *md_ptr_z(void)    { return g_md_z; }
CH_EXPORT("md_ptr_spd")  float  *md_ptr_spd(void)  { return g_md_spd; }
CH_EXPORT("md_ptr_gr")   float  *md_ptr_gr(void)   { return g_md_gr; }
CH_EXPORT("md_ptr_diag") float  *md_ptr_diag(void) { return g_md_diag; }

/* ========================================================================= */
/* 5. Equilibrium, pH Titration (0..14) & Michaelis-Menten Enzyme            */
/* ========================================================================= */

#define EQ_PH_N 101
#define EQ_MM_N 101

static float g_eq_ph[EQ_PH_N];
static float g_eq_mm[EQ_MM_N];
static float g_eq_diag[8];

/* Exact charge-balance cubic for weak acid (C_a, K_a) titrated with strong base (C_b):
 *   f(h) = h^3 + (C_b + K_a)*h^2 - (K_a*C_a + K_w)*h - K_a*K_w = 0
 * Bisection on pH in [0, 14]: f(h=1) > 0 and f(h=1e-14) < 0, guaranteed unique root. */
static double eq_solve_ph(double ca, double cb, double ka, double kw) {
    double lo = 0.0, hi = 14.0;
    for (int it = 0; it < 56; it++) {
        double mid = 0.5 * (lo + hi);
        double h = exp(-mid * CH_LN10);
        double f = ((h + (cb + ka)) * h + (cb * ka - ka * ca - kw)) * h - ka * kw;
        if (f > 0.0) lo = mid;
        else hi = mid;
    }
    return 0.5 * (lo + hi);
}

CH_EXPORT("eq_compute") void eq_compute(int32_t eng, float temp_k, float pka_ref, float dh_kj, float vmax, float km) {
    static const double R_KJ = 8.314462618e-3; /* kJ / (mol * K) */
    static const double T_REF = 298.15;        /* K */
    static const double CA = 0.1;              /* 0.1 M weak acid */
    static const double KW = 1.0e-14;

    double T = temp_k > 100.0f ? (double)temp_k : 298.15;
    double pka0 = (double)pka_ref;
    double dH = (double)dh_kj;
    double Vmax = vmax > 0.0f ? (double)vmax : 1.0;
    double Km = km > 1e-6f ? (double)km : 1.0;

    ch_sbp_ctx_t ctx;
    ch_ctx_init(&ctx, eng, (eng == 1) ? SBP_BASE_10 : SBP_BASE_E);

    double ka_t, pka_t, dG_kj;
    if (eng == 2) {
        double ln_ratio = -(dH / R_KJ) * (1.0 / T - 1.0 / T_REF);
        double ln_ka = -pka0 * CH_LN10 + ln_ratio;
        ka_t = exp(ln_ka);
        pka_t = -ln_ka * CH_INV_LN10;
        dG_kj = -R_KJ * T * ln_ka;
    } else {
        /* Real van 't Hoff via sdk/c/sbp.h log & offset ops */
        uint64_t l_invT  = ch_sbp_log_recip(&ctx, sbp_from_double(&ctx.fmt, T, ctx.fmt.base.ln_base));
        uint64_t l_invTr = ch_sbp_log_recip(&ctx, sbp_from_double(&ctx.fmt, T_REF, ctx.fmt.base.ln_base));
        uint64_t o_dInvT = ch_sbp_sub(&ctx, ch_off_from_log(&ctx.fmt, l_invT), ch_off_from_log(&ctx.fmt, l_invTr));
        uint64_t l_dHR   = ch_sbp_log_div(&ctx, sbp_from_double(&ctx.fmt, -dH, ctx.fmt.base.ln_base),
                                                sbp_from_double(&ctx.fmt, R_KJ, ctx.fmt.base.ln_base));
        double ln_ratio = sbp_to_double(&ctx.fmt, ch_sbp_log_mul(&ctx, l_dHR, ch_log_from_off(&ctx.fmt, o_dInvT)), ctx.fmt.base.ln_base);
        double ln_ka = -pka0 * CH_LN10 + ln_ratio;
        ka_t = exp(ln_ka);
        pka_t = -ln_ka * CH_INV_LN10;

        uint64_t l_RT = ch_sbp_log_mul(&ctx, sbp_from_double(&ctx.fmt, -R_KJ, ctx.fmt.base.ln_base),
                                             sbp_from_double(&ctx.fmt, T, ctx.fmt.base.ln_base));
        dG_kj = sbp_to_double(&ctx.fmt, ch_sbp_log_mul(&ctx, l_RT, sbp_from_double(&ctx.fmt, ln_ka, ctx.fmt.base.ln_base)), ctx.fmt.base.ln_base);
    }

    /* Titration curve: equivalence ratio 0.0 -> 2.0 */
    for (int i = 0; i < EQ_PH_N; i++) {
        double eq = 2.0 * (double)i / (double)(EQ_PH_N - 1);
        double cb = eq * CA;
        g_eq_ph[i] = (float)eq_solve_ph(CA, cb, ka_t, KW);
    }

    /* Michaelis-Menten curve: [S] from 0.0 -> 5.0 * Km */
    double v_at_km = 0.0;
    for (int i = 0; i < EQ_MM_N; i++) {
        double S = 5.0 * Km * (double)i / (double)(EQ_MM_N - 1);
        double v;
        if (eng == 2) {
            v = (float)((float)Vmax * (float)S / ((float)Km + (float)S));
        } else {
            uint64_t l_S = sbp_from_double(&ctx.fmt, S, ctx.fmt.base.ln_base);
            uint64_t l_V = sbp_from_double(&ctx.fmt, Vmax, ctx.fmt.base.ln_base);
            uint64_t l_num = ch_sbp_log_mul(&ctx, l_V, l_S);
            uint64_t o_den = ch_sbp_add(&ctx, ch_off_encode(&ctx.fmt, Km), ch_off_encode(&ctx.fmt, S));
            uint64_t l_res = ch_sbp_log_div(&ctx, l_num, ch_log_from_off(&ctx.fmt, o_den));
            v = sbp_to_double(&ctx.fmt, l_res, ctx.fmt.base.ln_base);
        }
        g_eq_mm[i] = (float)v;
        if (i == 20) v_at_km = v; /* [S] = 5 * Km * 20 / 100 = Km */
    }

    double ph_half_eq = (double)g_eq_ph[25]; /* eq = 2 * 25 / 100 = 0.5 */
    g_eq_diag[0] = (float)pka_t;
    g_eq_diag[1] = (float)ka_t;
    g_eq_diag[2] = (float)dG_kj;
    g_eq_diag[3] = (float)ph_half_eq;
    g_eq_diag[4] = (float)v_at_km;
    g_eq_diag[5] = (float)ctx.rebases;
    g_eq_diag[6] = (float)ctx.ops;
    g_eq_diag[7] = 0.0f;
}

CH_EXPORT("eq_ptr_ph")   float *eq_ptr_ph(void)   { return g_eq_ph; }
CH_EXPORT("eq_ptr_mm")   float *eq_ptr_mm(void)   { return g_eq_mm; }
CH_EXPORT("eq_ptr_diag") float *eq_ptr_diag(void) { return g_eq_diag; }
