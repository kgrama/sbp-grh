/*
 * 24x24 Axisymmetric (r, z) Compressible MHD Protostar Collapse Simulation
 *
 * Compiled directly against the real unmodified SBP C SDK in sdk/c/:
 *   sbp.h, sbp.c, sbp_ieee.c
 *
 * SBP APIs used:
 *   - Format & rebase : sbp_make_format, sbp_scale_format,
 *                       sbp_convert_format, sbp_convert_offset_format, sbp_classify
 *   - Linear add/sub  : sbp_log_offset_add, sbp_log_offset_sub (P00F.vadd pure integer)
 *   - Log mul/div/rcp : sbp_unit_mul, sbp_unit_div, sbp_unit_recip (pure integer)
 *   - Polar16 vectors : sbp_polar_pack, sbp_polar_unpack, sbp_polar_mul (pure integer)
 *   - Reading bridge  : sbp_from_double, sbp_to_double (log reading only, sbp_ieee.c)
 *                       Pure-integer offset displacement decode (no sbp_linear_offset)
 *
 * Engines:
 *   0 = SBP32   : real SBP_32 (log + offset two-reading MHD)
 *   1 = Polar16 : real SBP_16 + Polar (16,16) packed vector words
 *   2 = IEEE32  : standard IEEE 754 float reference
 *
 * ZERO Q12/Q24 stand-ins. ZERO sbp_domains.h. ZERO sbp_linear_offset.
 * ZERO Gaussian-log log1p(exp(-psi)). ZERO 75% Q12 blend. ZERO raw >> 1 rebases.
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
#define PM_EXPORT(name) __attribute__((export_name(name)))
#else
#define PM_EXPORT(name)
#endif

/* ========================================================================= */
/* Grid & Physical Constants                                                 */
/* ========================================================================= */

#define NR       24
#define NZ       24
#define NCELLS   (NR * NZ)
#define NSHELL   40

#define PM_PI      3.14159265358979323846
#define PM_TWO_PI  6.28318530717958647692

/* Square cells with single consistent z coordinate across init_sim & step_sim */
#define PM_DR    (1.0 / 12.0)   /* r in [0, 2.0] */
#define PM_DZ    (1.0 / 12.0)   /* z in [-1.0, +1.0], symmetric: z[j] = (j - 11.5) * DZ */
#define PM_GAMMA 1.4            /* molecular H2 adiabatic index */
#define PM_GM1   (PM_GAMMA - 1.0)
#define PM_EPS_R 0.08           /* gravitational softening radius */
#define PM_CMAG  0.22           /* Lorentz coupling in code units (gives realistic beta) */
#define PM_G     1.0            /* dimensionless gravitational constant */
#define PM_ETA   0.004          /* small magnetic diffusivity for A_phi stability */
#define PM_NU    0.006          /* small artificial viscosity for shock stability */
#define PM_CFL   0.22           /* adaptive CFL safety factor */
#define PM_RHO_FLOOR 0.015
#define PM_TEMP_FLOOR 0.25
#define PM_T_SCALE_K 10.0       /* 1 code T unit = 10 K */

#define IDX(i, j) ((i) * NZ + (j))

/* Polar16 vector encoding: wr=16 log magnitude, wt=16 phase */
#define P16_WR     16
#define P16_WT     16
#define P16_RMIR   32768.0
#define P16_RRDX   2048.0       /* ln(mag) step = 1/2048 */
#define P16_ASCALE (65536.0 / PM_TWO_PI)

/* ========================================================================= */
/* Exported Float32 Buffers (JS reads directly from WASM linear memory)      */
/* ========================================================================= */

static float g_rho[NCELLS];
static float g_vr[NCELLS];
static float g_vz[NCELLS];
static float g_vphi[NCELLS];
static float g_Br[NCELLS];
static float g_Bz[NCELLS];
static float g_Bphi[NCELLS];
static float g_temp[NCELLS];
static float g_diag[16];

/* Internal simulation state (double only at boundary; SBP engines store words) */
static int32_t g_engine = 0;
static int32_t g_step_count = 0;
static double  g_t = 0.0;
static double  g_dt = 0.002;
static double  g_M0 = 1.0;
static double  g_rho0_core = 1.0;
static double  g_mass_msun = 1.0;
static double  g_t0_k = 10.0;
static double  g_omega0 = 0.1;
static double  g_b0_mg = 0.1;

/* Single consistent coordinate arrays */
static double g_r[NR];
static double g_inv_r[NR];
static double g_z[NZ];
static double g_vol[NR];
static double g_rf[NR + 1]; /* radial face radii */

/* Working MHD arrays (IEEE32 / boundary export scratch) */
static float g_f_aphi[NCELLS];
static float g_f_eint[NCELLS];
static float g_f_gr[NCELLS];
static float g_f_gz[NCELLS];

/* Scratch arrays for RHS updates */
static float g_f_rho_n[NCELLS];
static float g_f_vr_n[NCELLS];
static float g_f_vz_n[NCELLS];
static float g_f_vphi_n[NCELLS];
static float g_f_aphi_n[NCELLS];
static float g_f_bphi_n[NCELLS];
static float g_f_eint_n[NCELLS];
static float g_f_br[NCELLS];
static float g_f_bz[NCELLS];

/* ========================================================================= */
/* Real SBP C SDK Context (sdk/c/sbp.h ONLY)                                 */
/* ========================================================================= */

typedef struct {
    sbp_format_t fmt;
    uint64_t     rebases;
    uint64_t     ops;
} pm_sbp_ctx_t;

static pm_sbp_ctx_t g_ctx;

/* Persistent SBP offset-word fields (used when engine != 2) */
static uint64_t g_w_rho[NCELLS];
static uint64_t g_w_vr[NCELLS];
static uint64_t g_w_vz[NCELLS];
static uint64_t g_w_vphi[NCELLS];
static uint64_t g_w_aphi[NCELLS];
static uint64_t g_w_bphi[NCELLS];
static uint64_t g_w_eint[NCELLS];
static uint64_t g_w_br[NCELLS];
static uint64_t g_w_bz[NCELLS];
static uint64_t g_w_p[NCELLS];

/* Scratch SBP word arrays */
static uint64_t g_w_rho_n[NCELLS];
static uint64_t g_w_vr_n[NCELLS];
static uint64_t g_w_vz_n[NCELLS];
static uint64_t g_w_vphi_n[NCELLS];
static uint64_t g_w_aphi_n[NCELLS];
static uint64_t g_w_bphi_n[NCELLS];
static uint64_t g_w_eint_n[NCELLS];

/* Pre-scaled SBP constant words (both offset and log readings) */
static uint64_t g_wc_r[NR];
static uint64_t g_wl_r[NR];
static uint64_t g_wl_inv_r[NR];
static uint64_t g_wl_vol[NR];
static uint64_t g_wl_rf[NR + 1];
static uint64_t g_wl_inv_dr;
static uint64_t g_wl_inv_dz;
static uint64_t g_wl_inv_2dr;
static uint64_t g_wl_inv_2dz;
static uint64_t g_wl_half;
static uint64_t g_wl_gm1;
static uint64_t g_wl_cmag;

/* Rebase flag set when any SBP op returns r.rebased == true */
static bool g_need_rebase = false;

/* Precomputed inverse linear-offset step for fast encoding: rdx / ln_base */
static double g_off_enc_scale = 1.0;
/* Precomputed linear-offset step for fast pure-integer decode */
static double g_off_dec_scale = 1.0;

static void pm_sync_scales(const sbp_format_t *fmt) {
    g_off_enc_scale = (double)fmt->rdx / fmt->base.ln_base;
    g_off_dec_scale = (double)fmt->base.scale_num / ((double)fmt->rdx * (double)fmt->base.scale_den);
}

/* Encode/decode P00F virtual sign-mirror offset word (linear reading) */
static inline uint64_t pm_off_encode(const sbp_format_t *fmt, double x) {
    if (isnan(x)) return fmt->nan;
    if (x == 0.0) return fmt->zero;
    if (isinf(x)) return x < 0.0 ? fmt->neg_inf : fmt->pos_inf;
    bool neg = x < 0.0;
    double scaled = fabs(x) * g_off_enc_scale;
    uint64_t max_d = fmt->largest_pos - fmt->msb;
    if (scaled >= (double)max_d) return neg ? fmt->largest_neg : fmt->largest_pos;
    uint64_t d = (uint64_t)llround(scaled);
    if (d == 0ULL) return fmt->zero;
    if (d > max_d) d = max_d;
    return neg ? ((fmt->msb - 1ULL) - d) : (fmt->msb + d);
}

/* Pure-integer P00F offset word decode (ZERO sbp_linear_offset):
 * extracts exact signed integer displacement d relative to fmt->msb
 * and computes d * scale_num / (rdx * scale_den). */
static inline double pm_off_decode(const sbp_format_t *fmt, uint64_t w) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) return 0.0;
    if (cls == SBP_CLS_NEG_INF) return -INFINITY;
    if (cls == SBP_CLS_POS_INF) return INFINITY;
    if (cls == SBP_CLS_NAN) return NAN;
    uint64_t c = w & fmt->mask;
    bool neg = c < fmt->msb;
    uint64_t d = neg ? ((fmt->msb - 1ULL) - c) : (c - fmt->msb);
    if (d == 0ULL) return 0.0;
    sbp_u128 num = (sbp_u128)d * (sbp_u128)fmt->base.scale_num;
    sbp_u128 den = (sbp_u128)fmt->rdx * (sbp_u128)fmt->base.scale_den;
    double mag = (double)num / (double)den;
    return neg ? -mag : mag;
}

/* Fast double decode using precomputed rational step (exact same formula) */
static inline double pm_off_decode_fast(const sbp_format_t *fmt, uint64_t w) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) return 0.0;
    if (cls == SBP_CLS_NEG_INF) return -INFINITY;
    if (cls == SBP_CLS_POS_INF) return INFINITY;
    if (cls == SBP_CLS_NAN) return NAN;
    uint64_t c = w & fmt->mask;
    bool neg = c < fmt->msb;
    uint64_t d = neg ? ((fmt->msb - 1ULL) - c) : (c - fmt->msb);
    if (d == 0ULL) return 0.0;
    double mag = (double)d * g_off_dec_scale;
    return neg ? -mag : mag;
}

/* Reading bridge: offset <-> log via sbp_from_double / sbp_to_double */
static inline uint64_t pm_log_from_off(const sbp_format_t *fmt, uint64_t w_off) {
    return sbp_from_double(fmt, pm_off_decode_fast(fmt, w_off), fmt->base.ln_base);
}

static inline uint64_t pm_off_from_log(const sbp_format_t *fmt, uint64_t w_log) {
    return pm_off_encode(fmt, sbp_to_double(fmt, w_log, fmt->base.ln_base));
}

/* Pure-integer P00F.vadd linear add/sub with real auto-rebase tracking */
static inline uint64_t pm_add(pm_sbp_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_add(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        g_need_rebase = true;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t pm_sub(pm_sbp_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        g_need_rebase = true;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* Pure-integer unit-offset log mul/div/recip with real auto-rebase tracking.
 * Underflow (|x| < 1 in log reading, i.e. pos_w < r.fmt.one) flushes to zero
 * instead of triggering a destructive global scale-up rebase. */
static inline uint64_t pm_log_mul(pm_sbp_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_mul(&ctx->fmt, a, b);
    if (r.rebased) {
        sbp_class_t cls = sbp_classify(&r.fmt, r.word);
        uint64_t pos_w = (cls == SBP_CLS_FINITE_NEG) ? sbp_neg(&r.fmt, r.word) : (r.word & r.fmt.mask);
        if (cls == SBP_CLS_FINITE_POS || cls == SBP_CLS_FINITE_NEG) {
            if (pos_w < r.fmt.one) return ctx->fmt.zero;
        }
        ctx->rebases++;
        g_need_rebase = true;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t pm_log_div(pm_sbp_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_div(&ctx->fmt, a, b);
    if (r.rebased) {
        sbp_class_t cls = sbp_classify(&r.fmt, r.word);
        uint64_t pos_w = (cls == SBP_CLS_FINITE_NEG) ? sbp_neg(&r.fmt, r.word) : (r.word & r.fmt.mask);
        if (cls == SBP_CLS_FINITE_POS || cls == SBP_CLS_FINITE_NEG) {
            if (pos_w < r.fmt.one) return ctx->fmt.zero;
        }
        ctx->rebases++;
        g_need_rebase = true;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t pm_log_recip(pm_sbp_ctx_t *ctx, uint64_t a) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_recip(&ctx->fmt, a);
    if (r.rebased) {
        sbp_class_t cls = sbp_classify(&r.fmt, r.word);
        uint64_t pos_w = (cls == SBP_CLS_FINITE_NEG) ? sbp_neg(&r.fmt, r.word) : (r.word & r.fmt.mask);
        if (cls == SBP_CLS_FINITE_POS || cls == SBP_CLS_FINITE_NEG) {
            if (pos_w < r.fmt.one) return ctx->fmt.zero;
        }
        ctx->rebases++;
        g_need_rebase = true;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* Convenience: multiply offset word by pre-encoded log constant */
static inline uint64_t pm_mul_c(pm_sbp_ctx_t *ctx, uint64_t a_off, uint64_t c_log) {
    uint64_t al = pm_log_from_off(&ctx->fmt, a_off);
    return pm_off_from_log(&ctx->fmt, pm_log_mul(ctx, al, c_log));
}

/* Convenience: multiply two offset words via real sbp_unit_mul() */
static inline uint64_t pm_mul(pm_sbp_ctx_t *ctx, uint64_t a_off, uint64_t b_off) {
    uint64_t al = pm_log_from_off(&ctx->fmt, a_off);
    uint64_t bl = pm_log_from_off(&ctx->fmt, b_off);
    return pm_off_from_log(&ctx->fmt, pm_log_mul(ctx, al, bl));
}

/* Convenience: divide two offset words via real sbp_unit_div() */
static inline uint64_t pm_div(pm_sbp_ctx_t *ctx, uint64_t a_off, uint64_t b_off) {
    uint64_t al = pm_log_from_off(&ctx->fmt, a_off);
    uint64_t bl = pm_log_from_off(&ctx->fmt, b_off);
    return pm_off_from_log(&ctx->fmt, pm_log_div(ctx, al, bl));
}

/* Rebase all persistent SBP offset arrays and precomputed constants to new_fmt */
static void pm_rebase_all(const sbp_format_t *new_fmt) {
    sbp_format_t old_fmt = g_ctx.fmt;
    for (int k = 0; k < NCELLS; k++) {
        g_w_rho[k]  = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_rho[k]);
        g_w_vr[k]   = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_vr[k]);
        g_w_vz[k]   = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_vz[k]);
        g_w_vphi[k] = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_vphi[k]);
        g_w_aphi[k] = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_aphi[k]);
        g_w_bphi[k] = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_bphi[k]);
        g_w_eint[k] = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_eint[k]);
        g_w_br[k]   = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_br[k]);
        g_w_bz[k]   = sbp_convert_offset_format(&old_fmt, new_fmt, g_w_bz[k]);
    }
    for (int i = 0; i < NR; i++) {
        g_wc_r[i]     = sbp_convert_offset_format(&old_fmt, new_fmt, g_wc_r[i]);
        g_wl_r[i]     = sbp_convert_format(&old_fmt, new_fmt, g_wl_r[i]);
        g_wl_inv_r[i] = sbp_convert_format(&old_fmt, new_fmt, g_wl_inv_r[i]);
        g_wl_vol[i]   = sbp_convert_format(&old_fmt, new_fmt, g_wl_vol[i]);
    }
    for (int i = 0; i <= NR; i++) {
        g_wl_rf[i] = sbp_convert_format(&old_fmt, new_fmt, g_wl_rf[i]);
    }
    g_wl_inv_dr  = sbp_convert_format(&old_fmt, new_fmt, g_wl_inv_dr);
    g_wl_inv_dz  = sbp_convert_format(&old_fmt, new_fmt, g_wl_inv_dz);
    g_wl_inv_2dr = sbp_convert_format(&old_fmt, new_fmt, g_wl_inv_2dr);
    g_wl_inv_2dz = sbp_convert_format(&old_fmt, new_fmt, g_wl_inv_2dz);
    g_wl_half    = sbp_convert_format(&old_fmt, new_fmt, g_wl_half);
    g_wl_gm1     = sbp_convert_format(&old_fmt, new_fmt, g_wl_gm1);
    g_wl_cmag    = sbp_convert_format(&old_fmt, new_fmt, g_wl_cmag);
    g_ctx.fmt = *new_fmt;
    g_ctx.rebases++;
    pm_sync_scales(&g_ctx.fmt);
}

static void pm_init_constants(void) {
    const sbp_format_t *f = &g_ctx.fmt;
    pm_sync_scales(f);
    for (int i = 0; i < NR; i++) {
        g_wc_r[i]     = pm_off_encode(f, g_r[i]);
        g_wl_r[i]     = sbp_from_double(f, g_r[i], f->base.ln_base);
        g_wl_inv_r[i] = sbp_from_double(f, g_inv_r[i], f->base.ln_base);
        g_wl_vol[i]   = sbp_from_double(f, g_vol[i], f->base.ln_base);
    }
    for (int i = 0; i <= NR; i++) {
        g_wl_rf[i] = sbp_from_double(f, g_rf[i], f->base.ln_base);
    }
    g_wl_inv_dr  = sbp_from_double(f, 1.0 / PM_DR, f->base.ln_base);
    g_wl_inv_dz  = sbp_from_double(f, 1.0 / PM_DZ, f->base.ln_base);
    g_wl_inv_2dr = sbp_from_double(f, 0.5 / PM_DR, f->base.ln_base);
    g_wl_inv_2dz = sbp_from_double(f, 0.5 / PM_DZ, f->base.ln_base);
    g_wl_half    = sbp_from_double(f, 0.5, f->base.ln_base);
    g_wl_gm1     = sbp_from_double(f, PM_GM1, f->base.ln_base);
    g_wl_cmag    = sbp_from_double(f, PM_CMAG, f->base.ln_base);
}

/* ========================================================================= */
/* Polar16 (wr=16, wt=16) Vector Packing Helpers                             */
/* ========================================================================= */

static inline uint64_t pm_p16_encode(double x, double y) {
    double mag = sqrt(x * x + y * y);
    if (mag < 1e-12) mag = 1e-12;
    double lm = P16_RMIR + log(mag) * P16_RRDX;
    if (lm < 1.0) lm = 1.0;
    if (lm > 65535.0) lm = 65535.0;
    double ang = atan2(y, x);
    if (ang < 0.0) ang += PM_TWO_PI;
    uint64_t rho_w = (uint64_t)llround(lm) & 0xFFFFULL;
    uint64_t th_w  = (uint64_t)llround(ang * P16_ASCALE) & 0xFFFFULL;
    return sbp_polar_pack(P16_WR, P16_WT, rho_w, th_w);
}

static inline void pm_p16_decode(uint64_t pw, double *ox, double *oy) {
    sbp_polar_t p = sbp_polar_unpack(P16_WR, P16_WT, pw);
    double mag = exp(((double)p.rho - P16_RMIR) / P16_RRDX);
    double ang = (double)p.theta / P16_ASCALE;
    *ox = mag * cos(ang);
    *oy = mag * sin(ang);
}

/* ========================================================================= */
/* Monopole Self-Gravity M(<R) on Single Consistent (r, z) Coordinates       */
/* ========================================================================= */

static void compute_gravity(const float *rho_arr, float *gr_out, float *gz_out) {
    const double r_max = sqrt(2.0 * 2.0 + 1.0 * 1.0);
    const double dR = r_max / (double)NSHELL;
    double m_shell[NSHELL];
    double m_enc[NSHELL];
    for (int s = 0; s < NSHELL; s++) m_shell[s] = 0.0;

    for (int i = 0; i < NR; i++) {
        double r = g_r[i];
        double vol = g_vol[i];
        for (int j = 0; j < NZ; j++) {
            double z = g_z[j];
            double R = sqrt(r * r + z * z);
            int s = (int)(R / dR);
            if (s < 0) s = 0;
            if (s >= NSHELL) s = NSHELL - 1;
            m_shell[s] += (double)rho_arr[IDX(i, j)] * vol;
        }
    }

    double acc = 0.0;
    for (int s = 0; s < NSHELL; s++) {
        acc += m_shell[s];
        m_enc[s] = acc;
    }

    for (int i = 0; i < NR; i++) {
        double r = g_r[i];
        for (int j = 0; j < NZ; j++) {
            double z = g_z[j];
            double R2 = r * r + z * z;
            double R = sqrt(R2);
            int s = (int)(R / dR);
            if (s < 0) s = 0;
            if (s >= NSHELL) s = NSHELL - 1;
            double R_eff = sqrt(R2 + PM_EPS_R * PM_EPS_R);
            double gmag = -PM_G * m_enc[s] / (R_eff * R_eff * R_eff);
            gr_out[IDX(i, j)] = (float)(gmag * r);
            gz_out[IDX(i, j)] = (float)(gmag * z);
        }
    }
}

/* ========================================================================= */
/* Diagnostics & Stage Classification                                        */
/* ========================================================================= */

static void update_diagnostics(void) {
    double M = 0.0, rho_c = 0.0, T_c = 0.0, B_max = 0.0;
    double Pgas_sum = 0.0, Pmag_sum = 0.0;
    double divB_max = 0.0, vz_max = 0.0;

    for (int i = 0; i < NR; i++) {
        double vol = g_vol[i];
        double r = g_r[i];
        for (int j = 0; j < NZ; j++) {
            int idx = IDX(i, j);
            double rho = (double)g_rho[idx];
            double T = (double)g_temp[idx];
            double br = (double)g_Br[idx];
            double bz = (double)g_Bz[idx];
            double bp = (double)g_Bphi[idx];
            double vz = fabs((double)g_vz[idx]);
            double bmag = sqrt(br * br + bz * bz + bp * bp);
            double pgas = rho * T / PM_T_SCALE_K;
            double pmag = 0.5 * PM_CMAG * (br * br + bz * bz + bp * bp);

            M += rho * vol;
            Pgas_sum += pgas * vol;
            Pmag_sum += pmag * vol;
            if (i <= 2 && j >= NZ / 2 - 2 && j <= NZ / 2 + 1) {
                if (rho > rho_c) rho_c = rho;
                if (T > T_c) T_c = T;
            }
            if (bmag > B_max) B_max = bmag;
            if (vz > vz_max) vz_max = vz;

            if (i > 0 && i < NR - 1 && j > 0 && j < NZ - 1) {
                double d_rBr = (g_r[i + 1] * g_Br[IDX(i + 1, j)] - g_r[i - 1] * g_Br[IDX(i - 1, j)]) / (2.0 * PM_DR);
                double d_Bz  = (g_Bz[IDX(i, j + 1)] - g_Bz[IDX(i, j - 1)]) / (2.0 * PM_DZ);
                double divB = fabs(d_rBr / r + d_Bz) * PM_DR;
                if (divB > divB_max) divB_max = divB;
            }
        }
    }

    double divB_rel = (B_max > 1e-8) ? (divB_max / B_max) : 0.0;
    double dm_pct = (g_M0 > 0.0) ? (100.0 * (M - g_M0) / g_M0) : 0.0;
    double beta = (Pmag_sum > 1e-12) ? (Pgas_sum / Pmag_sum) : 1.0e6;

    /* Honest physical stage classification */
    int stage = 0; /* 0 = Isothermal Collapse */
    if (g_mass_msun < 0.6 && rho_c < g_rho0_core * 1.4 && g_step_count > 10) {
        stage = 4; /* Sub-Jeans Equilibrium / Oscillation */
    } else if (T_c >= 45.0 || rho_c >= g_rho0_core * 4.5) {
        stage = 3; /* Hot Core / Ignition */
    } else if (vz_max >= 0.45 && beta < 10.0) {
        stage = 2; /* Magnetized Disk / Bipolar Jet */
    } else if (rho_c >= g_rho0_core * 1.6 || T_c >= g_t0_k * 1.25) {
        stage = 1; /* First Hydrostatic Core / Adiabatic */
    }

    g_diag[0]  = (float)g_t;
    g_diag[1]  = (float)rho_c;
    g_diag[2]  = (float)T_c;
    g_diag[3]  = (float)B_max;
    g_diag[4]  = (float)divB_rel;
    g_diag[5]  = (float)dm_pct;
    g_diag[6]  = (float)beta;
    g_diag[7]  = (float)stage;
    g_diag[8]  = (float)g_step_count;
    g_diag[9]  = (float)g_ctx.rebases;
    g_diag[10] = (float)g_ctx.ops;
    g_diag[11] = (float)g_dt;
    g_diag[12] = (float)(g_M0 > 0.0 ? M / g_M0 : 1.0);
    g_diag[13] = (float)(Pgas_sum > 1e-12 ? Pmag_sum / Pgas_sum : 0.0);
    g_diag[14] = (float)vz_max;
    g_diag[15] = (float)g_engine;
}

/* ========================================================================= */
/* Export SBP offset words -> Float32 buffers for JS visualization           */
/* ========================================================================= */

static void sync_sbp_to_floats(void) {
    const sbp_format_t *f = &g_ctx.fmt;
    for (int k = 0; k < NCELLS; k++) {
        double rho  = pm_off_decode(f, g_w_rho[k]);
        double vr   = pm_off_decode(f, g_w_vr[k]);
        double vz   = pm_off_decode(f, g_w_vz[k]);
        double vphi = pm_off_decode(f, g_w_vphi[k]);
        double br   = pm_off_decode(f, g_w_br[k]);
        double bz   = pm_off_decode(f, g_w_bz[k]);
        double bp   = pm_off_decode(f, g_w_bphi[k]);
        double eint = pm_off_decode(f, g_w_eint[k]);
        if (rho < PM_RHO_FLOOR) rho = PM_RHO_FLOOR;
        double p = PM_GM1 * (eint > 0.0 ? eint : 0.0);
        double T = (p / rho) * PM_T_SCALE_K;
        if (T < PM_TEMP_FLOOR * PM_T_SCALE_K) T = PM_TEMP_FLOOR * PM_T_SCALE_K;

        g_rho[k]  = (float)rho;
        g_vr[k]   = (float)vr;
        g_vz[k]   = (float)vz;
        g_vphi[k] = (float)vphi;
        g_Br[k]   = (float)br;
        g_Bz[k]   = (float)bz;
        g_Bphi[k] = (float)bp;
        g_temp[k] = (float)T;
    }
}

/* ========================================================================= */
/* Initialization (Single Consistent z Coordinate)                           */
/* ========================================================================= */

PM_EXPORT("init_sim")
void init_sim(int32_t engine, float mass_msun, float t0_k, float omega0, float b0_mg) {
    if (engine < 0 || engine > 2) engine = 0;
    g_engine = engine;
    g_step_count = 0;
    g_t = 0.0;
    g_dt = 0.002;
    g_mass_msun = (double)mass_msun;
    g_t0_k = (double)(t0_k > 1.0f ? t0_k : 1.0f);
    g_omega0 = (double)omega0;
    g_b0_mg = (double)(b0_mg >= 0.0f ? b0_mg : 0.0f);

    /* Single consistent coordinate geometry */
    for (int i = 0; i < NR; i++) {
        g_r[i] = ((double)i + 0.5) * PM_DR;
        g_inv_r[i] = 1.0 / g_r[i];
        g_vol[i] = PM_TWO_PI * g_r[i] * PM_DR * PM_DZ;
        g_rf[i] = (double)i * PM_DR;
    }
    g_rf[NR] = (double)NR * PM_DR;
    for (int j = 0; j < NZ; j++) {
        g_z[j] = ((double)j - 0.5 * (double)(NZ - 1)) * PM_DZ;
    }

    /* Core density scaled to mass_msun (Bonnor-Ebert-like profile) */
    g_rho0_core = 1.2 * (g_mass_msun > 0.05 ? g_mass_msun : 0.05);
    double T_code = g_t0_k / PM_T_SCALE_K;
    double B0 = g_b0_mg;
    double r_core = 0.52;

    double M_init = 0.0;
    for (int i = 0; i < NR; i++) {
        double r = g_r[i];
        double vol = g_vol[i];
        for (int j = 0; j < NZ; j++) {
            double z = g_z[j];
            int idx = IDX(i, j);
            double R2 = r * r + z * z;
            double rho = g_rho0_core / (1.0 + R2 / (r_core * r_core)) + 0.08 * g_rho0_core;
            double vphi = g_omega0 * r * exp(-R2 / (1.2 * 1.2));
            double aphi = 0.5 * B0 * r;
            double br = 0.0;
            double bz = B0;
            double bphi = 0.0;
            double p = rho * T_code;
            double eint = p / PM_GM1;

            g_rho[idx]  = (float)rho;
            g_vr[idx]   = 0.0f;
            g_vz[idx]   = 0.0f;
            g_vphi[idx] = (float)vphi;
            g_Br[idx]   = (float)br;
            g_Bz[idx]   = (float)bz;
            g_Bphi[idx] = (float)bphi;
            g_temp[idx] = (float)(T_code * PM_T_SCALE_K);

            g_f_aphi[idx] = (float)aphi;
            g_f_eint[idx] = (float)eint;
            g_f_br[idx]   = (float)br;
            g_f_bz[idx]   = (float)bz;

            M_init += rho * vol;
        }
    }
    g_M0 = M_init;

    /* Initialize SBP context */
    g_ctx.ops = 0;
    g_ctx.rebases = 0;
    g_need_rebase = false;
    if (engine == 0) {
        g_ctx.fmt = sbp_make_format(SBP_32, SBP_BASE_E);
        pm_init_constants();
    } else if (engine == 1) {
        sbp_format_t b16 = sbp_make_format(SBP_16, SBP_BASE_E);
        g_ctx.fmt = sbp_scale_format(&b16, 2ULL);
        pm_init_constants();
    } else {
        g_ctx.fmt = sbp_make_format(SBP_32, SBP_BASE_E);
    }

    if (engine != 2) {
        const sbp_format_t *f = &g_ctx.fmt;
        for (int k = 0; k < NCELLS; k++) {
            g_w_rho[k]  = pm_off_encode(f, (double)g_rho[k]);
            g_w_vr[k]   = pm_off_encode(f, (double)g_vr[k]);
            g_w_vz[k]   = pm_off_encode(f, (double)g_vz[k]);
            g_w_vphi[k] = pm_off_encode(f, (double)g_vphi[k]);
            g_w_aphi[k] = pm_off_encode(f, (double)g_f_aphi[k]);
            g_w_bphi[k] = pm_off_encode(f, (double)g_Bphi[k]);
            g_w_eint[k] = pm_off_encode(f, (double)g_f_eint[k]);
            g_w_br[k]   = pm_off_encode(f, (double)g_Br[k]);
            g_w_bz[k]   = pm_off_encode(f, (double)g_Bz[k]);
        }
    }

    update_diagnostics();
}

/* ========================================================================= */
/* Engine 2: IEEE 754 Float Reference Step                                   */
/* ========================================================================= */

static void step_ieee32(void) {
    /* 1. Compute B = curl(A_phi) so div(B) == 0 structurally */
    for (int i = 0; i < NR; i++) {
        double inv_r = g_inv_r[i];
        for (int j = 0; j < NZ; j++) {
            int idx = IDX(i, j);
            double dAdz = (j == 0) ? (g_f_aphi[IDX(i, 1)] - g_f_aphi[IDX(i, 0)]) / PM_DZ
                        : (j == NZ - 1) ? (g_f_aphi[IDX(i, NZ - 1)] - g_f_aphi[IDX(i, NZ - 2)]) / PM_DZ
                        : (g_f_aphi[IDX(i, j + 1)] - g_f_aphi[IDX(i, j - 1)]) / (2.0 * PM_DZ);
            g_f_br[idx] = (float)(-dAdz);

            double d_rA_dr;
            if (i == 0) {
                d_rA_dr = (g_r[1] * g_f_aphi[IDX(1, j)] + g_r[0] * g_f_aphi[IDX(0, j)]) / PM_DR;
                g_f_bz[idx] = (float)(2.0 * g_f_aphi[IDX(0, j)] * inv_r);
                (void)d_rA_dr;
            } else if (i == NR - 1) {
                d_rA_dr = (g_r[NR - 1] * g_f_aphi[IDX(NR - 1, j)] - g_r[NR - 2] * g_f_aphi[IDX(NR - 2, j)]) / PM_DR;
                g_f_bz[idx] = (float)(d_rA_dr * inv_r);
            } else {
                d_rA_dr = (g_r[i + 1] * g_f_aphi[IDX(i + 1, j)] - g_r[i - 1] * g_f_aphi[IDX(i - 1, j)]) / (2.0 * PM_DR);
                g_f_bz[idx] = (float)(d_rA_dr * inv_r);
            }
        }
    }

    /* 2. Self-gravity M(<R) */
    compute_gravity(g_rho, g_f_gr, g_f_gz);

    /* 3. Adaptive CFL timestep */
    double vmax = 0.05;
    for (int k = 0; k < NCELLS; k++) {
        double rho = (double)g_rho[k];
        if (rho < PM_RHO_FLOOR) rho = PM_RHO_FLOOR;
        double p = PM_GM1 * (double)g_f_eint[k];
        double cs2 = (p > 0.0) ? PM_GAMMA * p / rho : 0.01;
        double b2 = (double)g_f_br[k] * g_f_br[k] + (double)g_f_bz[k] * g_f_bz[k] + (double)g_Bphi[k] * g_Bphi[k];
        double va2 = PM_CMAG * b2 / rho;
        double cf = sqrt(cs2 + va2);
        double vmag = sqrt((double)g_vr[k] * g_vr[k] + (double)g_vz[k] * g_vz[k] + (double)g_vphi[k] * g_vphi[k]);
        if (vmag + cf > vmax) vmax = vmag + cf;
    }
    double dt = PM_CFL * (PM_DR < PM_DZ ? PM_DR : PM_DZ) / vmax;
    if (dt > 0.008) dt = 0.008;
    if (dt < 1e-4) dt = 1e-4;
    g_dt = dt;

    /* 4. Upwind donor-cell continuity equation (exact face flux conservation) */
    for (int k = 0; k < NCELLS; k++) g_f_rho_n[k] = g_rho[k];
    for (int i = 0; i < NR - 1; i++) {
        double area_r = g_rf[i + 1] * PM_DZ;
        double inv_vr = 1.0 / (g_r[i] * PM_DR * PM_DZ);
        double inv_vl = 1.0 / (g_r[i + 1] * PM_DR * PM_DZ);
        for (int j = 0; j < NZ; j++) {
            int l = IDX(i, j);
            int r = IDX(i + 1, j);
            double vf = 0.5 * ((double)g_vr[l] + (double)g_vr[r]);
            double flx = (vf >= 0.0 ? (double)g_rho[l] : (double)g_rho[r]) * vf * area_r * dt;
            g_f_rho_n[l] -= (float)(flx * inv_vr);
            g_f_rho_n[r] += (float)(flx * inv_vl);
        }
    }
    for (int i = 0; i < NR; i++) {
        double inv_dz = 1.0 / PM_DZ;
        for (int j = 0; j < NZ - 1; j++) {
            int l = IDX(i, j);
            int r = IDX(i, j + 1);
            double vf = 0.5 * ((double)g_vz[l] + (double)g_vz[r]);
            double flx = (vf >= 0.0 ? (double)g_rho[l] : (double)g_rho[r]) * vf * inv_dz * dt;
            g_f_rho_n[l] -= (float)flx;
            g_f_rho_n[r] += (float)flx;
        }
    }
    for (int k = 0; k < NCELLS; k++) {
        if (g_f_rho_n[k] < (float)PM_RHO_FLOOR) g_f_rho_n[k] = (float)PM_RHO_FLOOR;
    }

    /* 5. Momentum, Lorentz (J x B), induction (A_phi, B_phi), adiabatic energy */
    for (int i = 0; i < NR; i++) {
        double r = g_r[i];
        double inv_r = g_inv_r[i];
        for (int j = 0; j < NZ; j++) {
            int idx = IDX(i, j);
            double rho = (double)g_rho[idx];
            if (rho < PM_RHO_FLOOR) rho = PM_RHO_FLOOR;
            double inv_rho = 1.0 / rho;
            double vr = g_vr[idx], vz = g_vz[idx], vphi = g_vphi[idx];
            double br = g_f_br[idx], bz = g_f_bz[idx], bp = g_Bphi[idx];

            int im = (i > 0) ? i - 1 : 0;
            int ip = (i < NR - 1) ? i + 1 : NR - 1;
            int jm = (j > 0) ? j - 1 : 0;
            int jp = (j < NZ - 1) ? j + 1 : NZ - 1;
            double span_r = (double)(ip - im) * PM_DR;
            double span_z = (double)(jp - jm) * PM_DZ;

            double p_im = PM_GM1 * g_f_eint[IDX(im, j)];
            double p_ip = PM_GM1 * g_f_eint[IDX(ip, j)];
            double p_jm = PM_GM1 * g_f_eint[IDX(i, jm)];
            double p_jp = PM_GM1 * g_f_eint[IDX(i, jp)];
            double dpdr = (p_ip - p_im) / span_r;
            double dpdz = (p_jp - p_jm) / span_z;

            /* Current J = curl(B) */
            double dBrdz = (g_f_br[IDX(i, jp)] - g_f_br[IDX(i, jm)]) / span_z;
            double dBzdr = (g_f_bz[IDX(ip, j)] - g_f_bz[IDX(im, j)]) / span_r;
            double jphi = dBrdz - dBzdr;
            double jr = -(g_Bphi[IDX(i, jp)] - g_Bphi[IDX(i, jm)]) / span_z;
            double jz = (g_r[ip] * g_Bphi[IDX(ip, j)] - g_r[im] * g_Bphi[IDX(im, j)]) / (span_r * r);

            double fr = PM_CMAG * (jphi * bz - jz * bp);
            double fz = PM_CMAG * (jr * bp - jphi * br);
            double fphi = PM_CMAG * (jz * br - jr * bz);

            /* Simple upwind velocity advection */
            double dvr_dr = (vr >= 0.0) ? (vr - g_vr[IDX(im, j)]) / PM_DR : (g_vr[IDX(ip, j)] - vr) / PM_DR;
            double dvr_dz = (vz >= 0.0) ? (vr - g_vr[IDX(i, jm)]) / PM_DZ : (g_vr[IDX(i, jp)] - vr) / PM_DZ;
            double dvz_dr = (vr >= 0.0) ? (vz - g_vz[IDX(im, j)]) / PM_DR : (g_vz[IDX(ip, j)] - vz) / PM_DR;
            double dvz_dz = (vz >= 0.0) ? (vz - g_vz[IDX(i, jm)]) / PM_DZ : (g_vz[IDX(i, jp)] - vz) / PM_DZ;
            double dvp_dr = (vr >= 0.0) ? (vphi - g_vphi[IDX(im, j)]) / PM_DR : (g_vphi[IDX(ip, j)] - vphi) / PM_DR;
            double dvp_dz = (vz >= 0.0) ? (vphi - g_vphi[IDX(i, jm)]) / PM_DZ : (g_vphi[IDX(i, jp)] - vphi) / PM_DZ;

            /* Laplacians for small stabilizing viscosity/resistivity */
            double lap_vr = (g_vr[IDX(ip, j)] - 2.0 * vr + g_vr[IDX(im, j)]) / (PM_DR * PM_DR)
                          + (g_vr[IDX(i, jp)] - 2.0 * vr + g_vr[IDX(i, jm)]) / (PM_DZ * PM_DZ);
            double lap_vz = (g_vz[IDX(ip, j)] - 2.0 * vz + g_vz[IDX(im, j)]) / (PM_DR * PM_DR)
                          + (g_vz[IDX(i, jp)] - 2.0 * vz + g_vz[IDX(i, jm)]) / (PM_DZ * PM_DZ);
            double lap_ap = (g_f_aphi[IDX(ip, j)] - 2.0 * g_f_aphi[idx] + g_f_aphi[IDX(im, j)]) / (PM_DR * PM_DR)
                          + (g_f_aphi[IDX(i, jp)] - 2.0 * g_f_aphi[idx] + g_f_aphi[IDX(i, jm)]) / (PM_DZ * PM_DZ);

            double avr = -vr * dvr_dr - vz * dvr_dz + vphi * vphi * inv_r - dpdr * inv_rho + g_f_gr[idx] + fr * inv_rho + PM_NU * lap_vr;
            double avz = -vr * dvz_dr - vz * dvz_dz - dpdz * inv_rho + g_f_gz[idx] + fz * inv_rho + PM_NU * lap_vz;
            double avp = -vr * dvp_dr - vz * dvp_dz - vr * vphi * inv_r + fphi * inv_rho;

            double vr_n = vr + dt * avr;
            double vz_n = vz + dt * avz;
            double vp_n = vphi + dt * avp;
            if (i == NR - 1 && vr_n > 0.0) vr_n = 0.0;
            if (j == 0 && vz_n < 0.0) vz_n = 0.0;
            if (j == NZ - 1 && vz_n > 0.0) vz_n = 0.0;
            if (vr_n > 4.0) vr_n = 4.0;
            if (vr_n < -4.0) vr_n = -4.0;
            if (vz_n > 4.0) vz_n = 4.0;
            if (vz_n < -4.0) vz_n = -4.0;
            if (vp_n > 4.0) vp_n = 4.0;
            if (vp_n < -4.0) vp_n = -4.0;

            g_f_vr_n[idx]   = (float)vr_n;
            g_f_vz_n[idx]   = (float)vz_n;
            g_f_vphi_n[idx] = (float)vp_n;

            /* Induction: dA_phi/dt = v_z B_r - v_r B_z + eta lap(A_phi) */
            double dAdt = vz * br - vr * bz + PM_ETA * lap_ap;
            g_f_aphi_n[idx] = (float)(g_f_aphi[idx] + dt * dAdt);

            /* Toroidal B_phi winding */
            double dbp_dr = (g_vphi[IDX(ip, j)] * g_f_br[IDX(ip, j)] - g_vphi[IDX(im, j)] * g_f_br[IDX(im, j)]) / span_r
                          - (g_vr[IDX(ip, j)] * g_Bphi[IDX(ip, j)] - g_vr[IDX(im, j)] * g_Bphi[IDX(im, j)]) / span_r;
            double dbp_dz = (g_vphi[IDX(i, jp)] * g_f_bz[IDX(i, jp)] - g_vphi[IDX(i, jm)] * g_f_bz[IDX(i, jm)]) / span_z
                          - (g_vz[IDX(i, jp)] * g_Bphi[IDX(i, jp)] - g_vz[IDX(i, jm)] * g_Bphi[IDX(i, jm)]) / span_z;
            double lap_bp = (g_Bphi[IDX(ip, j)] - 2.0 * bp + g_Bphi[IDX(im, j)]) / (PM_DR * PM_DR)
                          + (g_Bphi[IDX(i, jp)] - 2.0 * bp + g_Bphi[IDX(i, jm)]) / (PM_DZ * PM_DZ);
            g_f_bphi_n[idx] = (float)(bp + dt * (dbp_dr + dbp_dz + PM_ETA * lap_bp));

            /* Adiabatic internal energy: de/dt + div(e v) = -P div(v) */
            double divv = (g_r[ip] * g_vr[IDX(ip, j)] - g_r[im] * g_vr[IDX(im, j)]) / (span_r * r)
                        + (g_vz[IDX(i, jp)] - g_vz[IDX(i, jm)]) / span_z;
            double e = g_f_eint[idx];
            double dedr = (vr >= 0.0) ? (e - g_f_eint[IDX(im, j)]) / PM_DR : (g_f_eint[IDX(ip, j)] - e) / PM_DR;
            double dedz = (vz >= 0.0) ? (e - g_f_eint[IDX(i, jm)]) / PM_DZ : (g_f_eint[IDX(i, jp)] - e) / PM_DZ;
            double e_n = e + dt * (-vr * dedr - vz * dedz - PM_GAMMA * e * divv);
            double e_floor = PM_TEMP_FLOOR * g_f_rho_n[idx] / PM_GM1;
            if (e_n < e_floor) e_n = e_floor;
            g_f_eint_n[idx] = (float)e_n;
        }
    }

    for (int k = 0; k < NCELLS; k++) {
        g_rho[k]    = g_f_rho_n[k];
        g_vr[k]     = g_f_vr_n[k];
        g_vz[k]     = g_f_vz_n[k];
        g_vphi[k]   = g_f_vphi_n[k];
        g_f_aphi[k] = g_f_aphi_n[k];
        g_Bphi[k]   = g_f_bphi_n[k];
        g_f_eint[k] = g_f_eint_n[k];
        g_Br[k]     = g_f_br[k];
        g_Bz[k]     = g_f_bz[k];
        double rho = (double)g_rho[k];
        double p = PM_GM1 * (double)g_f_eint[k];
        g_temp[k] = (float)((p / rho) * PM_T_SCALE_K);
    }
}

/* ========================================================================= */
/* Engines 0 & 1: Real SBP32 & Polar16 MHD Step (sdk/c/sbp.h ONLY)           */
/* ========================================================================= */

static void step_sbp(bool use_polar16) {
    pm_sbp_ctx_t *ctx = &g_ctx;
    const sbp_format_t *f = &ctx->fmt;

    /* Rebase cleanly if any persistent word is nearing 70% of range or a previous op rebased */
    uint64_t thresh_d = ((f->largest_pos - f->msb) * 7ULL) / 10ULL;
    bool need_rebase = g_need_rebase;
    g_need_rebase = false;
    if (!need_rebase) {
        for (int k = 0; k < NCELLS; k++) {
            uint64_t w = g_w_rho[k];
            if (sbp_classify(f, w) == SBP_CLS_FINITE_POS && (w - f->msb) > thresh_d) { need_rebase = true; break; }
            uint64_t we = g_w_eint[k];
            if (sbp_classify(f, we) == SBP_CLS_FINITE_POS && (we - f->msb) > thresh_d) { need_rebase = true; break; }
        }
    }
    if (need_rebase && f->base.scale_num < 1024 * f->base.scale_den) {
        sbp_format_t nf = sbp_scale_format(f, 2ULL);
        pm_rebase_all(&nf);
        f = &ctx->fmt;
    }

    /* 1. Compute B = curl(A_phi) in pure SBP arithmetic */
    for (int i = 0; i < NR; i++) {
        for (int j = 0; j < NZ; j++) {
            int idx = IDX(i, j);
            uint64_t dAdz;
            if (j == 0) {
                dAdz = pm_mul_c(ctx, pm_sub(ctx, g_w_aphi[IDX(i, 1)], g_w_aphi[IDX(i, 0)]), g_wl_inv_dz);
            } else if (j == NZ - 1) {
                dAdz = pm_mul_c(ctx, pm_sub(ctx, g_w_aphi[IDX(i, NZ - 1)], g_w_aphi[IDX(i, NZ - 2)]), g_wl_inv_dz);
            } else {
                dAdz = pm_mul_c(ctx, pm_sub(ctx, g_w_aphi[IDX(i, j + 1)], g_w_aphi[IDX(i, j - 1)]), g_wl_inv_2dz);
            }
            g_w_br[idx] = sbp_neg(f, dAdz);

            uint64_t bz_w;
            if (i == 0) {
                uint64_t two_a = pm_add(ctx, g_w_aphi[IDX(0, j)], g_w_aphi[IDX(0, j)]);
                bz_w = pm_mul_c(ctx, two_a, g_wl_inv_r[0]);
            } else if (i == NR - 1) {
                uint64_t ra_hi = pm_mul_c(ctx, g_w_aphi[IDX(NR - 1, j)], g_wl_r[NR - 1]);
                uint64_t ra_lo = pm_mul_c(ctx, g_w_aphi[IDX(NR - 2, j)], g_wl_r[NR - 2]);
                bz_w = pm_mul_c(ctx, pm_mul_c(ctx, pm_sub(ctx, ra_hi, ra_lo), g_wl_inv_dr), g_wl_inv_r[NR - 1]);
            } else {
                uint64_t ra_hi = pm_mul_c(ctx, g_w_aphi[IDX(i + 1, j)], g_wl_r[i + 1]);
                uint64_t ra_lo = pm_mul_c(ctx, g_w_aphi[IDX(i - 1, j)], g_wl_r[i - 1]);
                bz_w = pm_mul_c(ctx, pm_mul_c(ctx, pm_sub(ctx, ra_hi, ra_lo), g_wl_inv_2dr), g_wl_inv_r[i]);
            }
            g_w_bz[idx] = bz_w;
        }
    }

    /* Decode rho, B for gravity & CFL scan (boundary reads) */
    for (int k = 0; k < NCELLS; k++) {
        g_rho[k] = (float)pm_off_decode_fast(f, g_w_rho[k]);
        if (g_rho[k] < (float)PM_RHO_FLOOR) g_rho[k] = (float)PM_RHO_FLOOR;
        g_f_br[k] = (float)pm_off_decode_fast(f, g_w_br[k]);
        g_f_bz[k] = (float)pm_off_decode_fast(f, g_w_bz[k]);
        g_w_p[k] = pm_mul_c(ctx, g_w_eint[k], g_wl_gm1);
    }

    /* 2. Self-gravity M(<R) */
    compute_gravity(g_rho, g_f_gr, g_f_gz);

    /* 3. Adaptive CFL timestep */
    double vmax = 0.05;
    for (int k = 0; k < NCELLS; k++) {
        double rho = (double)g_rho[k];
        uint64_t w_p_over_rho = pm_div(ctx, g_w_p[k], g_w_rho[k]);
        double p_over_rho = pm_off_decode_fast(f, w_p_over_rho);
        double cs2 = (p_over_rho > 0.0) ? PM_GAMMA * p_over_rho : 0.01;
        double bp = pm_off_decode_fast(f, g_w_bphi[k]);
        double b2 = (double)g_f_br[k] * g_f_br[k] + (double)g_f_bz[k] * g_f_bz[k] + bp * bp;
        double va2 = PM_CMAG * b2 / rho;
        double cf = sqrt(cs2 + va2);
        double vr = pm_off_decode_fast(f, g_w_vr[k]);
        double vz = pm_off_decode_fast(f, g_w_vz[k]);
        double vp = pm_off_decode_fast(f, g_w_vphi[k]);
        double vmag = sqrt(vr * vr + vz * vz + vp * vp);
        if (vmag + cf > vmax) vmax = vmag + cf;
    }
    double dt = PM_CFL * (PM_DR < PM_DZ ? PM_DR : PM_DZ) / vmax;
    if (dt > 0.008) dt = 0.008;
    if (dt < 1e-4) dt = 1e-4;
    g_dt = dt;
    uint64_t wl_dt         = sbp_from_double(f, dt, f->base.ln_base);
    uint64_t wl_dt_inv_dr  = sbp_from_double(f, dt / PM_DR, f->base.ln_base);
    uint64_t wl_dt_inv_dz  = sbp_from_double(f, dt / PM_DZ, f->base.ln_base);
    uint64_t wl_dt_inv_2dr = sbp_from_double(f, 0.5 * dt / PM_DR, f->base.ln_base);
    uint64_t wl_dt_inv_2dz = sbp_from_double(f, 0.5 * dt / PM_DZ, f->base.ln_base);
    uint64_t wl_dt_nu_dr2  = sbp_from_double(f, PM_NU * dt / (PM_DR * PM_DR), f->base.ln_base);
    uint64_t wl_dt_nu_dz2  = sbp_from_double(f, PM_NU * dt / (PM_DZ * PM_DZ), f->base.ln_base);
    uint64_t wl_dt_eta_dr2 = sbp_from_double(f, PM_ETA * dt / (PM_DR * PM_DR), f->base.ln_base);
    uint64_t wl_dt_eta_dz2 = sbp_from_double(f, PM_ETA * dt / (PM_DZ * PM_DZ), f->base.ln_base);
    uint64_t wl_gamma      = sbp_from_double(f, PM_GAMMA, f->base.ln_base);
    uint64_t wl_dt_cmag    = sbp_from_double(f, PM_CMAG * dt, f->base.ln_base);
    uint64_t w_rho_floor   = pm_off_encode(f, PM_RHO_FLOOR);

    /* 4. Upwind donor-cell continuity in pure SBP offset+log arithmetic */
    for (int k = 0; k < NCELLS; k++) g_w_rho_n[k] = g_w_rho[k];
    for (int i = 0; i < NR - 1; i++) {
        uint64_t wl_f_l = sbp_from_double(f, g_rf[i + 1] * dt / (g_r[i] * PM_DR), f->base.ln_base);
        uint64_t wl_f_r = sbp_from_double(f, g_rf[i + 1] * dt / (g_r[i + 1] * PM_DR), f->base.ln_base);
        for (int j = 0; j < NZ; j++) {
            int l = IDX(i, j);
            int r = IDX(i + 1, j);
            uint64_t vf = pm_mul_c(ctx, pm_add(ctx, g_w_vr[l], g_w_vr[r]), g_wl_half);
            bool pos = sbp_classify(f, vf) == SBP_CLS_FINITE_POS;
            uint64_t rho_up = pos ? g_w_rho[l] : g_w_rho[r];
            uint64_t flx = pm_mul(ctx, rho_up, vf);
            g_w_rho_n[l] = pm_sub(ctx, g_w_rho_n[l], pm_mul_c(ctx, flx, wl_f_l));
            g_w_rho_n[r] = pm_add(ctx, g_w_rho_n[r], pm_mul_c(ctx, flx, wl_f_r));
        }
    }
    for (int i = 0; i < NR; i++) {
        for (int j = 0; j < NZ - 1; j++) {
            int l = IDX(i, j);
            int r = IDX(i, j + 1);
            uint64_t vf = pm_mul_c(ctx, pm_add(ctx, g_w_vz[l], g_w_vz[r]), g_wl_half);
            bool pos = sbp_classify(f, vf) == SBP_CLS_FINITE_POS;
            uint64_t rho_up = pos ? g_w_rho[l] : g_w_rho[r];
            uint64_t flx = pm_mul_c(ctx, pm_mul(ctx, rho_up, vf), wl_dt_inv_dz);
            g_w_rho_n[l] = pm_sub(ctx, g_w_rho_n[l], flx);
            g_w_rho_n[r] = pm_add(ctx, g_w_rho_n[r], flx);
        }
    }
    for (int k = 0; k < NCELLS; k++) {
        sbp_class_t c = sbp_classify(f, g_w_rho_n[k]);
        if (c != SBP_CLS_FINITE_POS || g_w_rho_n[k] < w_rho_floor) {
            g_w_rho_n[k] = w_rho_floor;
        }
    }

    /* 5. Momentum, Lorentz (J x B), induction (A_phi, B_phi), adiabatic energy
     *    with dt pre-multiplied into finite-difference factors to avoid intermediate overflow. */
    for (int i = 0; i < NR; i++) {
        uint64_t wl_ir = g_wl_inv_r[i];
        uint64_t wl_dt_ir = sbp_from_double(f, dt * g_inv_r[i], f->base.ln_base);
        for (int j = 0; j < NZ; j++) {
            int idx = IDX(i, j);
            int im = (i > 0) ? i - 1 : 0;
            int ip = (i < NR - 1) ? i + 1 : NR - 1;
            int jm = (j > 0) ? j - 1 : 0;
            int jp = (j < NZ - 1) ? j + 1 : NZ - 1;
            uint64_t wl_sr_dt = (ip - im == 2) ? wl_dt_inv_2dr : wl_dt_inv_dr;
            uint64_t wl_sz_dt = (jp - jm == 2) ? wl_dt_inv_2dz : wl_dt_inv_dz;

            uint64_t w_rho   = g_w_rho[idx];
            uint64_t wl_irho = pm_log_recip(ctx, pm_log_from_off(f, w_rho));
            uint64_t w_vr    = g_w_vr[idx];
            uint64_t w_vz    = g_w_vz[idx];
            uint64_t w_vp    = g_w_vphi[idx];
            uint64_t w_br    = g_w_br[idx];
            uint64_t w_bz    = g_w_bz[idx];
            uint64_t w_bp    = g_w_bphi[idx];
            uint64_t w_ap    = g_w_aphi[idx];

            /* dt * pressure gradient */
            uint64_t w_dt_dpdr = pm_mul_c(ctx, pm_sub(ctx, g_w_p[IDX(ip, j)], g_w_p[IDX(im, j)]), wl_sr_dt);
            uint64_t w_dt_dpdz = pm_mul_c(ctx, pm_sub(ctx, g_w_p[IDX(i, jp)], g_w_p[IDX(i, jm)]), wl_sz_dt);

            /* Current J = curl(B) (using dt-scaled differences for safety) */
            uint64_t w_dt_jphi = pm_sub(ctx,
                pm_mul_c(ctx, pm_sub(ctx, g_w_br[IDX(i, jp)], g_w_br[IDX(i, jm)]), wl_sz_dt),
                pm_mul_c(ctx, pm_sub(ctx, g_w_bz[IDX(ip, j)], g_w_bz[IDX(im, j)]), wl_sr_dt));
            uint64_t w_dt_jr = sbp_neg(f, pm_mul_c(ctx, pm_sub(ctx, g_w_bphi[IDX(i, jp)], g_w_bphi[IDX(i, jm)]), wl_sz_dt));
            uint64_t w_rbp_hi = pm_mul_c(ctx, g_w_bphi[IDX(ip, j)], g_wl_r[ip]);
            uint64_t w_rbp_lo = pm_mul_c(ctx, g_w_bphi[IDX(im, j)], g_wl_r[im]);
            uint64_t w_dt_jz = pm_mul_c(ctx, pm_mul_c(ctx, pm_sub(ctx, w_rbp_hi, w_rbp_lo), wl_sr_dt), wl_ir);

            /* dt * Lorentz force (J x B) */
            uint64_t w_dt_fr   = pm_mul_c(ctx, pm_sub(ctx, pm_mul(ctx, w_dt_jphi, w_bz), pm_mul(ctx, w_dt_jz, w_bp)), g_wl_cmag);
            uint64_t w_dt_fz   = pm_mul_c(ctx, pm_sub(ctx, pm_mul(ctx, w_dt_jr, w_bp),   pm_mul(ctx, w_dt_jphi, w_br)), g_wl_cmag);
            uint64_t w_dt_fphi = pm_mul_c(ctx, pm_sub(ctx, pm_mul(ctx, w_dt_jz, w_br),   pm_mul(ctx, w_dt_jr, w_bz)), g_wl_cmag);

            /* For Polar16: pack poloidal (B_r, B_z) and compute (dt*J_phi e_phi) x B via real sbp_polar_mul */
            if (use_polar16) {
                double br_d = pm_off_decode_fast(f, w_br);
                double bz_d = pm_off_decode_fast(f, w_bz);
                double jp_d = pm_off_decode_fast(f, w_dt_jphi) * PM_CMAG;
                if (fabs(jp_d) > 1e-10 && (br_d * br_d + bz_d * bz_d) > 1e-16) {
                    uint64_t p_b = pm_p16_encode(br_d, bz_d);
                    uint64_t p_j = pm_p16_encode(jp_d, 0.0);
                    uint64_t p_rot = sbp_polar_pack(P16_WR, P16_WT, (uint64_t)llround(P16_RMIR), 16384ULL);
                    uint64_t p_lor = sbp_polar_mul(P16_WR, P16_WT, sbp_polar_mul(P16_WR, P16_WT, p_b, p_rot), p_j);
                    double lor_r = 0.0, lor_z = 0.0;
                    pm_p16_decode(p_lor, &lor_r, &lor_z);
                    double f_r_tor = pm_off_decode_fast(f, pm_mul_c(ctx, pm_mul(ctx, w_dt_jz, w_bp), g_wl_cmag));
                    double f_z_tor = pm_off_decode_fast(f, pm_mul_c(ctx, pm_mul(ctx, w_dt_jr, w_bp), g_wl_cmag));
                    w_dt_fr = pm_off_encode(f, -lor_r - f_r_tor);
                    w_dt_fz = pm_off_encode(f, -lor_z + f_z_tor);
                    ctx->ops += 2;
                }
            }

            /* dt * upwind velocity advection */
            bool vr_pos = sbp_classify(f, w_vr) != SBP_CLS_FINITE_NEG;
            bool vz_pos = sbp_classify(f, w_vz) != SBP_CLS_FINITE_NEG;
            uint64_t w_dvr_dr = pm_mul_c(ctx, vr_pos ? pm_sub(ctx, w_vr, g_w_vr[IDX(im, j)]) : pm_sub(ctx, g_w_vr[IDX(ip, j)], w_vr), wl_dt_inv_dr);
            uint64_t w_dvr_dz = pm_mul_c(ctx, vz_pos ? pm_sub(ctx, w_vr, g_w_vr[IDX(i, jm)]) : pm_sub(ctx, g_w_vr[IDX(i, jp)], w_vr), wl_dt_inv_dz);
            uint64_t w_dvz_dr = pm_mul_c(ctx, vr_pos ? pm_sub(ctx, w_vz, g_w_vz[IDX(im, j)]) : pm_sub(ctx, g_w_vz[IDX(ip, j)], w_vz), wl_dt_inv_dr);
            uint64_t w_dvz_dz = pm_mul_c(ctx, vz_pos ? pm_sub(ctx, w_vz, g_w_vz[IDX(i, jm)]) : pm_sub(ctx, g_w_vz[IDX(i, jp)], w_vz), wl_dt_inv_dz);
            uint64_t w_dvp_dr = pm_mul_c(ctx, vr_pos ? pm_sub(ctx, w_vp, g_w_vphi[IDX(im, j)]) : pm_sub(ctx, g_w_vphi[IDX(ip, j)], w_vp), wl_dt_inv_dr);
            uint64_t w_dvp_dz = pm_mul_c(ctx, vz_pos ? pm_sub(ctx, w_vp, g_w_vphi[IDX(i, jm)]) : pm_sub(ctx, g_w_vphi[IDX(i, jp)], w_vp), wl_dt_inv_dz);

            /* dt * nu * laplacian(v) & dt * eta * laplacian(A_phi, B_phi) */
            uint64_t w_2vr = pm_add(ctx, w_vr, w_vr);
            uint64_t w_visc_vr = pm_add(ctx,
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_vr[IDX(ip, j)], g_w_vr[IDX(im, j)]), w_2vr), wl_dt_nu_dr2),
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_vr[IDX(i, jp)], g_w_vr[IDX(i, jm)]), w_2vr), wl_dt_nu_dz2));
            uint64_t w_2vz = pm_add(ctx, w_vz, w_vz);
            uint64_t w_visc_vz = pm_add(ctx,
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_vz[IDX(ip, j)], g_w_vz[IDX(im, j)]), w_2vz), wl_dt_nu_dr2),
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_vz[IDX(i, jp)], g_w_vz[IDX(i, jm)]), w_2vz), wl_dt_nu_dz2));
            uint64_t w_2ap = pm_add(ctx, w_ap, w_ap);
            uint64_t w_diff_ap = pm_add(ctx,
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_aphi[IDX(ip, j)], g_w_aphi[IDX(im, j)]), w_2ap), wl_dt_eta_dr2),
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_aphi[IDX(i, jp)], g_w_aphi[IDX(i, jm)]), w_2ap), wl_dt_eta_dz2));
            uint64_t w_2bp = pm_add(ctx, w_bp, w_bp);
            uint64_t w_diff_bp = pm_add(ctx,
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_bphi[IDX(ip, j)], g_w_bphi[IDX(im, j)]), w_2bp), wl_dt_eta_dr2),
                pm_mul_c(ctx, pm_sub(ctx, pm_add(ctx, g_w_bphi[IDX(i, jp)], g_w_bphi[IDX(i, jm)]), w_2bp), wl_dt_eta_dz2));

            uint64_t w_dt_cent = pm_mul_c(ctx, pm_mul(ctx, w_vp, w_vp), wl_dt_ir);
            uint64_t w_dt_gr   = pm_off_encode(f, (double)g_f_gr[idx] * dt);
            uint64_t w_dt_gz   = pm_off_encode(f, (double)g_f_gz[idx] * dt);

            uint64_t w_vr_n = pm_add(ctx, w_vr, pm_add(ctx,
                pm_add(ctx,
                    pm_sub(ctx, w_dt_cent, pm_add(ctx, pm_mul(ctx, w_vr, w_dvr_dr), pm_mul(ctx, w_vz, w_dvr_dz))),
                    pm_add(ctx, w_dt_gr, pm_mul_c(ctx, pm_sub(ctx, w_dt_fr, w_dt_dpdr), wl_irho))),
                w_visc_vr));

            uint64_t w_vz_n = pm_add(ctx, w_vz, pm_add(ctx,
                pm_add(ctx,
                    sbp_neg(f, pm_add(ctx, pm_mul(ctx, w_vr, w_dvz_dr), pm_mul(ctx, w_vz, w_dvz_dz))),
                    pm_add(ctx, w_dt_gz, pm_mul_c(ctx, pm_sub(ctx, w_dt_fz, w_dt_dpdz), wl_irho))),
                w_visc_vz));

            uint64_t w_vp_n = pm_add(ctx, w_vp, pm_add(ctx,
                sbp_neg(f, pm_add(ctx, pm_add(ctx, pm_mul(ctx, w_vr, w_dvp_dr), pm_mul(ctx, w_vz, w_dvp_dz)),
                                       pm_mul_c(ctx, pm_mul(ctx, w_vr, w_vp), wl_dt_ir))),
                pm_mul_c(ctx, w_dt_fphi, wl_irho)));

            /* Boundary & velocity cap */
            double vr_nd = pm_off_decode_fast(f, w_vr_n);
            double vz_nd = pm_off_decode_fast(f, w_vz_n);
            double vp_nd = pm_off_decode_fast(f, w_vp_n);
            if (!isfinite(vr_nd)) vr_nd = 0.0;
            if (!isfinite(vz_nd)) vz_nd = 0.0;
            if (!isfinite(vp_nd)) vp_nd = 0.0;
            if (i == NR - 1 && vr_nd > 0.0) vr_nd = 0.0;
            if (j == 0 && vz_nd < 0.0) vz_nd = 0.0;
            if (j == NZ - 1 && vz_nd > 0.0) vz_nd = 0.0;
            if (vr_nd > 4.0) vr_nd = 4.0;
            if (vr_nd < -4.0) vr_nd = -4.0;
            if (vz_nd > 4.0) vz_nd = 4.0;
            if (vz_nd < -4.0) vz_nd = -4.0;
            if (vp_nd > 4.0) vp_nd = 4.0;
            if (vp_nd < -4.0) vp_nd = -4.0;
            g_w_vr_n[idx]   = pm_off_encode(f, vr_nd);
            g_w_vz_n[idx]   = pm_off_encode(f, vz_nd);
            g_w_vphi_n[idx] = pm_off_encode(f, vp_nd);

            /* Induction: dA_phi = dt*(v_z B_r - v_r B_z) + dt*eta*lap(A_phi) */
            uint64_t w_da = pm_add(ctx,
                pm_mul_c(ctx, pm_sub(ctx, pm_mul(ctx, w_vz, w_br), pm_mul(ctx, w_vr, w_bz)), wl_dt),
                w_diff_ap);
            uint64_t w_ap_n = pm_add(ctx, w_ap, w_da);
            g_w_aphi_n[idx] = isfinite(pm_off_decode_fast(f, w_ap_n)) ? w_ap_n : w_ap;

            /* Toroidal B_phi winding */
            uint64_t w_dt_dbp_dr = pm_mul_c(ctx,
                pm_sub(ctx,
                    pm_sub(ctx, pm_mul(ctx, g_w_vphi[IDX(ip, j)], g_w_br[IDX(ip, j)]),
                                pm_mul(ctx, g_w_vphi[IDX(im, j)], g_w_br[IDX(im, j)])),
                    pm_sub(ctx, pm_mul(ctx, g_w_vr[IDX(ip, j)], g_w_bphi[IDX(ip, j)]),
                                pm_mul(ctx, g_w_vr[IDX(im, j)], g_w_bphi[IDX(im, j)]))),
                wl_sr_dt);
            uint64_t w_dt_dbp_dz = pm_mul_c(ctx,
                pm_sub(ctx,
                    pm_sub(ctx, pm_mul(ctx, g_w_vphi[IDX(i, jp)], g_w_bz[IDX(i, jp)]),
                                pm_mul(ctx, g_w_vphi[IDX(i, jm)], g_w_bz[IDX(i, jm)])),
                    pm_sub(ctx, pm_mul(ctx, g_w_vz[IDX(i, jp)], g_w_bphi[IDX(i, jp)]),
                                pm_mul(ctx, g_w_vz[IDX(i, jm)], g_w_bphi[IDX(i, jm)]))),
                wl_sz_dt);
            uint64_t w_bp_n = pm_add(ctx, w_bp, pm_add(ctx, pm_add(ctx, w_dt_dbp_dr, w_dt_dbp_dz), w_diff_bp));
            g_w_bphi_n[idx] = isfinite(pm_off_decode_fast(f, w_bp_n)) ? w_bp_n : w_bp;

            /* Adiabatic internal energy: de = -dt*v.grad(e) - dt*gamma*e*div(v) */
            uint64_t w_dt_divv = pm_add(ctx,
                pm_mul_c(ctx, pm_mul_c(ctx,
                    pm_sub(ctx, pm_mul_c(ctx, g_w_vr[IDX(ip, j)], g_wl_r[ip]),
                                pm_mul_c(ctx, g_w_vr[IDX(im, j)], g_wl_r[im])),
                    wl_sr_dt), wl_ir),
                pm_mul_c(ctx, pm_sub(ctx, g_w_vz[IDX(i, jp)], g_w_vz[IDX(i, jm)]), wl_sz_dt));
            uint64_t w_e = g_w_eint[idx];
            uint64_t w_dt_dedr = pm_mul_c(ctx, vr_pos ? pm_sub(ctx, w_e, g_w_eint[IDX(im, j)]) : pm_sub(ctx, g_w_eint[IDX(ip, j)], w_e), wl_dt_inv_dr);
            uint64_t w_dt_dedz = pm_mul_c(ctx, vz_pos ? pm_sub(ctx, w_e, g_w_eint[IDX(i, jm)]) : pm_sub(ctx, g_w_eint[IDX(i, jp)], w_e), wl_dt_inv_dz);
            uint64_t w_de = sbp_neg(f, pm_add(ctx,
                pm_add(ctx, pm_mul(ctx, w_vr, w_dt_dedr), pm_mul(ctx, w_vz, w_dt_dedz)),
                pm_mul_c(ctx, pm_mul(ctx, w_e, w_dt_divv), wl_gamma)));
            uint64_t w_e_n = pm_add(ctx, w_e, w_de);
            double e_nd = pm_off_decode_fast(f, w_e_n);
            double e_floor = PM_TEMP_FLOOR * pm_off_decode_fast(f, g_w_rho_n[idx]) / PM_GM1;
            if (!isfinite(e_nd) || e_nd < e_floor) w_e_n = pm_off_encode(f, e_floor);
            g_w_eint_n[idx] = w_e_n;
            (void)wl_dt_cmag;
        }
    }

    for (int k = 0; k < NCELLS; k++) {
        g_w_rho[k]  = g_w_rho_n[k];
        g_w_vr[k]   = g_w_vr_n[k];
        g_w_vz[k]   = g_w_vz_n[k];
        g_w_vphi[k] = g_w_vphi_n[k];
        g_w_aphi[k] = g_w_aphi_n[k];
        g_w_bphi[k] = g_w_bphi_n[k];
        g_w_eint[k] = g_w_eint_n[k];
    }

    sync_sbp_to_floats();
}

/* ========================================================================= */
/* Public WASM Exports                                                       */
/* ========================================================================= */

PM_EXPORT("step_sim")
void step_sim(void) {
    if (g_engine == 2) {
        step_ieee32();
    } else if (g_engine == 1) {
        step_sbp(true);
    } else {
        step_sbp(false);
    }
    g_t += g_dt;
    g_step_count++;
    update_diagnostics();
}

PM_EXPORT("get_nr")   int32_t get_nr(void)     { return NR; }
PM_EXPORT("get_nz")   int32_t get_nz(void)     { return NZ; }
PM_EXPORT("ptr_rho")  float  *ptr_rho(void)    { return g_rho; }
PM_EXPORT("ptr_vr")   float  *ptr_vr(void)     { return g_vr; }
PM_EXPORT("ptr_vz")   float  *ptr_vz(void)     { return g_vz; }
PM_EXPORT("ptr_vphi") float  *ptr_vphi(void)   { return g_vphi; }
PM_EXPORT("ptr_Br")   float  *ptr_Br(void)     { return g_Br; }
PM_EXPORT("ptr_Bz")   float  *ptr_Bz(void)     { return g_Bz; }
PM_EXPORT("ptr_Bphi") float  *ptr_Bphi(void)   { return g_Bphi; }
PM_EXPORT("ptr_temp") float  *ptr_temp(void)   { return g_temp; }
PM_EXPORT("ptr_diag") float  *ptr_diag(void)   { return g_diag; }
