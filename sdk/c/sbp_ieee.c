/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/*
 * SBP C11 SDK — IEEE 754 Float/Double Bridge (Dekker two_prod + Cody-Waite ldexp)
 */
#include "sbp_internal.h"
#include <math.h>

static const double SBP_LN2_HI         = 0.6931471803691238;
static const double SBP_LN2_LO         = 1.9082149292705877e-10;
static const double SBP_LN2_FULL       = 0.69314718055994530942;
static const double SBP_EXP_OVERFLOW   = 710.0;
static const double SBP_EXP_UNDERFLOW  = -746.0;
static const double SBP_DEKKER_SHIFT32 = 4294967296.0; /* 2^32 */

/* Dekker exact product (Veltkamp split 2^27 + 1): a * b == p_hi + p_lo exactly. */
static void dekker_two_prod(double a, double b, double *p_hi, double *p_lo) {
    static const double SPLIT = 134217729.0;
    double p  = a * b;
    double ca = SPLIT * a;
    double ah = ca - (ca - a);
    double al = a - ah;
    double cb = SPLIT * b;
    double bh = cb - (cb - b);
    double bl = b - bh;
    *p_hi = p;
    *p_lo = ((ah * bh - p) + ah * bl + al * bh) + al * bl;
}

static double round_half_away_f64(double v) {
    return v < 0.0 ? -floor(-v + 0.5) : floor(v + 0.5);
}

double sbp_log10(const sbp_format_t *fmt, uint64_t w, double ln_base) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) return -INFINITY;
    if (cls == SBP_CLS_NAN) return NAN;
    if (cls == SBP_CLS_POS_INF || cls == SBP_CLS_NEG_INF) return INFINITY;
    bool neg = (cls == SBP_CLS_FINITE_NEG);
    uint64_t pos_w = neg ? sbp_neg(fmt, w) : (w & fmt->mask);
    sbp_i128 d = (sbp_i128)pos_w - (sbp_i128)fmt->one;
    sbp_i128 q_idx = d / (sbp_i128)fmt->rdx;
    sbp_i128 r_lin = d - q_idx * (sbp_i128)fmt->rdx;
    double base_exp = (double)q_idx + (double)r_lin / (double)fmt->rdx;
    return (ln_base * base_exp) / 2.30258509299404568402;
}

double sbp_linear_offset(const sbp_format_t *fmt, uint64_t w, double ln_base) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) return 0.0;
    if (cls == SBP_CLS_NEG_INF) return -INFINITY;
    if (cls == SBP_CLS_POS_INF) return INFINITY;
    if (cls == SBP_CLS_NAN) return NAN;
    uint64_t c = w & fmt->mask;
    bool neg = c < fmt->msb;
    uint64_t d = neg ? ((fmt->msb - 1ULL) - c) : (c - fmt->msb);
    uint64_t q_idx = d / fmt->rdx;
    uint64_t r_lin = d - q_idx * fmt->rdx;
    double mag = ln_base * ((double)q_idx + (double)r_lin / (double)fmt->rdx);
    return neg ? -mag : mag;
}

double sbp_to_double(const sbp_format_t *fmt, uint64_t w, double ln_base) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) return 0.0;
    if (cls == SBP_CLS_NEG_INF) return -INFINITY;
    if (cls == SBP_CLS_POS_INF) return INFINITY;
    if (cls == SBP_CLS_NAN) return NAN;
    bool neg = (cls == SBP_CLS_FINITE_NEG);
    uint64_t pos_w = neg ? sbp_neg(fmt, w) : (w & fmt->mask);
    sbp_i128 d = (sbp_i128)pos_w - (sbp_i128)fmt->one;
    sbp_i128 q_idx = d / (sbp_i128)fmt->rdx;
    sbp_i128 r_lin = d - q_idx * (sbp_i128)fmt->rdx;
    double q_d = (double)q_idx;
    double frac_d = (double)r_lin / (double)fmt->rdx;
    double approx = ln_base * (q_d + frac_d);
    if (approx > SBP_EXP_OVERFLOW) return neg ? -INFINITY : INFINITY;
    if (approx < SBP_EXP_UNDERFLOW) return 0.0;
    double val;
    if (fabs(ln_base - SBP_LN2_FULL) < 1e-16) {
        val = ldexp(exp(frac_d * SBP_LN2_FULL), (int)q_idx);
    } else {
        double p_hi = 0.0, p_lo = 0.0;
        dekker_two_prod(q_d, ln_base, &p_hi, &p_lo);
        double b = ln_base * frac_d;
        double total = p_hi + (p_lo + b);
        double k_f = floor(total / SBP_LN2_FULL + 0.5);
        double rem = ((p_hi - k_f * SBP_LN2_HI) + (p_lo - k_f * SBP_LN2_LO)) + b;
        val = ldexp(exp(rem), (int)k_f);
    }
    return neg ? -val : val;
}

uint64_t sbp_from_double(const sbp_format_t *fmt, double x, double ln_base) {
    if (isnan(x)) return fmt->nan;
    if (x == 0.0) return fmt->zero;
    if (isinf(x)) return x < 0.0 ? fmt->neg_inf : fmt->pos_inf;
    bool neg = x < 0.0;

    int exp2 = 0;
    double m_half = frexp(fabs(x), &exp2); /* m_half in [0.5, 1.0) */
    double m = m_half * 2.0;               /* m in [1.0, 2.0) */
    int e = exp2 - 1;
    double rdx_d = (double)fmt->rdx;

    sbp_i128 d;
    if (ln_base == 1.0 && fmt->lin_bits >= 32) {
        sbp_i128 hi_shift = (sbp_i128)llround((double)e * SBP_LN2_HI * SBP_DEKKER_SHIFT32) << (fmt->lin_bits - 32);
        double lo_part = ((double)e * SBP_LN2_LO + log(m)) * rdx_d;
        d = hi_shift + (sbp_i128)round_half_away_f64(lo_part);
    } else if (fabs(ln_base - SBP_LN2_FULL) < 1e-16) {
        double lo_part = (log(m) / SBP_LN2_FULL) * rdx_d;
        d = (sbp_i128)e * (sbp_i128)fmt->rdx + (sbp_i128)round_half_away_f64(lo_part);
    } else {
        double ln_hi = (double)e * SBP_LN2_HI;
        double ln_lo = (double)e * SBP_LN2_LO + log(m);
        double q_f   = trunc((ln_hi + ln_lo) / ln_base);
        if (!isfinite(q_f) || fabs(q_f) > 1e18) {
            return neg ? fmt->neg_inf : fmt->pos_inf;
        }
        double p_hi = 0.0, p_lo = 0.0;
        dekker_two_prod(q_f, ln_base, &p_hi, &p_lo);
        double rem   = ((ln_hi - p_hi) + ln_lo) - p_lo;
        double raw_r = (rem / ln_base) * rdx_d;
        if (!isfinite(raw_r)) {
            return neg ? fmt->neg_inf : fmt->pos_inf;
        }
        d = (sbp_i128)q_f * (sbp_i128)fmt->rdx + (sbp_i128)round_half_away_f64(raw_r);
    }

    sbp_i128 target = (sbp_i128)fmt->one + d;
    uint64_t pos_w = (ln_base < 0.0)
        ? sbp_clamp_pos_rail_bounded_(fmt, target, fmt->pos_inf, fmt->zero)
        : sbp_clamp_pos_rail_bounded_(fmt, target, fmt->zero, fmt->pos_inf);
    return neg ? sbp_neg(fmt, pos_w) : pos_w;
}

float sbp_to_float(const sbp_format_t *fmt, uint64_t w, double ln_base) {
    return (float)sbp_to_double(fmt, w, ln_base);
}

uint64_t sbp_from_float(const sbp_format_t *fmt, float x, double ln_base) {
    return sbp_from_double(fmt, (double)x, ln_base);
}
