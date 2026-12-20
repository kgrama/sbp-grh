/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include "sbp.h"

static sbp_u128 u128_pow2(uint8_t bits) {
    return ((sbp_u128)1) << bits;
}

static uint64_t u64_mask(uint8_t bits) {
    return bits >= 64 ? UINT64_MAX : (((uint64_t)1ULL << bits) - 1ULL);
}

sbp_format_t sbp_make_format(sbp_preset_t preset, sbp_base_t base) {
    static const struct { const char *name; uint8_t w, i, l; } tbl[] = {
        {"SBP4",  4,  2,  2},
        {"SBP6",  6,  2,  4},
        {"SBP8",  8,  3,  5},
        {"SBP16", 16, 5,  11},
        {"SBP32", 32, 9,  23},
        {"SBP48", 48, 12, 36},
        {"SBP64", 64, 16, 48},
    };
    int idx = (int)preset;
    if (idx < 0 || idx > 6) idx = 0;
    sbp_format_t f;
    f.preset   = preset;
    f.name     = tbl[idx].name;
    f.width    = tbl[idx].w;
    f.idx_bits = tbl[idx].i;
    f.lin_bits = tbl[idx].l;
    f.rdx      = (uint64_t)1ULL << f.lin_bits;
    f.half     = (uint64_t)1ULL << (f.idx_bits - 1);
    f.quarter  = (uint64_t)1ULL << (f.idx_bits - 2);
    f.mask     = u64_mask(f.width);
    f.msb      = (uint64_t)1ULL << (f.width - 1);
    f.zero     = 0ULL;
    f.neg_inf  = 1ULL;
    f.largest_neg  = 2ULL;
    f.smallest_neg = f.msb - 1ULL;
    f.smallest_pos = f.msb;
    f.largest_pos  = f.mask - 2ULL;
    f.pos_inf      = f.mask - 1ULL;
    f.nan          = f.mask;
    f.one          = (f.half + f.quarter) * f.rdx;
    f.neg_one      = f.mask - f.one;
    f.base         = base;
    if (f.base.scale_den == 0) {
        f.base.scale_num = 1;
        f.base.scale_den = 1;
    }
    return f;
}

uint64_t sbp_pack_word(const sbp_format_t *fmt, uint64_t idx, uint64_t lin) {
    return ((idx << fmt->lin_bits) | (lin & (fmt->rdx - 1ULL))) & fmt->mask;
}

uint64_t sbp_word_idx(const sbp_format_t *fmt, uint64_t w) {
    return (w & fmt->mask) >> fmt->lin_bits;
}

uint64_t sbp_word_lin(const sbp_format_t *fmt, uint64_t w) {
    return w & (fmt->rdx - 1ULL);
}

sbp_class_t sbp_classify(const sbp_format_t *fmt, uint64_t w) {
    uint64_t c = w & fmt->mask;
    if (c == fmt->zero) return SBP_CLS_ZERO;
    if (c == fmt->neg_inf) return SBP_CLS_NEG_INF;
    if (c == fmt->pos_inf) return SBP_CLS_POS_INF;
    if (c == fmt->nan) return SBP_CLS_NAN;
    return c >= fmt->msb ? SBP_CLS_FINITE_POS : SBP_CLS_FINITE_NEG;
}

bool sbp_is_sentinel(const sbp_format_t *fmt, uint64_t w) {
    sbp_class_t k = sbp_classify(fmt, w);
    return k == SBP_CLS_ZERO || k == SBP_CLS_NEG_INF || k == SBP_CLS_POS_INF || k == SBP_CLS_NAN;
}

bool sbp_sign_by_position(const sbp_format_t *fmt, uint64_t w) {
    return (w & fmt->mask) >= fmt->msb;
}

uint64_t sbp_neg(const sbp_format_t *fmt, uint64_t w) {
    uint64_t c = w & fmt->mask;
    if (c == fmt->zero || c == fmt->nan) return c;
    return fmt->mask - c;
}

sbp_i128 sbp_line_add(sbp_i128 M, sbp_i128 p, sbp_i128 q) { return p + q - M; }
sbp_i128 sbp_line_sub(sbp_i128 M, sbp_i128 p, sbp_i128 q) { return p - q + M; }
sbp_i128 sbp_line_reflect(sbp_i128 M, sbp_i128 p)         { return (sbp_i128)2 * M - p; }
sbp_i128 sbp_line_scale(sbp_i128 M, uint64_t n, sbp_i128 p) {
    sbp_i128 nn = (sbp_i128)n;
    return nn * p - (nn - 1) * M;
}
sbp_i128 sbp_line_integrate(sbp_i128 p, sbp_i128 k) { return p + k; }

sbp_i128 sbp_line_sum(const int64_t *ds, size_t len) {
    sbp_i128 acc = 0;
    for (size_t i = 0; i < len; i++) acc += (sbp_i128)ds[i];
    return acc;
}

uint64_t sbp_mod_euc(sbp_i128 a, sbp_u128 N) {
    sbp_i128 n = (sbp_i128)N;
    sbp_i128 r = a % n;
    if (r < 0) r += n;
    return (uint64_t)r;
}

uint64_t sbp_line_add_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p, sbp_i128 q) {
    return sbp_mod_euc(sbp_line_add(M, p, q), N);
}

uint64_t sbp_line_sub_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p, sbp_i128 q) {
    return sbp_mod_euc(sbp_line_sub(M, p, q), N);
}

uint64_t sbp_line_reflect_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p) {
    return sbp_mod_euc(sbp_line_reflect(M, p), N);
}

uint64_t sbp_unit_mul(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_line_add_mod((sbp_i128)fmt->one, u128_pow2(fmt->width), (sbp_i128)a, (sbp_i128)b);
}

uint64_t sbp_unit_div(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_line_sub_mod((sbp_i128)fmt->one, u128_pow2(fmt->width), (sbp_i128)a, (sbp_i128)b);
}

uint64_t sbp_unit_recip(const sbp_format_t *fmt, uint64_t a) {
    return sbp_line_reflect_mod((sbp_i128)fmt->one, u128_pow2(fmt->width), (sbp_i128)a);
}

uint64_t sbp_log_offset_add(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_line_add_mod((sbp_i128)fmt->msb, u128_pow2(fmt->width), (sbp_i128)a, (sbp_i128)b);
}

uint64_t sbp_log_offset_sub(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_line_sub_mod((sbp_i128)fmt->msb, u128_pow2(fmt->width), (sbp_i128)a, (sbp_i128)b);
}

uint64_t sbp_log_offset_neg(const sbp_format_t *fmt, uint64_t a) {
    return sbp_line_reflect_mod((sbp_i128)fmt->msb, u128_pow2(fmt->width), (sbp_i128)a);
}

sbp_i128 sbp_rebase_word(sbp_i128 M, sbp_i128 p, sbp_base_t from_base, sbp_base_t to_base) {
    sbp_i128 num = (sbp_i128)from_base.scale_num * (sbp_i128)to_base.scale_den;
    sbp_i128 den = (sbp_i128)from_base.scale_den * (sbp_i128)to_base.scale_num;
    return M + ((p - M) * num) / den;
}

static sbp_recover_t sbp_overflow_recover_op(const sbp_format_t *fmt, sbp_i128 M, sbp_i128 raw) {
    sbp_i128 lo = (M == (sbp_i128)fmt->one) ? (sbp_i128)fmt->smallest_pos : (sbp_i128)fmt->largest_neg;
    sbp_i128 hi = (sbp_i128)fmt->largest_pos;
    if (raw >= lo && raw <= hi) {
        sbp_recover_t r = { (uint64_t)raw, fmt->base, 1ULL, false };
        return r;
    }
    sbp_i128 d = raw - M;
    uint64_t k = 2ULL;
    for (;;) {
        sbp_i128 w = M + d / (sbp_i128)k;
        if (w >= lo && w <= hi) {
            sbp_base_t nb = fmt->base;
            nb.scale_num *= (int64_t)k;
            nb.ln_base *= (double)k;
            sbp_recover_t r = { (uint64_t)w, nb, k, true };
            return r;
        }
        k <<= 1;
    }
}

sbp_recover_t sbp_overflow_recover_add(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b) {
    return sbp_overflow_recover_op(fmt, M, sbp_line_add(M, (sbp_i128)a, (sbp_i128)b));
}

sbp_recover_t sbp_overflow_recover_sub(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b) {
    return sbp_overflow_recover_op(fmt, M, sbp_line_sub(M, (sbp_i128)a, (sbp_i128)b));
}

uint64_t sbp_gray_encode(uint64_t x) { return x ^ (x >> 1); }

uint64_t sbp_gray_decode(uint64_t g) {
    uint64_t x = g;
    while ((g >>= 1) > 0) x ^= g;
    return x;
}

uint64_t sbp_gray_line_add(uint64_t M, uint64_t ga, uint64_t gb) {
    return sbp_gray_encode((uint64_t)sbp_line_add((sbp_i128)M, (sbp_i128)sbp_gray_decode(ga), (sbp_i128)sbp_gray_decode(gb)));
}

uint64_t sbp_gray_line_sub(uint64_t M, uint64_t ga, uint64_t gb) {
    return sbp_gray_encode((uint64_t)sbp_line_sub((sbp_i128)M, (sbp_i128)sbp_gray_decode(ga), (sbp_i128)sbp_gray_decode(gb)));
}

uint64_t sbp_klein_mirror(const sbp_format_t *fmt, uint64_t w, bool flip_sign, bool flip_unit) {
    uint64_t c = w & fmt->mask;
    if (flip_sign) c = fmt->mask - c;
    if (flip_unit) c = sbp_unit_recip(fmt, c);
    return c;
}

uint64_t sbp_polar_pack(uint8_t wr, uint8_t wt, uint64_t rho, uint64_t theta) {
    return ((rho & u64_mask(wr)) << wt) | (theta & u64_mask(wt));
}

sbp_polar_t sbp_polar_unpack(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t p = { (w >> wt) & u64_mask(wr), w & u64_mask(wt) };
    return p;
}

uint64_t sbp_polar_mul(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w1);
    sbp_polar_t b = sbp_polar_unpack(wr, wt, w2);
    uint64_t r = sbp_line_add_mod((sbp_i128)u128_pow2(wr - 1), u128_pow2(wr), (sbp_i128)a.rho, (sbp_i128)b.rho);
    uint64_t t = sbp_line_add_mod(0, u128_pow2(wt), (sbp_i128)a.theta, (sbp_i128)b.theta);
    return sbp_polar_pack(wr, wt, r, t);
}

uint64_t sbp_polar_div(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w1);
    sbp_polar_t b = sbp_polar_unpack(wr, wt, w2);
    uint64_t r = sbp_line_sub_mod((sbp_i128)u128_pow2(wr - 1), u128_pow2(wr), (sbp_i128)a.rho, (sbp_i128)b.rho);
    uint64_t t = sbp_line_sub_mod(0, u128_pow2(wt), (sbp_i128)a.theta, (sbp_i128)b.theta);
    return sbp_polar_pack(wr, wt, r, t);
}

uint64_t sbp_polar_conj(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w);
    uint64_t t = sbp_line_reflect_mod(0, u128_pow2(wt), (sbp_i128)a.theta);
    return sbp_polar_pack(wr, wt, a.rho, t);
}

uint64_t sbp_polar_recip(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w);
    uint64_t r = u64_mask(wr) - a.rho;
    uint64_t t = sbp_line_reflect_mod(0, u128_pow2(wt), (sbp_i128)a.theta);
    return sbp_polar_pack(wr, wt, r, t);
}

uint64_t sbp_polar_neg(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w);
    uint64_t half_turn = (uint64_t)1ULL << (wt - 1);
    uint64_t t = sbp_line_add_mod(0, u128_pow2(wt), (sbp_i128)a.theta, (sbp_i128)half_turn);
    return sbp_polar_pack(wr, wt, a.rho, t);
}

uint64_t sbp_convert_format(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt, uint64_t w) {
    sbp_class_t cls = sbp_classify(from_fmt, w);
    if (cls == SBP_CLS_ZERO) return to_fmt->zero;
    if (cls == SBP_CLS_NEG_INF) return to_fmt->neg_inf;
    if (cls == SBP_CLS_POS_INF) return to_fmt->pos_inf;
    if (cls == SBP_CLS_NAN) return to_fmt->nan;
    bool neg = (cls == SBP_CLS_FINITE_NEG);
    uint64_t pos_w = neg ? sbp_neg(from_fmt, w) : (w & from_fmt->mask);
    sbp_i128 d = (sbp_i128)pos_w - (sbp_i128)from_fmt->one;
    sbp_i128 num = d * (sbp_i128)to_fmt->rdx * (sbp_i128)from_fmt->base.scale_num * (sbp_i128)to_fmt->base.scale_den;
    sbp_i128 den = (sbp_i128)from_fmt->rdx * (sbp_i128)from_fmt->base.scale_den * (sbp_i128)to_fmt->base.scale_num;
    sbp_i128 target = (sbp_i128)to_fmt->one + (num / den);
    uint64_t out;
    if (target < (sbp_i128)to_fmt->smallest_pos) out = to_fmt->zero;
    else if (target > (sbp_i128)to_fmt->largest_pos) out = to_fmt->pos_inf;
    else out = (uint64_t)target;
    return neg ? sbp_neg(to_fmt, out) : out;
}

#include <math.h>

double sbp_to_double(const sbp_format_t *fmt, uint64_t w, double ln_base) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) return 0.0;
    if (cls == SBP_CLS_NEG_INF) return -INFINITY;
    if (cls == SBP_CLS_POS_INF) return INFINITY;
    if (cls == SBP_CLS_NAN) return NAN;
    bool neg = (cls == SBP_CLS_FINITE_NEG);
    uint64_t pos_w = neg ? sbp_neg(fmt, w) : (w & fmt->mask);
    double d = (double)((sbp_i128)pos_w - (sbp_i128)fmt->one);
    double val = exp(ln_base * (d / (double)fmt->rdx));
    return neg ? -val : val;
}

uint64_t sbp_from_double(const sbp_format_t *fmt, double x, double ln_base) {
    if (isnan(x)) return fmt->nan;
    if (x == 0.0) return fmt->zero;
    if (isinf(x)) return x < 0.0 ? fmt->neg_inf : fmt->pos_inf;
    bool neg = x < 0.0;
    double df = llround((log(fabs(x)) / ln_base) * (double)fmt->rdx);
    if (!isfinite(df)) return neg ? fmt->neg_inf : fmt->pos_inf;
    sbp_i128 target = (sbp_i128)fmt->one + (sbp_i128)df;
    uint64_t out;
    if (target < (sbp_i128)fmt->smallest_pos) out = fmt->zero;
    else if (target > (sbp_i128)fmt->largest_pos) out = fmt->pos_inf;
    else out = (uint64_t)target;
    return neg ? sbp_neg(fmt, out) : out;
}

float sbp_to_float(const sbp_format_t *fmt, uint64_t w, double ln_base) {
    return (float)sbp_to_double(fmt, w, ln_base);
}

uint64_t sbp_from_float(const sbp_format_t *fmt, float x, double ln_base) {
    return sbp_from_double(fmt, (double)x, ln_base);
}

uint64_t sbp_rcyl_pack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t rho, uint64_t theta, uint64_t beta) {
    return ((((rho & u64_mask(wr)) << wt) | (theta & u64_mask(wt))) << wb) | (beta & u64_mask(wb));
}

sbp_rcyl_t sbp_rcyl_unpack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t q) {
    sbp_rcyl_t c = {
        (q >> (wt + wb)) & u64_mask(wr),
        (q >> wb) & u64_mask(wt),
        q & u64_mask(wb)
    };
    return c;
}

uint8_t sbp_sentinel2_neg(uint8_t s) {
    uint8_t v = s & 3U;
    return (v == 0U || v == 3U) ? v : (uint8_t)(3U - v);
}

sbp_polar_t sbp_decay_osc_step(sbp_i128 m_rho, sbp_u128 n_rho, sbp_u128 n_theta, uint64_t rho, uint64_t theta, uint64_t d_rho, uint64_t d_theta) {
    sbp_polar_t out = {
        sbp_line_sub_mod(m_rho, n_rho, (sbp_i128)rho, (sbp_i128)d_rho),
        sbp_line_add_mod(0, n_theta, (sbp_i128)theta, (sbp_i128)d_theta)
    };
    return out;
}

sbp_i128 sbp_gauss_radial_defect(sbp_i128 M, sbp_i128 x) {
    sbp_i128 d = x - M;
    return d * d;
}

int64_t sbp_zpow_mod(int64_t a, uint64_t k, int64_t p) {
    sbp_i128 base = (sbp_i128)sbp_mod_euc((sbp_i128)a, (sbp_u128)p);
    sbp_i128 res  = (sbp_i128)sbp_mod_euc(1, (sbp_u128)p);
    while (k > 0) {
        if (k & 1ULL) res = (res * base) % p;
        base = (base * base) % p;
        k >>= 1;
    }
    return (int64_t)res;
}

int8_t sbp_qleg(int64_t p, int64_t n) {
    int64_t r = (int64_t)sbp_mod_euc((sbp_i128)n, (sbp_u128)p);
    if (r == 0) return 0;
    int64_t e = sbp_zpow_mod(r, (uint64_t)((p - 1) / 2), p);
    return e == 1 ? 1 : -1;
}

sbp_kuttaka_t sbp_kuttaka_gcd(int64_t a, int64_t b) {
    int64_t r0 = a, r1 = b, s0 = 1, s1 = 0, t0 = 0, t1 = 1;
    while (r1 != 0) {
        int64_t q = (2 * r0 + (r0 >= 0 ? r1 : -r1)) / (2 * r1);
        int64_t r2 = r0 - q * r1;
        int64_t s2 = s0 - q * s1;
        int64_t t2 = t0 - q * t1;
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
        t0 = t1; t1 = t2;
    }
    if (r0 < 0) { r0 = -r0; s0 = -s0; t0 = -t0; }
    sbp_kuttaka_t res = { r0, s0, t0 };
    return res;
}

int64_t sbp_divisor_conv_qleg(int64_t p, int64_t n) {
    int64_t sum = 0;
    for (int64_t d = 1; d * d <= n; d++) {
        if (n % d == 0) {
            sum += sbp_qleg(p, d);
            int64_t q = n / d;
            if (q != d) sum += sbp_qleg(p, q);
        }
    }
    return sum;
}

int64_t sbp_von_mangoldt_base(int64_t n) {
    if (n <= 1) return 1;
    for (int64_t d = 2; d * d <= n; d++) {
        if (n % d == 0) {
            while (n % d == 0) n /= d;
            return n == 1 ? d : 1;
        }
    }
    return n;
}

int64_t sbp_radical(int64_t n) {
    if (n <= 1) return 1;
    int64_t rad = 1;
    for (int64_t d = 2; d * d <= n; d++) {
        if (n % d == 0) {
            rad *= d;
            while (n % d == 0) n /= d;
        }
    }
    if (n > 1) rad *= n;
    return rad;
}

int64_t sbp_lattice_covolume2(int64_t a, int64_t b, int64_t c, int64_t d) {
    int64_t det = a * d - b * c;
    return det < 0 ? -det : det;
}

bool sbp_mod_inverse(int64_t a, int64_t m, int64_t *out) {
    sbp_kuttaka_t k = sbp_kuttaka_gcd(a, m);
    if (k.gcd != 1) return false;
    *out = (int64_t)sbp_mod_euc((sbp_i128)k.x, (sbp_u128)m);
    return true;
}

sbp_i128 sbp_affine_cocycle(sbp_i128 M, sbp_i128 shift, sbp_i128 p) {
    return sbp_line_add(M, p, shift);
}

int64_t sbp_eisenstein_norm(int64_t a, int64_t b) {
    return a * a - a * b + b * b;
}

void sbp_fwht_inplace(int64_t *a, size_t n) {
    for (size_t len = 1; len < n; len <<= 1) {
        for (size_t i = 0; i < n; i += len << 1) {
            for (size_t j = 0; j < len; j++) {
                int64_t u = a[i + j];
                int64_t v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

sbp_i128 sbp_idele_norm_offset(sbp_i128 M, const int64_t *vals, size_t len) {
    sbp_i128 acc = M;
    for (size_t i = 0; i < len; i++) acc = sbp_line_add(M, acc, (sbp_i128)vals[i]);
    return acc;
}

sbp_i128 sbp_rebase_integral(sbp_i128 p0, const int64_t *drives, size_t len) {
    return sbp_line_integrate(p0, sbp_line_sum(drives, len));
}

int64_t sbp_elliptic_discriminant(int64_t a, int64_t b) {
    return -16 * (4 * a * a * a + 27 * b * b);
}

sbp_frob_t sbp_shtuka_frob_char(int64_t p, int64_t a, int64_t b, int64_t c, int64_t d) {
    sbp_frob_t f = {
        (int64_t)sbp_mod_euc((sbp_i128)a + d, (sbp_u128)p),
        (int64_t)sbp_mod_euc((sbp_i128)a * d - (sbp_i128)b * c, (sbp_u128)p)
    };
    return f;
}

sbp_i128 sbp_dual_reading_step(sbp_i128 M, sbp_i128 state, sbp_i128 target, sbp_i128 *residual_out) {
    sbp_i128 res = sbp_line_sub(M, target, state);
    if (residual_out) *residual_out = res;
    return sbp_line_add(M, state, res);
}

sbp_tensor2_t sbp_tensor2x2_invariants(int64_t g11, int64_t g12, int64_t g22) {
    sbp_tensor2_t t = { g11 + g22, g11 * g22 - g12 * g12, g11 - g22, g12 };
    return t;
}

int64_t sbp_halfspace_defect(const int64_t *coeffs, const int64_t *x, size_t dim, int64_t rhs) {
    sbp_i128 dot = 0;
    for (size_t i = 0; i < dim; i++) dot += (sbp_i128)coeffs[i] * (sbp_i128)x[i];
    sbp_i128 diff = dot - (sbp_i128)rhs;
    return diff > 0 ? (int64_t)diff : 0;
}
