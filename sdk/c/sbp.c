/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include "sbp.h"
#include <math.h>
#include <string.h>

static uint64_t u64_mask(uint8_t bits) {
    return bits >= 64 ? UINT64_MAX : (((uint64_t)1ULL << bits) - 1ULL);
}

static sbp_u128 abs_i128(sbp_i128 x) {
    return x < 0 ? (sbp_u128)(-(x + 1)) + 1U : (sbp_u128)x;
}

static sbp_u128 gcd_u128(sbp_u128 a, sbp_u128 b) {
    while (b != 0) {
        sbp_u128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1U : a;
}

sbp_base_t sbp_normalize_base(sbp_base_t base) {
    if (base.scale_den == 0) {
        base.scale_num = 1;
        base.scale_den = 1;
        if (base.ln_base == 0.0) base.ln_base = 1.0;
        if (!base.name) base.name = "e";
        return base;
    }
    if (base.scale_den < 0) {
        base.scale_num = -base.scale_num;
        base.scale_den = -base.scale_den;
    }
    sbp_u128 g = gcd_u128(abs_i128(base.scale_num), abs_i128(base.scale_den));
    if (g > 1) {
        bool neg = base.scale_num < 0;
        sbp_u128 an = abs_i128(base.scale_num) / g;
        sbp_u128 ad = abs_i128(base.scale_den) / g;
        base.scale_num = neg ? -(sbp_i128)an : (sbp_i128)an;
        base.scale_den = (sbp_i128)ad;
    }
    if (base.ln_base == 0.0 && base.scale_num != 0) {
        base.ln_base = (double)base.scale_num / (double)base.scale_den;
    }
    if (!base.name) base.name = "generic";
    return base;
}

sbp_base_t sbp_scale_base(sbp_base_t base, uint64_t k) {
    sbp_base_t b = sbp_normalize_base(base);
    if (k <= 1ULL) return b;
    sbp_u128 g = gcd_u128((sbp_u128)k, abs_i128(b.scale_den));
    sbp_u128 km = (sbp_u128)k / g;
    b.scale_den = (sbp_i128)(abs_i128(b.scale_den) / g);
    b.scale_num = b.scale_num * (sbp_i128)km;
    b.ln_base  *= (double)k;
    return sbp_normalize_base(b);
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
    f.preset       = (sbp_preset_t)idx;
    f.name         = tbl[idx].name;
    f.width        = tbl[idx].w;
    f.idx_bits     = tbl[idx].i;
    f.lin_bits     = tbl[idx].l;
    f.rdx          = (uint64_t)1ULL << f.lin_bits;
    f.half         = (uint64_t)1ULL << (f.idx_bits - 1);
    f.quarter      = (uint64_t)1ULL << (f.idx_bits - 2);
    f.mask         = u64_mask(f.width);
    f.msb          = (uint64_t)1ULL << (f.width - 1);
    f.zero         = 0ULL;
    f.neg_inf      = 1ULL;
    f.largest_neg  = 2ULL;
    f.smallest_neg = f.msb - 1ULL;
    f.smallest_pos = f.msb;
    f.largest_pos  = f.mask - 2ULL;
    f.pos_inf      = f.mask - 1ULL;
    f.nan          = f.mask;
    f.one          = (f.half + f.quarter) * f.rdx;
    f.neg_one      = f.mask - f.one;
    f.base         = sbp_normalize_base(base);
    return f;
}

sbp_format_t sbp_scale_format(const sbp_format_t *fmt, uint64_t k) {
    if (k <= 1ULL) return *fmt;
    return sbp_make_format(fmt->preset, sbp_scale_base(fmt->base, k));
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

sbp_i128 sbp_floor_div(sbp_i128 num, sbp_i128 den) {
    if (den < 0) { num = -num; den = -den; }
    if (num >= 0) return num / den;
    sbp_u128 an = abs_i128(num);
    sbp_u128 ad = (sbp_u128)den;
    sbp_u128 q  = (an + ad - 1U) / ad;
    return -(sbp_i128)q;
}

sbp_i128 sbp_round_half_away(sbp_i128 num, sbp_i128 den) {
    if (den < 0) { num = -num; den = -den; }
    bool neg = num < 0;
    sbp_u128 an = abs_i128(num);
    sbp_u128 ad = (sbp_u128)den;
    sbp_u128 q  = an / ad;
    sbp_u128 r  = an % ad;
    if (r >= ad - r) q += 1U;
    return neg ? -(sbp_i128)q : (sbp_i128)q;
}

/* 256-bit unsigned rational mul-div: round_half_away((a * b) / den) with zero intermediate overflow */
static sbp_u128 u256_mul_div_round(sbp_u128 a, sbp_u128 b, sbp_u128 den, bool *overflow_out) {
    /* First reduce common factors */
    sbp_u128 g1 = gcd_u128(a, den);
    a /= g1; den /= g1;
    sbp_u128 g2 = gcd_u128(b, den);
    b /= g2; den /= g2;

    /* 128x128 -> 256-bit product (hi:lo) */
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    sbp_u128 p00 = (sbp_u128)a0 * b0;
    sbp_u128 p01 = (sbp_u128)a0 * b1;
    sbp_u128 p10 = (sbp_u128)a1 * b0;
    sbp_u128 p11 = (sbp_u128)a1 * b1;
    sbp_u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    sbp_u128 hi  = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    sbp_u128 lo  = (p00 & 0xFFFFFFFFFFFFFFFFULL) | (mid << 64);

    if (hi == 0) {
        *overflow_out = false;
        sbp_u128 q = lo / den;
        sbp_u128 r = lo % den;
        if (r >= den - r) q += 1U;
        return q;
    }
    if (hi >= den) {
        *overflow_out = true;
        return ~(sbp_u128)0;
    }
    /* Long division of (hi:lo) by den (hi < den => quotient fits in u128) */
    sbp_u128 q = 0;
    sbp_u128 rem = hi;
    for (int bit = 127; bit >= 0; bit--) {
        bool top = (rem >> 127) != 0;
        rem = (rem << 1) | ((lo >> bit) & 1U);
        if (top || rem >= den) {
            rem -= den;
            q |= ((sbp_u128)1U << bit);
        }
    }
    if (rem >= den - rem) {
        if (q == ~(sbp_u128)0) { *overflow_out = true; return q; }
        q += 1U;
    }
    *overflow_out = false;
    return q;
}

static sbp_op_result_t make_op_res(const sbp_format_t *fmt, uint64_t word, uint64_t sf) {
    sbp_op_result_t r;
    r.fmt          = *fmt;
    r.base         = fmt->base;
    r.word         = word & fmt->mask;
    r.scale_factor = sf;
    r.rebased      = sf > 1ULL;
    return r;
}

sbp_i128 sbp_line_add(sbp_i128 M, sbp_i128 p, sbp_i128 q) { return p + q - M; }
sbp_i128 sbp_line_sub(sbp_i128 M, sbp_i128 p, sbp_i128 q) { return p - q + M; }
sbp_i128 sbp_line_reflect(sbp_i128 M, sbp_i128 p)         { return (sbp_i128)2 * M - p; }
sbp_i128 sbp_line_scale(sbp_i128 M, uint64_t n, sbp_i128 p) {
    sbp_i128 nn = (sbp_i128)n;
    return nn * p - (nn - 1) * M;
}
sbp_i128 sbp_line_remap(sbp_i128 M, sbp_remap_fn f, void *ctx, sbp_i128 p) {
    return M + f(p - M, ctx);
}
sbp_i128 sbp_line_integrate(sbp_i128 p, sbp_i128 k) { return p + k; }

sbp_i128 sbp_line_sum(const int64_t *ds, size_t len) {
    sbp_i128 acc = 0;
    for (size_t i = 0; i < len; i++) acc += (sbp_i128)ds[i];
    return acc;
}

sbp_het_pair_t sbp_het_prod(sbp_i128 Ma, sbp_i128 Mb, sbp_i128 a1, sbp_i128 b1, sbp_i128 a2, sbp_i128 b2) {
    sbp_het_pair_t h = { sbp_line_add(Ma, a1, a2), sbp_line_add(Mb, b1, b2) };
    return h;
}

sbp_i128 sbp_het_sum(sbp_i128 M, sbp_remap_fn remap, void *ctx, sbp_i128 a, sbp_i128 b) {
    return sbp_line_add(M, a, sbp_line_remap(M, remap, ctx, b));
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

static uint64_t clamp_pos_rail(const sbp_format_t *fmt, sbp_i128 target, bool res_neg) {
    bool inv = fmt->base.scale_num < 0;
    uint64_t pos_out;
    if (target < (sbp_i128)fmt->smallest_pos) {
        pos_out = inv ? fmt->pos_inf : fmt->zero;
    } else if (target > (sbp_i128)fmt->largest_pos) {
        pos_out = inv ? fmt->zero : fmt->pos_inf;
    } else {
        pos_out = (uint64_t)target;
    }
    return res_neg ? sbp_neg(fmt, pos_out) : pos_out;
}

static sbp_op_result_t recover_pos_disp(const sbp_format_t *fmt, sbp_i128 d, bool res_neg) {
    sbp_i128 raw_pos = (sbp_i128)fmt->one + d;
    if (raw_pos >= (sbp_i128)fmt->smallest_pos && raw_pos <= (sbp_i128)fmt->largest_pos) {
        uint64_t out = res_neg ? sbp_neg(fmt, (uint64_t)raw_pos) : (uint64_t)raw_pos;
        return make_op_res(fmt, out, 1ULL);
    }
    sbp_u128 max_d = d > 0 ? (sbp_u128)(fmt->largest_pos - fmt->one) : (sbp_u128)(fmt->one - fmt->smallest_pos);
    sbp_u128 ad    = abs_i128(d);
    uint64_t k     = (uint64_t)((ad + max_d - 1U) / max_d);
    sbp_i128 d_reb = sbp_round_half_away(d, (sbp_i128)k);
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    uint64_t pos_w = (uint64_t)((sbp_i128)out_fmt.one + d_reb);
    uint64_t out_w = res_neg ? sbp_neg(&out_fmt, pos_w) : pos_w;
    return make_op_res(&out_fmt, out_w, k);
}

sbp_op_result_t sbp_unit_mul(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask;
    if (A == fmt->nan || B == fmt->nan) return make_op_res(fmt, fmt->nan, 1ULL);
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    bool a_z = (A == fmt->zero), b_z = (B == fmt->zero);
    if ((a_z && b_inf) || (a_inf && b_z)) return make_op_res(fmt, fmt->nan, 1ULL);
    if (a_z || b_z) return make_op_res(fmt, fmt->zero, 1ULL);
    bool neg_a = A < fmt->msb, neg_b = B < fmt->msb;
    bool res_neg = neg_a != neg_b;
    if (a_inf || b_inf) return make_op_res(fmt, res_neg ? fmt->neg_inf : fmt->pos_inf, 1ULL);
    uint64_t pos_a = neg_a ? sbp_neg(fmt, A) : A;
    uint64_t pos_b = neg_b ? sbp_neg(fmt, B) : B;
    sbp_i128 d_sum = ((sbp_i128)pos_a - (sbp_i128)fmt->one) + ((sbp_i128)pos_b - (sbp_i128)fmt->one);
    return recover_pos_disp(fmt, d_sum, res_neg);
}

uint64_t sbp_unit_mul_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask;
    if (A == fmt->nan || B == fmt->nan) return fmt->nan;
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    bool a_z = (A == fmt->zero), b_z = (B == fmt->zero);
    if ((a_z && b_inf) || (a_inf && b_z)) return fmt->nan;
    if (a_z || b_z) return fmt->zero;
    bool neg_a = A < fmt->msb, neg_b = B < fmt->msb;
    bool res_neg = neg_a != neg_b;
    if (a_inf || b_inf) return res_neg ? fmt->neg_inf : fmt->pos_inf;
    uint64_t pos_a = neg_a ? sbp_neg(fmt, A) : A;
    uint64_t pos_b = neg_b ? sbp_neg(fmt, B) : B;
    sbp_i128 target = (sbp_i128)fmt->one + ((sbp_i128)pos_a - (sbp_i128)fmt->one) + ((sbp_i128)pos_b - (sbp_i128)fmt->one);
    return clamp_pos_rail(fmt, target, res_neg);
}

sbp_op_result_t sbp_unit_div(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask;
    if (A == fmt->nan || B == fmt->nan) return make_op_res(fmt, fmt->nan, 1ULL);
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    bool a_z = (A == fmt->zero), b_z = (B == fmt->zero);
    if ((a_z && b_z) || (a_inf && b_inf)) return make_op_res(fmt, fmt->nan, 1ULL);
    if (b_z) return make_op_res(fmt, A < fmt->msb ? fmt->neg_inf : fmt->pos_inf, 1ULL);
    if (a_z || b_inf) return make_op_res(fmt, fmt->zero, 1ULL);
    bool neg_a = A < fmt->msb, neg_b = B < fmt->msb;
    bool res_neg = neg_a != neg_b;
    if (a_inf) return make_op_res(fmt, res_neg ? fmt->neg_inf : fmt->pos_inf, 1ULL);
    uint64_t pos_a = neg_a ? sbp_neg(fmt, A) : A;
    uint64_t pos_b = neg_b ? sbp_neg(fmt, B) : B;
    sbp_i128 d_diff = ((sbp_i128)pos_a - (sbp_i128)fmt->one) - ((sbp_i128)pos_b - (sbp_i128)fmt->one);
    return recover_pos_disp(fmt, d_diff, res_neg);
}

uint64_t sbp_unit_div_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask;
    if (A == fmt->nan || B == fmt->nan) return fmt->nan;
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    bool a_z = (A == fmt->zero), b_z = (B == fmt->zero);
    if ((a_z && b_z) || (a_inf && b_inf)) return fmt->nan;
    if (b_z) return A < fmt->msb ? fmt->neg_inf : fmt->pos_inf;
    if (a_z || b_inf) return fmt->zero;
    bool neg_a = A < fmt->msb, neg_b = B < fmt->msb;
    bool res_neg = neg_a != neg_b;
    if (a_inf) return res_neg ? fmt->neg_inf : fmt->pos_inf;
    uint64_t pos_a = neg_a ? sbp_neg(fmt, A) : A;
    uint64_t pos_b = neg_b ? sbp_neg(fmt, B) : B;
    sbp_i128 target = (sbp_i128)fmt->one + ((sbp_i128)pos_a - (sbp_i128)fmt->one) - ((sbp_i128)pos_b - (sbp_i128)fmt->one);
    return clamp_pos_rail(fmt, target, res_neg);
}

sbp_op_result_t sbp_unit_recip(const sbp_format_t *fmt, uint64_t a) {
    return sbp_unit_div(fmt, fmt->one, a);
}

uint64_t sbp_unit_recip_sat(const sbp_format_t *fmt, uint64_t a) {
    return sbp_unit_div_sat(fmt, fmt->one, a);
}

sbp_op_result_t sbp_log_offset_add(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask;
    if (A == fmt->nan || B == fmt->nan) return make_op_res(fmt, fmt->nan, 1ULL);
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    if (a_inf && b_inf) return make_op_res(fmt, A == B ? A : fmt->nan, 1ULL);
    if (a_inf) return make_op_res(fmt, A, 1ULL);
    if (b_inf) return make_op_res(fmt, B, 1ULL);
    if (A == fmt->zero) return make_op_res(fmt, B, 1ULL);
    if (B == fmt->zero) return make_op_res(fmt, A, 1ULL);
    if (B == sbp_neg(fmt, A)) return make_op_res(fmt, fmt->zero, 1ULL);

    uint64_t mp_pos = fmt->msb;
    uint64_t mp_neg = fmt->msb - 1ULL;
    bool neg_a = A < mp_pos, neg_b = B < mp_pos;
    sbp_u128 da = neg_a ? (sbp_u128)(mp_neg - A) : (sbp_u128)(A - mp_pos);
    sbp_u128 db = neg_b ? (sbp_u128)(mp_neg - B) : (sbp_u128)(B - mp_pos);

    bool res_neg;
    sbp_u128 d_res;
    if (neg_a == neg_b) { res_neg = neg_a; d_res = da + db; }
    else if (da > db)   { res_neg = neg_a; d_res = da - db; }
    else                { res_neg = neg_b; d_res = db - da; }

    sbp_u128 max_d = (sbp_u128)(fmt->largest_pos - mp_pos);
    if (d_res <= max_d) {
        uint64_t w = res_neg ? (mp_neg - (uint64_t)d_res) : (mp_pos + (uint64_t)d_res);
        return make_op_res(fmt, w, 1ULL);
    }
    uint64_t k = (uint64_t)((d_res + max_d - 1U) / max_d);
    uint64_t d_reb = (uint64_t)sbp_round_half_away((sbp_i128)d_res, (sbp_i128)k);
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    uint64_t w = res_neg ? (mp_neg - d_reb) : (mp_pos + d_reb);
    return make_op_res(&out_fmt, w, k);
}

uint64_t sbp_log_offset_add_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask;
    if (A == fmt->nan || B == fmt->nan) return fmt->nan;
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    if (a_inf && b_inf) return A == B ? A : fmt->nan;
    if (a_inf) return A;
    if (b_inf) return B;
    if (A == fmt->zero) return B;
    if (B == fmt->zero) return A;
    if (B == sbp_neg(fmt, A)) return fmt->zero;

    uint64_t mp_pos = fmt->msb;
    uint64_t mp_neg = fmt->msb - 1ULL;
    bool neg_a = A < mp_pos, neg_b = B < mp_pos;
    sbp_u128 da = neg_a ? (sbp_u128)(mp_neg - A) : (sbp_u128)(A - mp_pos);
    sbp_u128 db = neg_b ? (sbp_u128)(mp_neg - B) : (sbp_u128)(B - mp_pos);

    bool res_neg;
    sbp_u128 d_res;
    if (neg_a == neg_b) { res_neg = neg_a; d_res = da + db; }
    else if (da > db)   { res_neg = neg_a; d_res = da - db; }
    else                { res_neg = neg_b; d_res = db - da; }

    sbp_u128 max_d = (sbp_u128)(fmt->largest_pos - mp_pos);
    if (d_res > max_d) return res_neg ? fmt->neg_inf : fmt->pos_inf;
    return res_neg ? (mp_neg - (uint64_t)d_res) : (mp_pos + (uint64_t)d_res);
}

uint64_t sbp_log_offset_neg(const sbp_format_t *fmt, uint64_t a) {
    return sbp_neg(fmt, a);
}

sbp_op_result_t sbp_log_offset_sub(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_log_offset_add(fmt, a, sbp_neg(fmt, b));
}

uint64_t sbp_log_offset_sub_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_log_offset_add_sat(fmt, a, sbp_neg(fmt, b));
}

sbp_i128 sbp_rebase_word(sbp_i128 M, sbp_i128 p, sbp_base_t from_base, sbp_base_t to_base) {
    sbp_i128 num = from_base.scale_num * to_base.scale_den;
    sbp_i128 den = from_base.scale_den * to_base.scale_num;
    return M + sbp_floor_div((p - M) * num, den);
}

sbp_recover_t sbp_overflow_recover_op(const sbp_format_t *fmt, sbp_i128 M, sbp_i128 raw, sbp_i128 lo, sbp_i128 hi) {
    if (raw >= lo && raw <= hi) {
        return make_op_res(fmt, (uint64_t)raw, 1ULL);
    }
    sbp_i128 d = raw - M;
    sbp_u128 max_d = d > 0 ? (sbp_u128)(hi - M) : (sbp_u128)(M - lo);
    sbp_u128 ad = abs_i128(d);
    uint64_t k = (uint64_t)((ad + max_d - 1U) / max_d);
    uint64_t w = (uint64_t)(M + sbp_round_half_away(d, (sbp_i128)k));
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    return make_op_res(&out_fmt, w, k);
}

sbp_recover_t sbp_overflow_recover_add(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b) {
    sbp_i128 lo = (M >= (sbp_i128)fmt->msb) ? (sbp_i128)fmt->smallest_pos : (sbp_i128)fmt->largest_neg;
    return sbp_overflow_recover_op(fmt, M, sbp_line_add(M, (sbp_i128)a, (sbp_i128)b), lo, (sbp_i128)fmt->largest_pos);
}

sbp_recover_t sbp_overflow_recover_sub(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b) {
    sbp_i128 lo = (M >= (sbp_i128)fmt->msb) ? (sbp_i128)fmt->smallest_pos : (sbp_i128)fmt->largest_neg;
    return sbp_overflow_recover_op(fmt, M, sbp_line_sub(M, (sbp_i128)a, (sbp_i128)b), lo, (sbp_i128)fmt->largest_pos);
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
    if (flip_sign) c ^= fmt->mask;
    if (flip_unit) c ^= (fmt->msb - 1ULL);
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
    uint64_t r = sbp_wline_add(wr, (uint64_t)1ULL << (wr - 1), a.rho, b.rho);
    uint64_t t = sbp_wline_add(wt, 0, a.theta, b.theta);
    return sbp_polar_pack(wr, wt, r, t);
}

uint64_t sbp_polar_div(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w1);
    sbp_polar_t b = sbp_polar_unpack(wr, wt, w2);
    uint64_t r = sbp_wline_sub(wr, (uint64_t)1ULL << (wr - 1), a.rho, b.rho);
    uint64_t t = sbp_wline_sub(wt, 0, a.theta, b.theta);
    return sbp_polar_pack(wr, wt, r, t);
}

uint64_t sbp_polar_add(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w1);
    sbp_polar_t b = sbp_polar_unpack(wr, wt, w2);
    return sbp_polar_pack(wr, wt, sbp_wline_add(wr, 0, a.rho, b.rho), sbp_wline_add(wt, 0, a.theta, b.theta));
}

uint64_t sbp_polar_sub(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w1);
    sbp_polar_t b = sbp_polar_unpack(wr, wt, w2);
    return sbp_polar_pack(wr, wt, sbp_wline_sub(wr, 0, a.rho, b.rho), sbp_wline_sub(wt, 0, a.theta, b.theta));
}

uint64_t sbp_polar_conj(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w);
    return sbp_polar_pack(wr, wt, a.rho, sbp_wline_reflect(wt, 0, a.theta));
}

uint64_t sbp_polar_recip(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w);
    uint64_t mr = (uint64_t)1ULL << (wr - 1);
    return sbp_polar_pack(wr, wt, sbp_wline_reflect(wr, mr, a.rho), sbp_wline_reflect(wt, 0, a.theta));
}

uint64_t sbp_polar_neg(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w);
    uint64_t half_turn = (uint64_t)1ULL << (wt - 1);
    return sbp_polar_pack(wr, wt, a.rho, a.theta ^ half_turn);
}

uint64_t sbp_polar_rot90(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t a = sbp_polar_unpack(wr, wt, w);
    uint64_t q_turn = (uint64_t)1ULL << (wt - 2);
    return sbp_polar_pack(wr, wt, a.rho, sbp_wline_add(wt, 0, a.theta, q_turn));
}

uint64_t sbp_cx_recip(uint8_t wr, uint8_t wt, uint64_t w) {
    uint64_t m = u64_mask((uint8_t)(wr + wt));
    return (w & m) ^ m;
}
uint64_t sbp_cx_conj(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & u64_mask((uint8_t)(wr + wt))) ^ u64_mask(wt);
}
uint64_t sbp_cx_rad(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & u64_mask((uint8_t)(wr + wt))) ^ (u64_mask(wr) << wt);
}
uint64_t sbp_cx_neg(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & u64_mask((uint8_t)(wr + wt))) ^ ((uint64_t)1ULL << (wt - 1));
}
uint64_t sbp_cx_imag(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & u64_mask((uint8_t)(wr + wt))) ^ u64_mask((uint8_t)(wt - 1));
}
uint64_t sbp_cx_rot90(uint8_t wr, uint8_t wt, uint64_t w) {
    return sbp_polar_rot90(wr, wt, w);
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

    uint8_t mn = from_fmt->lin_bits < to_fmt->lin_bits ? from_fmt->lin_bits : to_fmt->lin_bits;
    sbp_u128 r_to   = (sbp_u128)1U << (to_fmt->lin_bits - mn);
    sbp_u128 r_from = (sbp_u128)1U << (from_fmt->lin_bits - mn);
    sbp_u128 s_num  = abs_i128(from_fmt->base.scale_num) * abs_i128(to_fmt->base.scale_den);
    sbp_u128 s_den  = abs_i128(from_fmt->base.scale_den) * abs_i128(to_fmt->base.scale_num);
    bool flip_d     = (from_fmt->base.scale_num < 0) != (to_fmt->base.scale_num < 0);
    bool d_neg      = (d < 0) != flip_d;
    bool ovf        = false;
    sbp_u128 mag    = u256_mul_div_round(abs_i128(d) * r_to, s_num, r_from * s_den, &ovf);

    sbp_i128 target;
    if (ovf || mag > ((sbp_u128)1U << 120)) {
        target = d_neg ? -((sbp_i128)1 << 120) : ((sbp_i128)1 << 120);
    } else {
        sbp_i128 d_to = (d == 0) ? 0 : (d_neg ? -(sbp_i128)mag : (sbp_i128)mag);
        target = (sbp_i128)to_fmt->one + d_to;
    }
    return clamp_pos_rail(to_fmt, target, neg);
}

uint64_t sbp_convert_offset_format(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt, uint64_t w) {
    sbp_class_t cls = sbp_classify(from_fmt, w);
    if (cls == SBP_CLS_ZERO) return to_fmt->zero;
    if (cls == SBP_CLS_NEG_INF) return to_fmt->neg_inf;
    if (cls == SBP_CLS_POS_INF) return to_fmt->pos_inf;
    if (cls == SBP_CLS_NAN) return to_fmt->nan;
    bool neg = (cls == SBP_CLS_FINITE_NEG);
    uint64_t c = w & from_fmt->mask;
    uint64_t d = neg ? ((from_fmt->msb - 1ULL) - c) : (c - from_fmt->msb);
    if ((from_fmt->base.scale_num < 0) != (to_fmt->base.scale_num < 0)) neg = !neg;

    uint8_t mn = from_fmt->lin_bits < to_fmt->lin_bits ? from_fmt->lin_bits : to_fmt->lin_bits;
    sbp_u128 r_to   = (sbp_u128)1U << (to_fmt->lin_bits - mn);
    sbp_u128 r_from = (sbp_u128)1U << (from_fmt->lin_bits - mn);
    sbp_u128 s_num  = abs_i128(from_fmt->base.scale_num) * abs_i128(to_fmt->base.scale_den);
    sbp_u128 s_den  = abs_i128(from_fmt->base.scale_den) * abs_i128(to_fmt->base.scale_num);
    bool ovf = false;
    sbp_u128 d_to = u256_mul_div_round((sbp_u128)d * r_to, s_num, r_from * s_den, &ovf);
    sbp_u128 max_d = (sbp_u128)(to_fmt->largest_pos - to_fmt->msb);
    if (ovf || d_to > max_d) return neg ? to_fmt->neg_inf : to_fmt->pos_inf;
    return neg ? ((to_fmt->msb - 1ULL) - (uint64_t)d_to) : (to_fmt->msb + (uint64_t)d_to);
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

static const double SBP_LN2_HI   = 0.6931471803691238;
static const double SBP_LN2_LO   = 1.9082149292705877e-10;
static const double SBP_LN2_FULL = 0.69314718055994530942;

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
    if (approx > 710.0) return neg ? -INFINITY : INFINITY;
    if (approx < -746.0) return 0.0;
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

static double round_half_away_f64(double v) {
    return v < 0.0 ? -floor(-v + 0.5) : floor(v + 0.5);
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
        sbp_i128 hi_shift = (sbp_i128)llround((double)e * SBP_LN2_HI * 4294967296.0) << (fmt->lin_bits - 32);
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
    bool inv = ln_base < 0.0;
    uint64_t out;
    if (target < (sbp_i128)fmt->smallest_pos) out = inv ? fmt->pos_inf : fmt->zero;
    else if (target > (sbp_i128)fmt->largest_pos) out = inv ? fmt->zero : fmt->pos_inf;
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
    sbp_i128 r0 = (sbp_i128)a, r1 = (sbp_i128)b;
    sbp_i128 s0 = 1, s1 = 0, t0 = 0, t1 = 1;
    while (r1 != 0) {
        sbp_i128 q = ((sbp_i128)2 * r0 + (r0 >= 0 ? r1 : -r1)) / ((sbp_i128)2 * r1);
        sbp_i128 r2 = r0 - q * r1;
        sbp_i128 s2 = s0 - q * s1;
        sbp_i128 t2 = t0 - q * t1;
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
    for (int64_t d = 1; (sbp_i128)d * d <= (sbp_i128)n; d++) {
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
    for (int64_t d = 2; (sbp_i128)d * d <= (sbp_i128)n; d++) {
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
    for (int64_t d = 2; (sbp_i128)d * d <= (sbp_i128)n; d++) {
        if (n % d == 0) {
            rad *= d;
            while (n % d == 0) n /= d;
        }
    }
    if (n > 1) rad *= n;
    return rad;
}

sbp_i128 sbp_lattice_covolume2(int64_t a, int64_t b, int64_t c, int64_t d) {
    sbp_i128 det = (sbp_i128)a * d - (sbp_i128)b * c;
    return det < 0 ? -det : det;
}

bool sbp_mod_inverse(int64_t a, int64_t m, int64_t *out) {
    sbp_kuttaka_t k = sbp_kuttaka_gcd(a, m);
    if (k.gcd != 1) return false;
    *out = (int64_t)sbp_mod_euc(k.x, (sbp_u128)m);
    return true;
}

sbp_i128 sbp_affine_cocycle(sbp_i128 M, sbp_i128 shift, sbp_i128 p) {
    return sbp_line_add(M, p, shift);
}

sbp_i128 sbp_eisenstein_norm(int64_t a, int64_t b) {
    sbp_i128 A = (sbp_i128)a, B = (sbp_i128)b;
    return A * A - A * B + B * B;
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

sbp_hyp_pair_t sbp_hyperbolic_pair(sbp_i128 M, sbp_i128 p) {
    sbp_i128 ref = sbp_line_reflect(M, p);
    sbp_hyp_pair_t h = { p, ref, sbp_line_add(M, p, ref) };
    return h;
}

sbp_i128 sbp_elliptic_discriminant(int64_t a, int64_t b) {
    sbp_i128 A = (sbp_i128)a, B = (sbp_i128)b;
    return (sbp_i128)(-16) * ((sbp_i128)4 * A * A * A + (sbp_i128)27 * B * B);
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
    sbp_i128 a = (sbp_i128)g11, b = (sbp_i128)g12, c = (sbp_i128)g22;
    sbp_tensor2_t t = { a + c, a * c - b * b, a - c, b };
    return t;
}

sbp_i128 sbp_halfspace_defect(const int64_t *coeffs, const int64_t *x, size_t dim, int64_t rhs) {
    sbp_i128 dot = 0;
    for (size_t i = 0; i < dim; i++) dot += (sbp_i128)coeffs[i] * (sbp_i128)x[i];
    sbp_i128 diff = dot - (sbp_i128)rhs;
    return diff > 0 ? diff : 0;
}

bool sbp_polyhedron_ok(const int64_t *coeffs_flat, const int64_t *rhs, size_t num_hs, size_t dim, const int64_t *x) {
    for (size_t h = 0; h < num_hs; h++) {
        if (sbp_halfspace_defect(coeffs_flat + h * dim, x, dim, rhs[h]) != 0) return false;
    }
    return true;
}
