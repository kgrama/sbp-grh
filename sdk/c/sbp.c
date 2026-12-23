/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/*
 * SBP C11 SDK — Core Format, Unit-Offset Primitives, Slow Paths & Layer 1 Pure-Integer Ops
 */
#include "sbp_internal.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#if !defined(__STDC_NO_ATOMICS__)
#include <stdatomic.h>
#endif

#define SBP_SCALE_NAME_SLOTS 256
#define SBP_SCALE_NAME_LEN   96
#define SBP_SCALE_RING_SLOTS 64

static char sbp_scale_names_[SBP_SCALE_NAME_SLOTS][SBP_SCALE_NAME_LEN];
static size_t sbp_scale_names_count_ = 0;
static char sbp_scale_ring_[SBP_SCALE_RING_SLOTS][SBP_SCALE_NAME_LEN];
static size_t sbp_scale_ring_idx_ = 0;
#if !defined(__STDC_NO_ATOMICS__)
static atomic_flag sbp_scale_lock_ = ATOMIC_FLAG_INIT;
static inline void sbp_scale_lock(void) {
    while (atomic_flag_test_and_set_explicit(&sbp_scale_lock_, memory_order_acquire)) {}
}
static inline void sbp_scale_unlock(void) {
    atomic_flag_clear_explicit(&sbp_scale_lock_, memory_order_release);
}
#else
static inline void sbp_scale_lock(void) {}
static inline void sbp_scale_unlock(void) {}
#endif

static const char *intern_scaled_name(const char *base_name, uint64_t k) {
    char buf[SBP_SCALE_NAME_LEN];
    snprintf(buf, sizeof(buf), "%s^%" PRIu64, base_name ? base_name : "generic", k);
    sbp_scale_lock();
    for (size_t i = 0; i < sbp_scale_names_count_; i++) {
        if (strcmp(sbp_scale_names_[i], buf) == 0) {
            sbp_scale_unlock();
            return sbp_scale_names_[i];
        }
    }
    const char *out;
    if (sbp_scale_names_count_ < SBP_SCALE_NAME_SLOTS) {
        memcpy(sbp_scale_names_[sbp_scale_names_count_], buf, sizeof(buf));
        out = sbp_scale_names_[sbp_scale_names_count_++];
    } else {
        size_t slot = sbp_scale_ring_idx_++ % SBP_SCALE_RING_SLOTS;
        memcpy(sbp_scale_ring_[slot], buf, sizeof(buf));
        out = sbp_scale_ring_[slot];
    }
    sbp_scale_unlock();
    return out;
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
        return SBP_BASE_E;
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
    b.name      = intern_scaled_name(b.name, k);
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
    f.mask         = sbp_u64_mask_(f.width);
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
    sbp_u128 g1 = gcd_u128(a, den);
    a /= g1; den /= g1;
    sbp_u128 g2 = gcd_u128(b, den);
    b /= g2; den /= g2;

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

static uint64_t ceil_div_u128(sbp_u128 num, sbp_u128 den) {
    return num == 0U ? 0ULL : (uint64_t)((num + den - 1U) / den);
}

static uint64_t clamp_pos_rail(const sbp_format_t *fmt, sbp_i128 target) {
    if (fmt->base.scale_num < 0) {
        return sbp_clamp_pos_rail_bounded_(fmt, target, fmt->pos_inf, fmt->zero);
    }
    return sbp_clamp_pos_rail_bounded_(fmt, target, fmt->zero, fmt->pos_inf);
}

static sbp_op_result_t recover_pos_disp(const sbp_format_t *fmt, sbp_i128 d) {
    sbp_i128 raw_pos = (sbp_i128)fmt->one + d;
    if (raw_pos >= (sbp_i128)fmt->smallest_pos && raw_pos <= (sbp_i128)fmt->largest_pos) {
        return sbp_make_op_res_inline_(fmt, (uint64_t)raw_pos, 1ULL);
    }
    sbp_u128 max_d = d > 0 ? (sbp_u128)(fmt->largest_pos - fmt->one) : (sbp_u128)(fmt->one - fmt->smallest_pos);
    uint64_t k     = ceil_div_u128(abs_i128(d), max_d);
    sbp_i128 d_reb = sbp_round_half_away(d, (sbp_i128)k);
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    uint64_t pos_w = (uint64_t)((sbp_i128)out_fmt.one + d_reb);
    return sbp_make_op_res_inline_(&out_fmt, pos_w, k);
}

static bool unit_mul_sentinels(const sbp_format_t *fmt, uint64_t A, uint64_t B, uint64_t *out) {
    if (A == fmt->nan || B == fmt->nan) { *out = fmt->nan; return true; }
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    bool a_z = (A == fmt->zero), b_z = (B == fmt->zero);
    if ((a_z && b_inf) || (a_inf && b_z)) { *out = fmt->nan; return true; }
    if (a_z || b_z) { *out = fmt->zero; return true; }
    if (a_inf || b_inf) {
        *out = ((A < fmt->msb) != (B < fmt->msb)) ? fmt->neg_inf : fmt->pos_inf;
        return true;
    }
    return false;
}

static bool unit_div_sentinels(const sbp_format_t *fmt, uint64_t A, uint64_t B, uint64_t *out) {
    if (A == fmt->nan || B == fmt->nan) { *out = fmt->nan; return true; }
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    bool a_z = (A == fmt->zero), b_z = (B == fmt->zero);
    if ((a_z && b_z) || (a_inf && b_inf)) { *out = fmt->nan; return true; }
    if (b_z) { *out = A < fmt->msb ? fmt->neg_inf : fmt->pos_inf; return true; }
    if (a_z || b_inf) { *out = fmt->zero; return true; }
    if (a_inf) {
        *out = ((A < fmt->msb) != (B < fmt->msb)) ? fmt->neg_inf : fmt->pos_inf;
        return true;
    }
    return false;
}

static void unit_geo_displacements(const sbp_format_t *fmt, uint64_t A, uint64_t B,
                                   sbp_i128 *da_out, sbp_i128 *db_out, bool *res_neg_out) {
    bool neg_a = A < fmt->msb, neg_b = B < fmt->msb;
    *res_neg_out = neg_a != neg_b;
    uint64_t pos_a = neg_a ? sbp_neg(fmt, A) : A;
    uint64_t pos_b = neg_b ? sbp_neg(fmt, B) : B;
    *da_out = (sbp_i128)pos_a - (sbp_i128)fmt->one;
    *db_out = (sbp_i128)pos_b - (sbp_i128)fmt->one;
}

sbp_op_result_t sbp_unit_mul_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask, sent = 0;
    if (unit_mul_sentinels(fmt, A, B, &sent)) return sbp_make_op_res_inline_(fmt, sent, 1ULL);
    sbp_i128 da = 0, db = 0;
    bool res_neg = false;
    unit_geo_displacements(fmt, A, B, &da, &db, &res_neg);
    sbp_op_result_t r = recover_pos_disp(fmt, da + db);
    if (res_neg) r.word = sbp_neg(&r.fmt, r.word);
    return r;
}

sbp_op_result_t sbp_unit_div_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask, sent = 0;
    if (unit_div_sentinels(fmt, A, B, &sent)) return sbp_make_op_res_inline_(fmt, sent, 1ULL);
    sbp_i128 da = 0, db = 0;
    bool res_neg = false;
    unit_geo_displacements(fmt, A, B, &da, &db, &res_neg);
    sbp_op_result_t r = recover_pos_disp(fmt, da - db);
    if (res_neg) r.word = sbp_neg(&r.fmt, r.word);
    return r;
}

uint64_t sbp_unit_mul_sat_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask, sent = 0;
    if (unit_mul_sentinels(fmt, A, B, &sent)) return sent;
    sbp_i128 da = 0, db = 0;
    bool res_neg = false;
    unit_geo_displacements(fmt, A, B, &da, &db, &res_neg);
    uint64_t pos_w = clamp_pos_rail(fmt, (sbp_i128)fmt->one + da + db);
    return res_neg ? sbp_neg(fmt, pos_w) : pos_w;
}

uint64_t sbp_unit_div_sat_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t A = a & fmt->mask, B = b & fmt->mask, sent = 0;
    if (unit_div_sentinels(fmt, A, B, &sent)) return sent;
    sbp_i128 da = 0, db = 0;
    bool res_neg = false;
    unit_geo_displacements(fmt, A, B, &da, &db, &res_neg);
    uint64_t pos_w = clamp_pos_rail(fmt, (sbp_i128)fmt->one + da - db);
    return res_neg ? sbp_neg(fmt, pos_w) : pos_w;
}

static bool vadd_sentinels(const sbp_format_t *fmt, uint64_t A, uint64_t B, uint64_t *out) {
    if (A == fmt->nan || B == fmt->nan) { *out = fmt->nan; return true; }
    bool a_inf = (A == fmt->pos_inf || A == fmt->neg_inf);
    bool b_inf = (B == fmt->pos_inf || B == fmt->neg_inf);
    if (a_inf && b_inf) { *out = (A == B) ? A : fmt->nan; return true; }
    if (a_inf) { *out = A; return true; }
    if (b_inf) { *out = B; return true; }
    if (A == fmt->zero) { *out = B; return true; }
    if (B == fmt->zero) { *out = A; return true; }
    return false;
}

/* Exact Coq P00F.vadd slow path: vadd(A, B, cin) = A + B - msb + (same_sign ^ carry) */
static bool vadd_try_resolve(const sbp_format_t *fmt, uint64_t A, uint64_t B,
                             uint64_t *resolved_out, uint64_t *overflow_w_out, bool *res_neg_out) {
    uint64_t sent = 0;
    if (vadd_sentinels(fmt, A, B, &sent)) { *resolved_out = sent; return true; }
    const uint64_t mask = fmt->mask;
    const uint64_t msb = fmt->msb;
    const uint64_t sum = A + B;
    const bool carry = (sum < A) || (sum > mask);
    if (!carry && sum == mask) { *resolved_out = fmt->zero; return true; }
    const bool same_sign = ((A ^ B) & msb) == 0ULL;
    const uint64_t w = (sum - msb + (uint64_t)(same_sign ^ carry)) & mask;
    if (!same_sign) { *resolved_out = w; return true; }
    const bool res_neg = A < msb;
    if (res_neg ? (w >= 2ULL && w < msb) : (w >= msb && w <= fmt->largest_pos)) {
        *resolved_out = w;
        return true;
    }
    *overflow_w_out = w;
    *res_neg_out = res_neg;
    return false;
}

sbp_op_result_t sbp_log_offset_add_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t resolved = 0, w = 0;
    bool res_neg = false;
    if (vadd_try_resolve(fmt, a & fmt->mask, b & fmt->mask, &resolved, &w, &res_neg)) {
        return sbp_make_op_res_inline_(fmt, resolved, 1ULL);
    }
    const uint64_t msb = fmt->msb;
    const uint64_t mp_neg = msb - 1ULL;
    const uint64_t d_res = (res_neg ? (mp_neg - w) : (w - msb)) & fmt->mask;
    const uint64_t max_d = fmt->largest_pos - msb;
    const uint64_t k = 1ULL + (d_res - 1ULL) / max_d;
    uint64_t q = d_res / k;
    const uint64_t r = d_res % k;
    if (r >= k - r) q += 1ULL;
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    return sbp_make_op_res_inline_(&out_fmt, res_neg ? (mp_neg - q) : (msb + q), k);
}

uint64_t sbp_log_offset_add_sat_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t resolved = 0, w = 0;
    bool res_neg = false;
    if (vadd_try_resolve(fmt, a & fmt->mask, b & fmt->mask, &resolved, &w, &res_neg)) {
        return resolved;
    }
    return res_neg ? fmt->neg_inf : fmt->pos_inf;
}

sbp_i128 sbp_rebase_word(sbp_i128 M, sbp_i128 p, sbp_base_t from_base, sbp_base_t to_base) {
    sbp_i128 num = from_base.scale_num * to_base.scale_den;
    sbp_i128 den = from_base.scale_den * to_base.scale_num;
    return M + sbp_floor_div((p - M) * num, den);
}

sbp_recover_t sbp_overflow_recover_op(const sbp_format_t *fmt, sbp_i128 M, sbp_i128 raw, sbp_i128 lo, sbp_i128 hi) {
    if (raw >= lo && raw <= hi) {
        return sbp_make_op_res_inline_(fmt, (uint64_t)raw, 1ULL);
    }
    sbp_i128 d = raw - M;
    sbp_u128 max_d = d > 0 ? (sbp_u128)(hi - M) : (sbp_u128)(M - lo);
    uint64_t k = ceil_div_u128(abs_i128(d), max_d);
    uint64_t w = (uint64_t)(M + sbp_round_half_away(d, (sbp_i128)k));
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    return sbp_make_op_res_inline_(&out_fmt, w, k);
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
    return ((rho & sbp_u64_mask_(wr)) << wt) | (theta & sbp_u64_mask_(wt));
}

sbp_polar_t sbp_polar_unpack(uint8_t wr, uint8_t wt, uint64_t w) {
    sbp_polar_t p = { (w >> wt) & sbp_u64_mask_(wr), w & sbp_u64_mask_(wt) };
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
    uint64_t m = sbp_u64_mask_((uint8_t)(wr + wt));
    return (w & m) ^ m;
}
uint64_t sbp_cx_conj(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & sbp_u64_mask_((uint8_t)(wr + wt))) ^ sbp_u64_mask_(wt);
}
uint64_t sbp_cx_rad(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & sbp_u64_mask_((uint8_t)(wr + wt))) ^ (sbp_u64_mask_(wr) << wt);
}
uint64_t sbp_cx_neg(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & sbp_u64_mask_((uint8_t)(wr + wt))) ^ ((uint64_t)1ULL << (wt - 1));
}
uint64_t sbp_cx_imag(uint8_t wr, uint8_t wt, uint64_t w) {
    return (w & sbp_u64_mask_((uint8_t)(wr + wt))) ^ sbp_u64_mask_((uint8_t)(wt - 1));
}
uint64_t sbp_cx_rot90(uint8_t wr, uint8_t wt, uint64_t w) {
    return sbp_polar_rot90(wr, wt, w);
}

static bool map_sentinel_word(sbp_class_t cls, const sbp_format_t *to_fmt, uint64_t *out) {
    if (cls == SBP_CLS_ZERO)    { *out = to_fmt->zero; return true; }
    if (cls == SBP_CLS_NEG_INF) { *out = to_fmt->neg_inf; return true; }
    if (cls == SBP_CLS_POS_INF) { *out = to_fmt->pos_inf; return true; }
    if (cls == SBP_CLS_NAN)     { *out = to_fmt->nan; return true; }
    return false;
}

static sbp_u128 scale_disp_between_formats(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt,
                                           sbp_u128 mag_from, bool *ovf_out) {
    uint8_t mn = from_fmt->lin_bits < to_fmt->lin_bits ? from_fmt->lin_bits : to_fmt->lin_bits;
    sbp_u128 r_to   = (sbp_u128)1U << (to_fmt->lin_bits - mn);
    sbp_u128 r_from = (sbp_u128)1U << (from_fmt->lin_bits - mn);
    sbp_u128 s_num  = abs_i128(from_fmt->base.scale_num) * abs_i128(to_fmt->base.scale_den);
    sbp_u128 s_den  = abs_i128(from_fmt->base.scale_den) * abs_i128(to_fmt->base.scale_num);
    return u256_mul_div_round(mag_from * r_to, s_num, r_from * s_den, ovf_out);
}

uint64_t sbp_convert_format(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt, uint64_t w) {
    sbp_class_t cls = sbp_classify(from_fmt, w);
    uint64_t sent = 0;
    if (map_sentinel_word(cls, to_fmt, &sent)) return sent;
    bool neg = (cls == SBP_CLS_FINITE_NEG);
    uint64_t pos_w = neg ? sbp_neg(from_fmt, w) : (w & from_fmt->mask);
    sbp_i128 d = (sbp_i128)pos_w - (sbp_i128)from_fmt->one;

    bool flip_d = (from_fmt->base.scale_num < 0) != (to_fmt->base.scale_num < 0);
    bool d_neg  = (d < 0) != flip_d;
    bool ovf    = false;
    sbp_u128 mag = scale_disp_between_formats(from_fmt, to_fmt, abs_i128(d), &ovf);

    sbp_i128 target;
    if (ovf || mag > ((sbp_u128)1U << 120)) {
        target = d_neg ? -((sbp_i128)1 << 120) : ((sbp_i128)1 << 120);
    } else {
        sbp_i128 d_to = (d == 0) ? 0 : (d_neg ? -(sbp_i128)mag : (sbp_i128)mag);
        target = (sbp_i128)to_fmt->one + d_to;
    }
    uint64_t pos_out = clamp_pos_rail(to_fmt, target);
    return neg ? sbp_neg(to_fmt, pos_out) : pos_out;
}

uint64_t sbp_convert_offset_format(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt, uint64_t w) {
    sbp_class_t cls = sbp_classify(from_fmt, w);
    uint64_t sent = 0;
    if (map_sentinel_word(cls, to_fmt, &sent)) return sent;
    bool neg = (cls == SBP_CLS_FINITE_NEG);
    uint64_t c = w & from_fmt->mask;
    uint64_t d = neg ? ((from_fmt->msb - 1ULL) - c) : (c - from_fmt->msb);
    if ((from_fmt->base.scale_num < 0) != (to_fmt->base.scale_num < 0)) neg = !neg;

    bool ovf = false;
    sbp_u128 d_to = scale_disp_between_formats(from_fmt, to_fmt, (sbp_u128)d, &ovf);
    sbp_u128 max_d = (sbp_u128)(to_fmt->largest_pos - to_fmt->msb);
    if (ovf || d_to > max_d) return neg ? to_fmt->neg_inf : to_fmt->pos_inf;
    return neg ? ((to_fmt->msb - 1ULL) - (uint64_t)d_to) : (to_fmt->msb + (uint64_t)d_to);
}

uint64_t sbp_rcyl_pack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t rho, uint64_t theta, uint64_t beta) {
    return ((((rho & sbp_u64_mask_(wr)) << wt) | (theta & sbp_u64_mask_(wt))) << wb) | (beta & sbp_u64_mask_(wb));
}

sbp_rcyl_t sbp_rcyl_unpack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t q) {
    sbp_rcyl_t c = {
        (q >> (wt + wb)) & sbp_u64_mask_(wr),
        (q >> wb) & sbp_u64_mask_(wt),
        q & sbp_u64_mask_(wb)
    };
    return c;
}

uint8_t sbp_sentinel2_neg(uint8_t s) {
    uint8_t v = s & 3U;
    return (v == 0U || v == 3U) ? v : (uint8_t)(3U - v);
}
