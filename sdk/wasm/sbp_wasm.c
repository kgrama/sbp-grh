/*
 * SBP 4/8/16/32-bit Pure-Integer WebAssembly SDK (wasm32, freestanding)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly 4, 8, 16, and 32-bit presets only (0=SBP4, 1=SBP8, 2=SBP16, 3=SBP32).
 * Zero IEEE floating-point types or ops. Zero libc. Zero host imports. Zero 128-bit math.
 * Implements P00-P00G, narrowed P06 scale_at(n, W), P07/P08 CSD shift-add ladders,
 * and Layer 1 cylinders (N01-N08), derived from the Rocq/Coq 9.1.1 engine.
 */
#include <stdint.h>

#define SBP_EXPORT(name) __attribute__((export_name(name)))

/* Linear-memory scratch buffer (4096 x u32 = 16 KiB) for zero-copy batch ops */
#define SBP_SCRATCH_WORDS 4096u
static uint32_t g_scratch[SBP_SCRATCH_WORDS];

SBP_EXPORT("sbp_scratch_ptr")
uint32_t sbp_scratch_ptr(void) { return (uint32_t)(uintptr_t)&g_scratch[0]; }

SBP_EXPORT("sbp_scratch_cap")
uint32_t sbp_scratch_cap(void) { return SBP_SCRATCH_WORDS; }

/* ========================================================================= */
/* 1. PRESETS & WORD STRUCTURE (STRICTLY 4, 8, 16, 32-BIT)                   */
/* ========================================================================= */

typedef struct {
    uint32_t width;
    uint32_t idx_bits;
    uint32_t lin_bits;
    uint32_t rdx;
    uint32_t mask;
    uint32_t msb;
    uint32_t one;
    uint32_t neg_one;
    uint32_t largest_pos;
    uint32_t pos_inf;
    uint32_t nan;
} sbp_fmt_t;

static inline sbp_fmt_t fmt_of(uint32_t preset) {
    static const uint8_t W[4] = { 4u, 8u, 16u, 32u };
    static const uint8_t I[4] = { 2u, 3u,  5u,  9u };
    static const uint8_t L[4] = { 2u, 5u, 11u, 23u };
    uint32_t idx = preset & 3u;
    uint32_t w = W[idx], ib = I[idx], lb = L[idx];
    uint32_t rdx = 1u << lb;
    uint32_t half = 1u << (ib - 1u);
    uint32_t quarter = 1u << (ib - 2u);
    uint32_t mask = (w >= 32u) ? 0xFFFFFFFFu : ((1u << w) - 1u);
    uint32_t msb = 1u << (w - 1u);
    uint32_t one = (half + quarter) * rdx;
    sbp_fmt_t f;
    f.width = w;
    f.idx_bits = ib;
    f.lin_bits = lb;
    f.rdx = rdx;
    f.mask = mask;
    f.msb = msb;
    f.one = one;
    f.neg_one = mask - one;
    f.largest_pos = mask - 2u;
    f.pos_inf = mask - 1u;
    f.nan = mask;
    return f;
}

static inline uint32_t mask_bits(uint32_t bits) {
    if (bits == 0u) return 0u;
    return bits >= 32u ? 0xFFFFFFFFu : ((1u << bits) - 1u);
}

static inline uint64_t pack_res(uint32_t sf, uint32_t word) {
    return ((uint64_t)sf << 32) | (uint64_t)word;
}

static inline uint32_t abs_i32(int32_t x) {
    return x < 0 ? (uint32_t)(-(x + 1)) + 1u : (uint32_t)x;
}

static inline uint32_t ceil_div_u32(uint32_t num, uint32_t den) {
    if (num == 0u) return 0u;
    return 1u + (num - 1u) / den;
}

static inline uint32_t round_half_away_u32(uint32_t num, uint32_t den) {
    uint32_t q = num / den;
    uint32_t r = num % den;
    if (r >= den - r) q += 1u;
    return q;
}

/* Exact arithmetic floor shift matching Rocq Z.shiftr (toward -infinity). */
static inline int32_t floor_shr_i32(int32_t v, int32_t sh) {
    if (sh == 0) return v;
    if (sh < 0) return (int32_t)((uint32_t)v << (uint32_t)(-sh));
    if (sh >= 32) return v < 0 ? -1 : 0;
    if (v >= 0) return (int32_t)((uint32_t)v >> (uint32_t)sh);
    return (int32_t)(~((~(uint32_t)v) >> (uint32_t)sh));
}

static inline uint32_t neg_word(sbp_fmt_t f, uint32_t w) {
    uint32_t c = w & f.mask;
    if (c == 0u || c == f.nan) return c;
    return f.mask - c;
}

SBP_EXPORT("sbp_width")       uint32_t sbp_width(uint32_t preset)       { return fmt_of(preset).width; }
SBP_EXPORT("sbp_idx_bits")    uint32_t sbp_idx_bits(uint32_t preset)    { return fmt_of(preset).idx_bits; }
SBP_EXPORT("sbp_lin_bits")    uint32_t sbp_lin_bits(uint32_t preset)    { return fmt_of(preset).lin_bits; }
SBP_EXPORT("sbp_rdx")         uint32_t sbp_rdx(uint32_t preset)         { return fmt_of(preset).rdx; }
SBP_EXPORT("sbp_mask")        uint32_t sbp_mask(uint32_t preset)        { return fmt_of(preset).mask; }
SBP_EXPORT("sbp_msb")         uint32_t sbp_msb(uint32_t preset)         { return fmt_of(preset).msb; }
SBP_EXPORT("sbp_one")         uint32_t sbp_one(uint32_t preset)         { return fmt_of(preset).one; }
SBP_EXPORT("sbp_neg_one")     uint32_t sbp_neg_one(uint32_t preset)     { return fmt_of(preset).neg_one; }
SBP_EXPORT("sbp_largest_pos") uint32_t sbp_largest_pos(uint32_t preset) { return fmt_of(preset).largest_pos; }
SBP_EXPORT("sbp_pos_inf")     uint32_t sbp_pos_inf(uint32_t preset)     { return fmt_of(preset).pos_inf; }
SBP_EXPORT("sbp_nan")         uint32_t sbp_nan(uint32_t preset)         { return fmt_of(preset).nan; }

SBP_EXPORT("sbp_pack_word")
uint32_t sbp_pack_word(uint32_t preset, uint32_t idx, uint32_t lin) {
    sbp_fmt_t f = fmt_of(preset);
    return ((idx << f.lin_bits) | (lin & (f.rdx - 1u))) & f.mask;
}

SBP_EXPORT("sbp_word_idx")
uint32_t sbp_word_idx(uint32_t preset, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    return (w & f.mask) >> f.lin_bits;
}

SBP_EXPORT("sbp_word_lin")
uint32_t sbp_word_lin(uint32_t preset, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    return w & (f.rdx - 1u);
}

SBP_EXPORT("sbp_classify")
uint32_t sbp_classify(uint32_t preset, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    uint32_t c = w & f.mask;
    if (c == 0u) return 0u;
    if (c == 1u) return 1u;
    if (c == f.pos_inf) return 4u;
    if (c == f.nan) return 5u;
    return c >= f.msb ? 3u : 2u;
}

SBP_EXPORT("sbp_is_sentinel")
uint32_t sbp_is_sentinel(uint32_t preset, uint32_t w) {
    uint32_t k = sbp_classify(preset, w);
    return (k == 0u || k == 1u || k == 4u || k == 5u) ? 1u : 0u;
}

SBP_EXPORT("sbp_sign_by_position")
uint32_t sbp_sign_by_position(uint32_t preset, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    return (w & f.mask) >= f.msb ? 1u : 0u;
}

SBP_EXPORT("sbp_neg")
uint32_t sbp_neg(uint32_t preset, uint32_t w) {
    return neg_word(fmt_of(preset), w);
}

/* ========================================================================= */
/* 2. CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)                              */
/* ========================================================================= */

SBP_EXPORT("sbp_line_add_mod")
uint32_t sbp_line_add_mod(uint32_t m, uint32_t mask, uint32_t p, uint32_t q) {
    return (p + q - m) & mask;
}

SBP_EXPORT("sbp_line_sub_mod")
uint32_t sbp_line_sub_mod(uint32_t m, uint32_t mask, uint32_t p, uint32_t q) {
    return (p - q + m) & mask;
}

SBP_EXPORT("sbp_line_reflect_mod")
uint32_t sbp_line_reflect_mod(uint32_t m, uint32_t mask, uint32_t p) {
    return (2u * m - p) & mask;
}

SBP_EXPORT("sbp_wline_add")
uint32_t sbp_wline_add(uint32_t bits, uint32_t m, uint32_t a, uint32_t b) {
    return (a + b - m) & mask_bits(bits);
}

SBP_EXPORT("sbp_wline_sub")
uint32_t sbp_wline_sub(uint32_t bits, uint32_t m, uint32_t a, uint32_t b) {
    return (a - b + m) & mask_bits(bits);
}

SBP_EXPORT("sbp_wline_reflect")
uint32_t sbp_wline_reflect(uint32_t bits, uint32_t m, uint32_t a) {
    return (2u * m - a) & mask_bits(bits);
}

SBP_EXPORT("sbp_line_add_i64")
int64_t sbp_line_add_i64(int64_t m, int64_t p, int64_t q) { return p + q - m; }

SBP_EXPORT("sbp_line_sub_i64")
int64_t sbp_line_sub_i64(int64_t m, int64_t p, int64_t q) { return p - q + m; }

SBP_EXPORT("sbp_line_reflect_i64")
int64_t sbp_line_reflect_i64(int64_t m, int64_t p) { return 2 * m - p; }

SBP_EXPORT("sbp_line_scale_i64")
int64_t sbp_line_scale_i64(int64_t m, uint32_t n, int64_t p) {
    int64_t nn = (int64_t)n;
    return nn * p - (nn - 1) * m;
}

static inline uint32_t clamp_pos_rail(sbp_fmt_t f, int64_t target, uint32_t res_neg, uint32_t inv_base) {
    uint32_t pos_out;
    if (target < (int64_t)f.msb) {
        pos_out = inv_base ? f.pos_inf : 0u;
    } else if (target > (int64_t)f.largest_pos) {
        pos_out = inv_base ? 0u : f.pos_inf;
    } else {
        pos_out = (uint32_t)target;
    }
    return res_neg ? neg_word(f, pos_out) : pos_out;
}

static inline uint64_t recover_pos_disp(sbp_fmt_t f, int64_t d, uint32_t res_neg) {
    int64_t raw_pos = (int64_t)f.one + d;
    if (raw_pos >= (int64_t)f.msb && raw_pos <= (int64_t)f.largest_pos) {
        uint32_t out = (uint32_t)raw_pos;
        return pack_res(1u, res_neg ? neg_word(f, out) : out);
    }
    uint32_t max_d = d > 0 ? (f.largest_pos - f.one) : (f.one - f.msb);
    uint32_t ad = (uint32_t)(d < 0 ? -d : d);
    uint32_t k = ceil_div_u32(ad, max_d);
    uint32_t mag = round_half_away_u32(ad, k);
    uint32_t pos_w = d < 0 ? (f.one - mag) : (f.one + mag);
    return pack_res(k, res_neg ? neg_word(f, pos_w) : pos_w);
}

static inline uint64_t unit_mul_core(sbp_fmt_t f, uint32_t a, uint32_t b, uint32_t inv_base, uint32_t auto_reb) {
    uint32_t A = a & f.mask, B = b & f.mask;
    if (A == f.nan || B == f.nan) return pack_res(1u, f.nan);
    uint32_t a_inf = (A == f.pos_inf || A == 1u);
    uint32_t b_inf = (B == f.pos_inf || B == 1u);
    uint32_t a_z = (A == 0u), b_z = (B == 0u);
    if ((a_z && b_inf) || (a_inf && b_z)) return pack_res(1u, f.nan);
    if (a_z || b_z) return pack_res(1u, 0u);
    uint32_t neg_a = A < f.msb, neg_b = B < f.msb;
    uint32_t res_neg = neg_a ^ neg_b;
    if (a_inf || b_inf) return pack_res(1u, res_neg ? 1u : f.pos_inf);
    uint32_t pos_a = neg_a ? neg_word(f, A) : A;
    uint32_t pos_b = neg_b ? neg_word(f, B) : B;
    int64_t d_sum = ((int64_t)pos_a - (int64_t)f.one) + ((int64_t)pos_b - (int64_t)f.one);
    if (auto_reb) return recover_pos_disp(f, d_sum, res_neg);
    return pack_res(1u, clamp_pos_rail(f, (int64_t)f.one + d_sum, res_neg, inv_base));
}

static inline uint64_t unit_div_core(sbp_fmt_t f, uint32_t a, uint32_t b, uint32_t inv_base, uint32_t auto_reb) {
    uint32_t A = a & f.mask, B = b & f.mask;
    if (A == f.nan || B == f.nan) return pack_res(1u, f.nan);
    uint32_t a_inf = (A == f.pos_inf || A == 1u);
    uint32_t b_inf = (B == f.pos_inf || B == 1u);
    uint32_t a_z = (A == 0u), b_z = (B == 0u);
    if ((a_z && b_z) || (a_inf && b_inf)) return pack_res(1u, f.nan);
    if (b_z) return pack_res(1u, A < f.msb ? 1u : f.pos_inf);
    if (a_z || b_inf) return pack_res(1u, 0u);
    uint32_t neg_a = A < f.msb, neg_b = B < f.msb;
    uint32_t res_neg = neg_a ^ neg_b;
    if (a_inf) return pack_res(1u, res_neg ? 1u : f.pos_inf);
    uint32_t pos_a = neg_a ? neg_word(f, A) : A;
    uint32_t pos_b = neg_b ? neg_word(f, B) : B;
    int64_t d_diff = ((int64_t)pos_a - (int64_t)f.one) - ((int64_t)pos_b - (int64_t)f.one);
    if (auto_reb) return recover_pos_disp(f, d_diff, res_neg);
    return pack_res(1u, clamp_pos_rail(f, (int64_t)f.one + d_diff, res_neg, inv_base));
}

SBP_EXPORT("sbp_unit_mul")       uint64_t sbp_unit_mul(uint32_t preset, uint32_t a, uint32_t b)                      { return unit_mul_core(fmt_of(preset), a, b, 0u, 1u); }
SBP_EXPORT("sbp_unit_div")       uint64_t sbp_unit_div(uint32_t preset, uint32_t a, uint32_t b)                      { return unit_div_core(fmt_of(preset), a, b, 0u, 1u); }
SBP_EXPORT("sbp_unit_recip")     uint64_t sbp_unit_recip(uint32_t preset, uint32_t a)                                { sbp_fmt_t f = fmt_of(preset); return unit_div_core(f, f.one, a, 0u, 1u); }
SBP_EXPORT("sbp_unit_mul_sat")   uint32_t sbp_unit_mul_sat(uint32_t preset, uint32_t a, uint32_t b, uint32_t inv)  { return (uint32_t)unit_mul_core(fmt_of(preset), a, b, inv, 0u); }
SBP_EXPORT("sbp_unit_div_sat")   uint32_t sbp_unit_div_sat(uint32_t preset, uint32_t a, uint32_t b, uint32_t inv)  { return (uint32_t)unit_div_core(fmt_of(preset), a, b, inv, 0u); }
SBP_EXPORT("sbp_unit_recip_sat") uint32_t sbp_unit_recip_sat(uint32_t preset, uint32_t a, uint32_t inv)              { sbp_fmt_t f = fmt_of(preset); return (uint32_t)unit_div_core(f, f.one, a, inv, 0u); }

static inline uint64_t log_offset_add_core(sbp_fmt_t f, uint32_t a, uint32_t b, uint32_t auto_reb) {
    uint32_t A = a & f.mask, B = b & f.mask;
    if (A == f.nan || B == f.nan) return pack_res(1u, f.nan);
    uint32_t a_inf = (A == f.pos_inf || A == 1u);
    uint32_t b_inf = (B == f.pos_inf || B == 1u);
    if (a_inf && b_inf) return pack_res(1u, A == B ? A : f.nan);
    if (a_inf) return pack_res(1u, A);
    if (b_inf) return pack_res(1u, B);
    if (A == 0u) return pack_res(1u, B);
    if (B == 0u) return pack_res(1u, A);
    if (B == neg_word(f, A)) return pack_res(1u, 0u);

    uint32_t mp_pos = f.msb;
    uint32_t mp_neg = f.msb - 1u;
    uint32_t neg_a = A < mp_pos, neg_b = B < mp_pos;
    uint32_t da = neg_a ? (mp_neg - A) : (A - mp_pos);
    uint32_t db = neg_b ? (mp_neg - B) : (B - mp_pos);

    uint32_t res_neg, d_res, carry = 0u;
    if (neg_a == neg_b) {
        res_neg = neg_a;
        d_res = da + db;
        carry = d_res < da ? 1u : 0u;
    } else if (da > db) {
        res_neg = neg_a;
        d_res = da - db;
    } else {
        res_neg = neg_b;
        d_res = db - da;
    }

    uint32_t max_d = f.largest_pos - mp_pos;
    if (!carry && d_res <= max_d) {
        uint32_t w = res_neg ? (mp_neg - d_res) : (mp_pos + d_res);
        return pack_res(1u, w);
    }
    if (!auto_reb) {
        return pack_res(1u, res_neg ? 1u : f.pos_inf);
    }
    uint64_t d_wide = ((uint64_t)carry << 32) | (uint64_t)d_res;
    uint64_t k = 1u + (d_wide - 1u) / (uint64_t)max_d;
    uint64_t q = d_wide / k;
    uint64_t r = d_wide % k;
    if (r >= k - r) q += 1u;
    uint32_t d_reb = (uint32_t)q;
    uint32_t w = res_neg ? (mp_neg - d_reb) : (mp_pos + d_reb);
    return pack_res((uint32_t)k, w);
}

SBP_EXPORT("sbp_log_offset_add")     uint64_t sbp_log_offset_add(uint32_t preset, uint32_t a, uint32_t b)     { return log_offset_add_core(fmt_of(preset), a, b, 1u); }
SBP_EXPORT("sbp_log_offset_sub")     uint64_t sbp_log_offset_sub(uint32_t preset, uint32_t a, uint32_t b)     { sbp_fmt_t f = fmt_of(preset); return log_offset_add_core(f, a, neg_word(f, b), 1u); }
SBP_EXPORT("sbp_log_offset_add_sat") uint32_t sbp_log_offset_add_sat(uint32_t preset, uint32_t a, uint32_t b) { return (uint32_t)log_offset_add_core(fmt_of(preset), a, b, 0u); }
SBP_EXPORT("sbp_log_offset_sub_sat") uint32_t sbp_log_offset_sub_sat(uint32_t preset, uint32_t a, uint32_t b) { sbp_fmt_t f = fmt_of(preset); return (uint32_t)log_offset_add_core(f, a, neg_word(f, b), 0u); }
SBP_EXPORT("sbp_log_offset_neg")     uint32_t sbp_log_offset_neg(uint32_t preset, uint32_t a)                 { return neg_word(fmt_of(preset), a); }

static inline uint64_t overflow_recover_raw(sbp_fmt_t f, uint32_t m, int64_t raw) {
    int64_t lo = (m >= f.msb) ? (int64_t)f.msb : 2;
    int64_t hi = (int64_t)f.largest_pos;
    if (raw >= lo && raw <= hi) return pack_res(1u, (uint32_t)raw);
    int64_t d = raw - (int64_t)m;
    uint64_t max_d = d > 0 ? (uint64_t)(hi - (int64_t)m) : (uint64_t)((int64_t)m - lo);
    uint64_t ad = (uint64_t)(d < 0 ? -d : d);
    uint64_t k = 1u + (ad - 1u) / max_d;
    uint64_t q = ad / k;
    uint64_t r = ad % k;
    if (r >= k - r) q += 1u;
    uint32_t w = d < 0 ? (uint32_t)((uint64_t)m - q) : (uint32_t)((uint64_t)m + q);
    return pack_res((uint32_t)k, w);
}

SBP_EXPORT("sbp_overflow_recover_add")
uint64_t sbp_overflow_recover_add(uint32_t preset, uint32_t m, uint32_t a, uint32_t b) {
    return overflow_recover_raw(fmt_of(preset), m, (int64_t)a + (int64_t)b - (int64_t)m);
}

SBP_EXPORT("sbp_overflow_recover_sub")
uint64_t sbp_overflow_recover_sub(uint32_t preset, uint32_t m, uint32_t a, uint32_t b) {
    return overflow_recover_raw(fmt_of(preset), m, (int64_t)a - (int64_t)b + (int64_t)m);
}

/* ========================================================================= */
/* 3. NARROWED P06 SCALES (scale_at(n, W)) & P07/P08 CSD SHIFT-ADD LADDERS   */
/* ========================================================================= */

/* Exact top 32 fractional bits and integer part from engine/P06_ScaleNumerators.v */
#define SBP_P06_SCALE_COUNT 24u
static const uint32_t P06_INT[SBP_P06_SCALE_COUNT] = {
    2u, 0u, 1u, 0u, 1u, 0u, 3u, 0u,
    1u, 0u, 1u, 0u, 3u, 0u, 1u, 0u,
    2u, 0u, 14u, 0u, 62u, 54u, 0u, 5u
};
static const uint32_t P06_FRAC32[SBP_P06_SCALE_COUNT] = {
    0x13FD8124u, 0x7B30B2BBu, 0x71547652u, 0xB17217F7u,
    0x4584846Cu, 0xC9541CBDu, 0x5269E12Fu, 0x4D104D42u,
    0xA419C045u, 0x9C00300Au, 0x250D048Eu, 0x51AD0FF7u,
    0x2263C27Eu, 0x8BC54E61u, 0xD4E1D502u, 0x61FD965Au,
    0x9CCC8C05u, 0x11E451BAu, 0x4EE46BF9u, 0x041EE9EEu,
    0x1FDFB7CFu, 0xC1411F66u, 0x2DDB99F6u, 0x951CE80Au
};

SBP_EXPORT("sbp_p06_scale_count")
uint32_t sbp_p06_scale_count(void) { return SBP_P06_SCALE_COUNT; }

/* Exact Coq Z.div(d * scale_at(n, W), 2^W) using pure 32-bit-wide product (u64, zero 128-bit). */
SBP_EXPORT("sbp_p06_rebase_disp")
int32_t sbp_p06_rebase_disp(uint32_t width, uint32_t scale_id, int32_t d) {
    if (d == 0 || scale_id >= SBP_P06_SCALE_COUNT) return 0;
    uint32_t w = (width == 4u || width == 8u || width == 16u || width == 32u) ? width : 32u;
    uint32_t frac_w = P06_FRAC32[scale_id] >> (32u - w);
    uint32_t ad = abs_i32(d);
    uint64_t p_frac = (uint64_t)ad * (uint64_t)frac_w;
    uint32_t q_frac = (uint32_t)(p_frac >> w);
    uint32_t r_frac = (uint32_t)(p_frac & mask_bits(w));
    uint32_t q_pos = ad * P06_INT[scale_id] + q_frac;
    if (d > 0) return (int32_t)q_pos;
    return r_frac != 0u ? (-(int32_t)q_pos - 1) : (-(int32_t)q_pos);
}

SBP_EXPORT("sbp_p06_rebase_word")
uint32_t sbp_p06_rebase_word(uint32_t preset, uint32_t mirror, uint32_t scale_id, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    int32_t d = (int32_t)(w & f.mask) - (int32_t)mirror;
    return (uint32_t)((int32_t)mirror + sbp_p06_rebase_disp(f.width, scale_id, d)) & f.mask;
}

/* Exact P07_CsdLadder.v / P08_CsdLadderTable.v tap lists filtered to sh <= 32. */
typedef struct {
    int8_t sh;
    int8_t sg;
} csd_tap_t;

typedef struct {
    uint16_t off;
    uint16_t len;
} csd_meta_t;

#define SBP_CSD_LADDER_COUNT 22u
static const csd_tap_t CSD_TAPS[242] = {
    /* 0: e2phi (9) */
    {-1,1},{4,1},{6,1},{15,-1},{17,-1},{24,1},{27,1},{30,1},{32,1},
    /* 1: phi2e (13) */
    {1,1},{6,-1},{8,-1},{10,1},{12,-1},{17,1},{18,1},{20,-1},{23,1},{25,1},{26,1},{30,-1},{32,-1},
    /* 2: silver_to_base2 (11) */
    {0,1},{2,1},{6,1},{7,1},{9,-1},{14,1},{17,1},{22,1},{25,1},{28,-1},{30,-1},
    /* 3: base2_to_silver (12) */
    {0,1},{2,-1},{5,1},{8,1},{10,1},{12,1},{14,1},{19,1},{22,-1},{25,1},{26,1},{31,-1},
    /* 4: base10_to_base2 (14) */
    {-2,1},{1,-1},{3,-1},{4,-1},{7,1},{9,1},{12,-1},{13,-1},{15,1},{19,-1},{24,1},{27,1},{28,1},{32,-1},
    /* 5: base2_to_base10 (11) */
    {2,1},{4,1},{7,-1},{8,-1},{12,1},{18,1},{20,1},{23,-1},{25,-1},{26,-1},{31,1},
    /* 6: e2trib (11) */
    {-1,1},{2,-1},{3,-1},{6,1},{11,1},{13,-1},{15,1},{18,-1},{26,1},{30,1},{32,1},
    /* 7: trib2e (7) */
    {1,1},{3,1},{6,-1},{18,1},{20,-1},{29,1},{31,1},
    /* 8: pi (11) */
    {0,1},{3,1},{6,1},{8,1},{12,1},{15,-1},{16,-1},{22,1},{25,1},{28,1},{31,-1},
    /* 9: plastic_to_silver (9) */
    {2,1},{4,1},{7,1},{10,-1},{12,-1},{15,-1},{16,-1},{20,1},{29,-1},
    /* 10: silver_to_plastic (11) */
    {-2,1},{0,-1},{3,1},{7,1},{9,1},{11,-1},{14,1},{18,-1},{23,1},{25,1},{31,-1},
    /* 11: phi2silver (12) */
    {1,1},{5,1},{6,1},{10,-1},{14,1},{16,1},{18,1},{20,1},{23,-1},{25,1},{27,-1},{32,1},
    /* 12: silver2phi (12) */
    {-1,1},{3,-1},{5,-1},{6,-1},{8,1},{11,-1},{15,1},{19,-1},{21,-1},{23,-1},{24,-1},{31,1},
    /* 13: silver_to_base10 (12) */
    {1,1},{3,-1},{7,1},{15,-1},{17,-1},{20,1},{21,1},{23,-1},{26,1},{27,1},{30,-1},{31,-1},
    /* 14: base10_to_silver (13) */
    {-1,1},{1,1},{3,1},{6,-1},{8,1},{10,-1},{12,1},{14,-1},{17,1},{20,1},{22,-1},{30,1},{32,1},
    /* 15: silver_to_lightms (10) */
    {4,1},{7,1},{11,-1},{14,1},{18,1},{20,1},{23,1},{26,-1},{30,-1},{32,-1},
    /* 16: lightms_to_silver (12) */
    {-4,1},{-1,-1},{2,1},{4,1},{8,-1},{11,-1},{14,1},{17,1},{20,-1},{22,-1},{29,-1},{31,1},
    /* 17: silver_to_avogadro (8) */
    {6,1},{11,1},{16,-1},{20,-1},{21,-1},{23,1},{28,-1},{32,-1},
    /* 18: avogadro_to_silver (8) */
    {-6,1},{-1,-1},{3,1},{11,-1},{18,-1},{21,-1},{26,-1},{28,1},
    /* 19: avogadro (12) */
    {-6,1},{-3,-1},{0,-1},{2,-1},{8,1},{10,1},{16,1},{19,1},{25,-1},{27,-1},{29,1},{32,-1},
    /* 20: s2i (11) */
    {3,1},{4,1},{7,-1},{11,-1},{14,-1},{17,-1},{19,1},{21,-1},{23,1},{29,-1},{31,-1},
    /* 21: i2s (13) */
    {-2,1},{-1,1},{1,-1},{4,1},{6,1},{8,1},{11,1},{14,-1},{16,1},{20,-1},{21,-1},{29,1},{31,1}
};

static const csd_meta_t CSD_META[SBP_CSD_LADDER_COUNT] = {
    {0,9}, {9,13}, {22,11}, {33,12}, {45,14}, {59,11}, {70,11}, {81,7},
    {88,11}, {99,9}, {108,11}, {119,12}, {131,12}, {143,12}, {155,13}, {168,10},
    {178,12}, {190,8}, {198,8}, {206,12}, {218,11}, {229,13}
};

SBP_EXPORT("sbp_csd_ladder_count")
uint32_t sbp_csd_ladder_count(void) { return SBP_CSD_LADDER_COUNT; }

/* Multiplier-free CSD shift-add evaluator (P07.ladder) truncated at sh <= width. */
SBP_EXPORT("sbp_csd_eval_disp")
int32_t sbp_csd_eval_disp(uint32_t width, uint32_t ladder_id, int32_t d) {
    if (d == 0 || ladder_id >= SBP_CSD_LADDER_COUNT) return 0;
    uint32_t w = (width == 4u || width == 8u || width == 16u || width == 32u) ? width : 32u;
    csd_meta_t m = CSD_META[ladder_id];
    int32_t acc = 0;
    for (uint32_t i = 0u; i < m.len; i++) {
        csd_tap_t t = CSD_TAPS[m.off + i];
        if ((int32_t)t.sh > (int32_t)w) continue;
        int32_t term = floor_shr_i32(d, (int32_t)t.sh);
        if (t.sg < 0) acc -= term;
        else acc += term;
    }
    return acc;
}

SBP_EXPORT("sbp_csd_rebase_word")
uint32_t sbp_csd_rebase_word(uint32_t preset, uint32_t mirror, uint32_t ladder_id, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    int32_t d = (int32_t)(w & f.mask) - (int32_t)mirror;
    return (uint32_t)((int32_t)mirror + sbp_csd_eval_disp(f.width, ladder_id, d)) & f.mask;
}

/* ========================================================================= */
/* 4. LAYER 1: KLEIN, GRAY, POLAR, COMPLEX L_C, RCYL & CONVERSIONS (N01-N08) */
/* ========================================================================= */

SBP_EXPORT("sbp_klein_mirror")
uint32_t sbp_klein_mirror(uint32_t preset, uint32_t w, uint32_t flip_sign, uint32_t flip_unit) {
    sbp_fmt_t f = fmt_of(preset);
    uint32_t c = w & f.mask;
    if (flip_sign) c ^= f.mask;
    if (flip_unit) c ^= (f.msb - 1u);
    return c;
}

SBP_EXPORT("sbp_gray_encode")
uint32_t sbp_gray_encode(uint32_t x) { return x ^ (x >> 1); }

SBP_EXPORT("sbp_gray_decode")
uint32_t sbp_gray_decode(uint32_t g) {
    uint32_t x = g;
    while ((g >>= 1) > 0u) x ^= g;
    return x;
}

SBP_EXPORT("sbp_gray_line_add")
uint32_t sbp_gray_line_add(uint32_t m, uint32_t ga, uint32_t gb) {
    return sbp_gray_encode(sbp_gray_decode(ga) + sbp_gray_decode(gb) - m);
}

SBP_EXPORT("sbp_gray_line_sub")
uint32_t sbp_gray_line_sub(uint32_t m, uint32_t ga, uint32_t gb) {
    return sbp_gray_encode(sbp_gray_decode(ga) - sbp_gray_decode(gb) + m);
}

SBP_EXPORT("sbp_polar_pack")
uint32_t sbp_polar_pack(uint32_t wr, uint32_t wt, uint32_t rho, uint32_t theta) {
    return ((rho & mask_bits(wr)) << wt) | (theta & mask_bits(wt));
}

SBP_EXPORT("sbp_polar_rho")
uint32_t sbp_polar_rho(uint32_t wr, uint32_t wt, uint32_t w) { return (w >> wt) & mask_bits(wr); }

SBP_EXPORT("sbp_polar_theta")
uint32_t sbp_polar_theta(uint32_t wr, uint32_t wt, uint32_t w) { (void)wr; return w & mask_bits(wt); }

SBP_EXPORT("sbp_polar_mul")
uint32_t sbp_polar_mul(uint32_t wr, uint32_t wt, uint32_t w1, uint32_t w2) {
    uint32_t r1 = sbp_polar_rho(wr, wt, w1), t1 = sbp_polar_theta(wr, wt, w1);
    uint32_t r2 = sbp_polar_rho(wr, wt, w2), t2 = sbp_polar_theta(wr, wt, w2);
    uint32_t mr = 1u << (wr - 1u);
    return sbp_polar_pack(wr, wt, sbp_wline_add(wr, mr, r1, r2), sbp_wline_add(wt, 0u, t1, t2));
}

SBP_EXPORT("sbp_polar_div")
uint32_t sbp_polar_div(uint32_t wr, uint32_t wt, uint32_t w1, uint32_t w2) {
    uint32_t r1 = sbp_polar_rho(wr, wt, w1), t1 = sbp_polar_theta(wr, wt, w1);
    uint32_t r2 = sbp_polar_rho(wr, wt, w2), t2 = sbp_polar_theta(wr, wt, w2);
    uint32_t mr = 1u << (wr - 1u);
    return sbp_polar_pack(wr, wt, sbp_wline_sub(wr, mr, r1, r2), sbp_wline_sub(wt, 0u, t1, t2));
}

SBP_EXPORT("sbp_polar_add")
uint32_t sbp_polar_add(uint32_t wr, uint32_t wt, uint32_t w1, uint32_t w2) {
    uint32_t r1 = sbp_polar_rho(wr, wt, w1), t1 = sbp_polar_theta(wr, wt, w1);
    uint32_t r2 = sbp_polar_rho(wr, wt, w2), t2 = sbp_polar_theta(wr, wt, w2);
    return sbp_polar_pack(wr, wt, sbp_wline_add(wr, 0u, r1, r2), sbp_wline_add(wt, 0u, t1, t2));
}

SBP_EXPORT("sbp_polar_sub")
uint32_t sbp_polar_sub(uint32_t wr, uint32_t wt, uint32_t w1, uint32_t w2) {
    uint32_t r1 = sbp_polar_rho(wr, wt, w1), t1 = sbp_polar_theta(wr, wt, w1);
    uint32_t r2 = sbp_polar_rho(wr, wt, w2), t2 = sbp_polar_theta(wr, wt, w2);
    return sbp_polar_pack(wr, wt, sbp_wline_sub(wr, 0u, r1, r2), sbp_wline_sub(wt, 0u, t1, t2));
}

SBP_EXPORT("sbp_polar_conj")
uint32_t sbp_polar_conj(uint32_t wr, uint32_t wt, uint32_t w) {
    return sbp_polar_pack(wr, wt, sbp_polar_rho(wr, wt, w), sbp_wline_reflect(wt, 0u, sbp_polar_theta(wr, wt, w)));
}

SBP_EXPORT("sbp_polar_recip")
uint32_t sbp_polar_recip(uint32_t wr, uint32_t wt, uint32_t w) {
    uint32_t mr = 1u << (wr - 1u);
    return sbp_polar_pack(wr, wt, sbp_wline_reflect(wr, mr, sbp_polar_rho(wr, wt, w)), sbp_wline_reflect(wt, 0u, sbp_polar_theta(wr, wt, w)));
}

SBP_EXPORT("sbp_polar_neg")
uint32_t sbp_polar_neg(uint32_t wr, uint32_t wt, uint32_t w) {
    return sbp_polar_pack(wr, wt, sbp_polar_rho(wr, wt, w), sbp_polar_theta(wr, wt, w) ^ (1u << (wt - 1u)));
}

SBP_EXPORT("sbp_polar_rot90")
uint32_t sbp_polar_rot90(uint32_t wr, uint32_t wt, uint32_t w) {
    return sbp_polar_pack(wr, wt, sbp_polar_rho(wr, wt, w), sbp_wline_add(wt, 0u, sbp_polar_theta(wr, wt, w), 1u << (wt - 2u)));
}

/* N07 / P00J 0-carry single-word bitwise complex symmetry group (Z2)^3 */
SBP_EXPORT("sbp_cx_recip") uint32_t sbp_cx_recip(uint32_t wr, uint32_t wt, uint32_t w) { uint32_t m = mask_bits(wr + wt); return (w & m) ^ m; }
SBP_EXPORT("sbp_cx_conj")  uint32_t sbp_cx_conj(uint32_t wr, uint32_t wt, uint32_t w)  { return (w & mask_bits(wr + wt)) ^ mask_bits(wt); }
SBP_EXPORT("sbp_cx_rad")   uint32_t sbp_cx_rad(uint32_t wr, uint32_t wt, uint32_t w)   { return (w & mask_bits(wr + wt)) ^ (mask_bits(wr) << wt); }
SBP_EXPORT("sbp_cx_neg")   uint32_t sbp_cx_neg(uint32_t wr, uint32_t wt, uint32_t w)   { return (w & mask_bits(wr + wt)) ^ (1u << (wt - 1u)); }
SBP_EXPORT("sbp_cx_imag")  uint32_t sbp_cx_imag(uint32_t wr, uint32_t wt, uint32_t w)  { return (w & mask_bits(wr + wt)) ^ mask_bits(wt - 1u); }
SBP_EXPORT("sbp_cx_rot90") uint32_t sbp_cx_rot90(uint32_t wr, uint32_t wt, uint32_t w) { return sbp_polar_rot90(wr, wt, w); }

SBP_EXPORT("sbp_rcyl_pack")
uint32_t sbp_rcyl_pack(uint32_t wr, uint32_t wt, uint32_t wb, uint32_t rho, uint32_t theta, uint32_t beta) {
    return ((((rho & mask_bits(wr)) << wt) | (theta & mask_bits(wt))) << wb) | (beta & mask_bits(wb));
}

SBP_EXPORT("sbp_rcyl_rho")   uint32_t sbp_rcyl_rho(uint32_t wr, uint32_t wt, uint32_t wb, uint32_t q)   { return (q >> (wt + wb)) & mask_bits(wr); }
SBP_EXPORT("sbp_rcyl_theta") uint32_t sbp_rcyl_theta(uint32_t wr, uint32_t wt, uint32_t wb, uint32_t q) { (void)wr; return (q >> wb) & mask_bits(wt); }
SBP_EXPORT("sbp_rcyl_beta")  uint32_t sbp_rcyl_beta(uint32_t wr, uint32_t wt, uint32_t wb, uint32_t q)  { (void)wr; (void)wt; return q & mask_bits(wb); }

SBP_EXPORT("sbp_sentinel2_neg")
uint32_t sbp_sentinel2_neg(uint32_t s) {
    uint32_t v = s & 3u;
    return (v == 0u || v == 3u) ? v : (3u - v);
}

/* Mutual 4/8/16/32-bit same-base pure integer format conversion */
SBP_EXPORT("sbp_convert_format")
uint32_t sbp_convert_format(uint32_t from_p, uint32_t to_p, uint32_t w, uint32_t inv_base) {
    sbp_fmt_t from = fmt_of(from_p), to = fmt_of(to_p);
    uint32_t cls = sbp_classify(from_p, w);
    if (cls == 0u) return 0u;
    if (cls == 1u) return 1u;
    if (cls == 4u) return to.pos_inf;
    if (cls == 5u) return to.nan;
    uint32_t neg = (cls == 2u);
    uint32_t pos_w = neg ? neg_word(from, w) : (w & from.mask);
    int32_t d = (int32_t)pos_w - (int32_t)from.one;
    int64_t d_to;
    if (to.lin_bits >= from.lin_bits) {
        d_to = (int64_t)d << (to.lin_bits - from.lin_bits);
    } else {
        uint32_t sh = from.lin_bits - to.lin_bits;
        uint32_t ad = abs_i32(d);
        uint32_t mag = round_half_away_u32(ad, 1u << sh);
        d_to = d < 0 ? -(int64_t)mag : (int64_t)mag;
    }
    return clamp_pos_rail(to, (int64_t)to.one + d_to, neg, inv_base);
}

SBP_EXPORT("sbp_convert_offset_format")
uint32_t sbp_convert_offset_format(uint32_t from_p, uint32_t to_p, uint32_t w) {
    sbp_fmt_t from = fmt_of(from_p), to = fmt_of(to_p);
    uint32_t cls = sbp_classify(from_p, w);
    if (cls == 0u) return 0u;
    if (cls == 1u) return 1u;
    if (cls == 4u) return to.pos_inf;
    if (cls == 5u) return to.nan;
    uint32_t neg = (cls == 2u);
    uint32_t c = w & from.mask;
    uint32_t d = neg ? ((from.msb - 1u) - c) : (c - from.msb);
    uint64_t d_to;
    if (to.lin_bits >= from.lin_bits) {
        d_to = (uint64_t)d << (to.lin_bits - from.lin_bits);
    } else {
        uint32_t sh = from.lin_bits - to.lin_bits;
        d_to = (uint64_t)round_half_away_u32(d, 1u << sh);
    }
    uint32_t max_d = to.largest_pos - to.msb;
    if (d_to > (uint64_t)max_d) return neg ? 1u : to.pos_inf;
    return neg ? ((to.msb - 1u) - (uint32_t)d_to) : (to.msb + (uint32_t)d_to);
}

/* ========================================================================= */
/* 5. ZERO-COPY LINEAR-MEMORY BATCH KERNELS                                  */
/* ========================================================================= */

SBP_EXPORT("sbp_batch_line_add_mod")
void sbp_batch_line_add_mod(uint32_t m, uint32_t mask, uint32_t a_off, uint32_t b_off, uint32_t out_off, uint32_t n) {
    const uint32_t *a = (const uint32_t *)(uintptr_t)a_off;
    const uint32_t *b = (const uint32_t *)(uintptr_t)b_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = (a[i] + b[i] - m) & mask;
}

SBP_EXPORT("sbp_batch_line_sub_mod")
void sbp_batch_line_sub_mod(uint32_t m, uint32_t mask, uint32_t a_off, uint32_t b_off, uint32_t out_off, uint32_t n) {
    const uint32_t *a = (const uint32_t *)(uintptr_t)a_off;
    const uint32_t *b = (const uint32_t *)(uintptr_t)b_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = (a[i] - b[i] + m) & mask;
}

SBP_EXPORT("sbp_batch_unit_mul_sat")
void sbp_batch_unit_mul_sat(uint32_t preset, uint32_t inv_base, uint32_t a_off, uint32_t b_off, uint32_t out_off, uint32_t n) {
    sbp_fmt_t f = fmt_of(preset);
    const uint32_t *a = (const uint32_t *)(uintptr_t)a_off;
    const uint32_t *b = (const uint32_t *)(uintptr_t)b_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = (uint32_t)unit_mul_core(f, a[i], b[i], inv_base, 0u);
}

SBP_EXPORT("sbp_batch_log_offset_add_sat")
void sbp_batch_log_offset_add_sat(uint32_t preset, uint32_t a_off, uint32_t b_off, uint32_t out_off, uint32_t n) {
    sbp_fmt_t f = fmt_of(preset);
    const uint32_t *a = (const uint32_t *)(uintptr_t)a_off;
    const uint32_t *b = (const uint32_t *)(uintptr_t)b_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = (uint32_t)log_offset_add_core(f, a[i], b[i], 0u);
}

SBP_EXPORT("sbp_batch_polar_mul")
void sbp_batch_polar_mul(uint32_t wr, uint32_t wt, uint32_t a_off, uint32_t b_off, uint32_t out_off, uint32_t n) {
    const uint32_t *a = (const uint32_t *)(uintptr_t)a_off;
    const uint32_t *b = (const uint32_t *)(uintptr_t)b_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_polar_mul(wr, wt, a[i], b[i]);
}

SBP_EXPORT("sbp_batch_csd_rebase")
void sbp_batch_csd_rebase(uint32_t preset, uint32_t mirror, uint32_t ladder_id, uint32_t in_off, uint32_t out_off, uint32_t n) {
    const uint32_t *in = (const uint32_t *)(uintptr_t)in_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_csd_rebase_word(preset, mirror, ladder_id, in[i]);
}
