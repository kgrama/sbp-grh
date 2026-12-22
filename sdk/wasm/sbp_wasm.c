/*
 * SBP 4/8/16/32-bit Pure-Integer WebAssembly SDK (wasm32, freestanding)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly 4, 8, 16, and 32-bit presets only (0=SBP4, 1=SBP8, 2=SBP16, 3=SBP32).
 * Zero IEEE floating-point types or ops. Zero libc. Zero host imports. Zero 128-bit math.
 * Implements P00-P00G, narrowed P06 scale_at(n, W), P07/P08 CSD shift-add ladders,
 * and Layer 1 cylinders (N01-N08, in sbp_wasm_layer1.c), derived from the Rocq/Coq 9.1.1 engine.
 */
#include "sbp_wasm_internal.h"
#include "sbp_wasm_tables.h"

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

static inline int64_t unit_pos_disp(sbp_fmt_t f, uint32_t w) {
    uint32_t pos = w < f.msb ? neg_word(f, w) : w;
    return (int64_t)pos - (int64_t)f.one;
}

typedef struct {
    uint32_t done;
    uint32_t word;
    uint32_t res_neg;
    int64_t disp;
} unit_step_t;

static inline unit_step_t unit_mul_step(sbp_fmt_t f, uint32_t a, uint32_t b) {
    uint32_t A = a & f.mask, B = b & f.mask;
    if (A == f.nan || B == f.nan) return (unit_step_t){ 1u, f.nan, 0u, 0 };
    uint32_t a_inf = (A == f.pos_inf || A == 1u);
    uint32_t b_inf = (B == f.pos_inf || B == 1u);
    uint32_t a_z = (A == 0u), b_z = (B == 0u);
    if ((a_z && b_inf) || (a_inf && b_z)) return (unit_step_t){ 1u, f.nan, 0u, 0 };
    if (a_z || b_z) return (unit_step_t){ 1u, 0u, 0u, 0 };
    uint32_t res_neg = (A < f.msb) ^ (B < f.msb);
    if (a_inf || b_inf) return (unit_step_t){ 1u, res_neg ? 1u : f.pos_inf, 0u, 0 };
    return (unit_step_t){ 0u, 0u, res_neg, unit_pos_disp(f, A) + unit_pos_disp(f, B) };
}

static inline unit_step_t unit_div_step(sbp_fmt_t f, uint32_t a, uint32_t b) {
    uint32_t A = a & f.mask, B = b & f.mask;
    if (A == f.nan || B == f.nan) return (unit_step_t){ 1u, f.nan, 0u, 0 };
    uint32_t a_inf = (A == f.pos_inf || A == 1u);
    uint32_t b_inf = (B == f.pos_inf || B == 1u);
    uint32_t a_z = (A == 0u), b_z = (B == 0u);
    if ((a_z && b_z) || (a_inf && b_inf)) return (unit_step_t){ 1u, f.nan, 0u, 0 };
    if (b_z) return (unit_step_t){ 1u, A < f.msb ? 1u : f.pos_inf, 0u, 0 };
    if (a_z || b_inf) return (unit_step_t){ 1u, 0u, 0u, 0 };
    uint32_t res_neg = (A < f.msb) ^ (B < f.msb);
    if (a_inf) return (unit_step_t){ 1u, res_neg ? 1u : f.pos_inf, 0u, 0 };
    return (unit_step_t){ 0u, 0u, res_neg, unit_pos_disp(f, A) - unit_pos_disp(f, B) };
}

static inline uint64_t unit_finish_reb(sbp_fmt_t f, unit_step_t s) {
    return s.done ? pack_res(1u, s.word) : recover_pos_disp(f, s.disp, s.res_neg);
}

static inline uint32_t unit_finish_sat(sbp_fmt_t f, unit_step_t s, uint32_t under_sat, uint32_t over_sat) {
    return s.done ? s.word : clamp_pos_rail(f, (int64_t)f.one + s.disp, s.res_neg, under_sat, over_sat);
}

SBP_EXPORT("sbp_unit_mul")       uint64_t sbp_unit_mul(uint32_t preset, uint32_t a, uint32_t b)                      { sbp_fmt_t f = fmt_of(preset); return unit_finish_reb(f, unit_mul_step(f, a, b)); }
SBP_EXPORT("sbp_unit_div")       uint64_t sbp_unit_div(uint32_t preset, uint32_t a, uint32_t b)                      { sbp_fmt_t f = fmt_of(preset); return unit_finish_reb(f, unit_div_step(f, a, b)); }
SBP_EXPORT("sbp_unit_recip")     uint64_t sbp_unit_recip(uint32_t preset, uint32_t a)                                { sbp_fmt_t f = fmt_of(preset); return unit_finish_reb(f, unit_div_step(f, f.one, a)); }
SBP_EXPORT("sbp_unit_mul_sat")   uint32_t sbp_unit_mul_sat(uint32_t preset, uint32_t a, uint32_t b, uint32_t inv)  { sbp_fmt_t f = fmt_of(preset); return unit_finish_sat(f, unit_mul_step(f, a, b), inv ? f.pos_inf : 0u, inv ? 0u : f.pos_inf); }
SBP_EXPORT("sbp_unit_div_sat")   uint32_t sbp_unit_div_sat(uint32_t preset, uint32_t a, uint32_t b, uint32_t inv)  { sbp_fmt_t f = fmt_of(preset); return unit_finish_sat(f, unit_div_step(f, a, b), inv ? f.pos_inf : 0u, inv ? 0u : f.pos_inf); }
SBP_EXPORT("sbp_unit_recip_sat") uint32_t sbp_unit_recip_sat(uint32_t preset, uint32_t a, uint32_t inv)              { sbp_fmt_t f = fmt_of(preset); return unit_finish_sat(f, unit_div_step(f, f.one, a), inv ? f.pos_inf : 0u, inv ? 0u : f.pos_inf); }

typedef struct {
    uint32_t done;
    uint32_t word;
    uint32_t res_neg;
} log_offset_step_t;

/* Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (same_sign ^ carry) */
static inline log_offset_step_t log_offset_add_step(sbp_fmt_t f, uint32_t a, uint32_t b) {
    uint32_t mask = f.mask;
    uint32_t A = a & mask, B = b & mask;
    if (A == f.nan || B == f.nan) return (log_offset_step_t){ 1u, f.nan, 0u };
    uint32_t a_inf = (A == f.pos_inf || A == 1u);
    uint32_t b_inf = (B == f.pos_inf || B == 1u);
    if (a_inf && b_inf) return (log_offset_step_t){ 1u, A == B ? A : f.nan, 0u };
    if (a_inf) return (log_offset_step_t){ 1u, A, 0u };
    if (b_inf) return (log_offset_step_t){ 1u, B, 0u };
    if (A == 0u) return (log_offset_step_t){ 1u, B, 0u };
    if (B == 0u) return (log_offset_step_t){ 1u, A, 0u };

    uint32_t msb = f.msb;
    uint32_t sum = A + B;
    uint32_t carry = (sum < A || sum > mask) ? 1u : 0u;
    if (!carry && sum == mask) return (log_offset_step_t){ 1u, 0u, 0u };
    uint32_t same_sign = ((A ^ B) & msb) == 0u ? 1u : 0u;
    uint32_t w = (sum - msb + (same_sign ^ carry)) & mask;
    if (!same_sign) return (log_offset_step_t){ 1u, w, 0u };
    uint32_t res_neg = A < msb;
    if (res_neg ? (w >= 2u && w < msb) : (w >= msb && w <= f.largest_pos)) {
        return (log_offset_step_t){ 1u, w, res_neg };
    }
    return (log_offset_step_t){ 0u, w, res_neg };
}

static inline uint64_t log_offset_add_reb(sbp_fmt_t f, uint32_t a, uint32_t b) {
    log_offset_step_t s = log_offset_add_step(f, a, b);
    if (s.done) return pack_res(1u, s.word);
    uint32_t mp_neg = f.msb - 1u;
    uint32_t d_res = (s.res_neg ? (mp_neg - s.word) : (s.word - f.msb)) & f.mask;
    uint32_t max_d = f.largest_pos - f.msb;
    uint32_t k = 1u + (d_res - 1u) / max_d;
    uint32_t q = round_half_away_u32(d_res, k);
    uint32_t w_reb = s.res_neg ? (mp_neg - q) : (f.msb + q);
    return pack_res(k, w_reb);
}

static inline uint32_t log_offset_add_sat(sbp_fmt_t f, uint32_t a, uint32_t b) {
    log_offset_step_t s = log_offset_add_step(f, a, b);
    if (s.done) return s.word;
    return s.res_neg ? 1u : f.pos_inf;
}

SBP_EXPORT("sbp_log_offset_add")     uint64_t sbp_log_offset_add(uint32_t preset, uint32_t a, uint32_t b)     { return log_offset_add_reb(fmt_of(preset), a, b); }
SBP_EXPORT("sbp_log_offset_sub")     uint64_t sbp_log_offset_sub(uint32_t preset, uint32_t a, uint32_t b)     { sbp_fmt_t f = fmt_of(preset); return log_offset_add_reb(f, a, neg_word(f, b)); }
SBP_EXPORT("sbp_log_offset_add_sat") uint32_t sbp_log_offset_add_sat(uint32_t preset, uint32_t a, uint32_t b) { return log_offset_add_sat(fmt_of(preset), a, b); }
SBP_EXPORT("sbp_log_offset_sub_sat") uint32_t sbp_log_offset_sub_sat(uint32_t preset, uint32_t a, uint32_t b) { sbp_fmt_t f = fmt_of(preset); return log_offset_add_sat(f, a, neg_word(f, b)); }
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
/* 4. ZERO-COPY LINEAR-MEMORY BATCH KERNELS                                  */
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
    uint32_t under_sat = inv_base ? f.pos_inf : 0u;
    uint32_t over_sat = inv_base ? 0u : f.pos_inf;
    const uint32_t *a = (const uint32_t *)(uintptr_t)a_off;
    const uint32_t *b = (const uint32_t *)(uintptr_t)b_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = unit_finish_sat(f, unit_mul_step(f, a[i], b[i]), under_sat, over_sat);
}

SBP_EXPORT("sbp_batch_log_offset_add_sat")
void sbp_batch_log_offset_add_sat(uint32_t preset, uint32_t a_off, uint32_t b_off, uint32_t out_off, uint32_t n) {
    sbp_fmt_t f = fmt_of(preset);
    const uint32_t *a = (const uint32_t *)(uintptr_t)a_off;
    const uint32_t *b = (const uint32_t *)(uintptr_t)b_off;
    uint32_t *out = (uint32_t *)(uintptr_t)out_off;
    for (uint32_t i = 0u; i < n; i++) out[i] = log_offset_add_sat(f, a[i], b[i]);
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
