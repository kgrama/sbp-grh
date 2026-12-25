/*
 * SBP 4/8/16/32-bit Pure-Integer WebAssembly SDK — N01-N33 1D Lines
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly 4, 8, 16, and 32-bit presets only (0=SBP4, 1=SBP8, 2=SBP16, 3=SBP32).
 * Every N01-N33 operation takes and returns SBP words and computes purely via
 * P00F two-reading primitives. Zero IEEE ops, zero libc, zero host imports, zero 128-bit types.
 */
#include "sbp_wasm_internal.h"

/* Shared cross-TU P00F helpers from sbp_wasm.c / sbp_wasm_layer1.c */
uint32_t sbp_neg(uint32_t preset, uint32_t w);
int64_t  sbp_line_add_i64(int64_t m, int64_t p, int64_t q);
int64_t  sbp_line_sub_i64(int64_t m, int64_t p, int64_t q);
uint32_t sbp_wline_add(uint32_t bits, uint32_t m, uint32_t a, uint32_t b);
uint32_t sbp_wline_sub(uint32_t bits, uint32_t m, uint32_t a, uint32_t b);
uint64_t sbp_unit_mul(uint32_t preset, uint32_t a, uint32_t b);
uint64_t sbp_unit_div(uint32_t preset, uint32_t a, uint32_t b);
uint64_t sbp_unit_recip(uint32_t preset, uint32_t a);
uint64_t sbp_log_offset_add(uint32_t preset, uint32_t a, uint32_t b);
uint64_t sbp_log_offset_sub(uint32_t preset, uint32_t a, uint32_t b);
uint32_t sbp_klein_mirror(uint32_t preset, uint32_t w, uint32_t flip_sign, uint32_t flip_unit);
uint32_t sbp_gray_encode(uint32_t x);
uint32_t sbp_sentinel2_neg(uint32_t s);

/* ========================================================================= */
/* Internal pure-integer & P00F SBP-word helpers                             */
/* ========================================================================= */

static inline uint64_t pack_u32_pair(uint32_t hi, uint32_t lo) {
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static inline int64_t floor_div_i64(int64_t num, int64_t den) {
    if (den < 0) { num = -num; den = -den; }
    if (num >= 0) return num / den;
    return -((-num + den - 1) / den);
}

static inline int64_t mod_euc_i64(int64_t a, int64_t n) {
    int64_t r = a % n;
    return r < 0 ? r + n : r;
}

static inline uint32_t popcount_u32(uint32_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        x &= x - 1u;
        c++;
    }
    return c;
}

static inline uint32_t w_one(uint32_t p)     { return fmt_of(p).one; }
static inline uint32_t w_neg_one(uint32_t p) { return fmt_of(p).neg_one; }
static inline uint32_t w_step(uint32_t p)    { return fmt_of(p).msb + 1u; }
static inline uint32_t w_nan(uint32_t p)     { return fmt_of(p).nan; }

static inline uint32_t w_mask(uint32_t p, uint32_t w) { return w & fmt_of(p).mask; }

static inline uint64_t w_add_res(uint32_t p, uint32_t a, uint32_t b) { return sbp_log_offset_add(p, a, b); }
static inline uint64_t w_sub_res(uint32_t p, uint32_t a, uint32_t b) { return sbp_log_offset_sub(p, a, b); }
static inline uint64_t w_mul_res(uint32_t p, uint32_t a, uint32_t b) { return sbp_unit_mul(p, a, b); }
static inline uint64_t w_div_res(uint32_t p, uint32_t a, uint32_t b) { return sbp_unit_div(p, a, b); }
static inline uint64_t w_recip_res(uint32_t p, uint32_t a)           { return sbp_unit_recip(p, a); }

static inline uint32_t w_add(uint32_t p, uint32_t a, uint32_t b) { return (uint32_t)sbp_log_offset_add(p, a, b); }
static inline uint32_t w_sub(uint32_t p, uint32_t a, uint32_t b) { return (uint32_t)sbp_log_offset_sub(p, a, b); }
static inline uint32_t w_mul(uint32_t p, uint32_t a, uint32_t b) { return (uint32_t)sbp_unit_mul(p, a, b); }
static inline uint32_t w_div(uint32_t p, uint32_t a, uint32_t b) { return (uint32_t)sbp_unit_div(p, a, b); }
static inline uint32_t w_neg(uint32_t p, uint32_t a)             { return sbp_neg(p, a); }
static inline uint32_t w_recip(uint32_t p, uint32_t a)           { return (uint32_t)sbp_unit_recip(p, a); }

static inline uint32_t w_is_zero(uint32_t p, uint32_t a) { return sbp_classify(p, a) == 0u; }
static inline uint32_t w_is_pos(uint32_t p, uint32_t a)  { return sbp_classify(p, a) == 3u; }
static inline uint32_t w_is_neg(uint32_t p, uint32_t a)  { return sbp_classify(p, a) == 2u; }
static inline uint32_t w_is_finite(uint32_t p, uint32_t a) {
    uint32_t c = sbp_classify(p, a);
    return (c == 0u || c == 2u || c == 3u);
}

static inline int64_t wl_to_step(uint32_t p, uint32_t a) {
    sbp_fmt_t f = fmt_of(p);
    uint32_t c = sbp_classify(p, a);
    uint32_t v = a & f.mask;
    if (c == 3u) return (int64_t)sbp_wline_sub(f.width, 0u, v, f.msb);
    if (c == 2u) return -(int64_t)sbp_wline_sub(f.width, 0u, f.msb - 1u, v);
    return 0;
}

static inline uint32_t wl_from_step(uint32_t p, int64_t k) {
    if (k == 0) return 0u;
    sbp_fmt_t f = fmt_of(p);
    if (k > 0) return sbp_wline_add(f.width, 0u, f.msb, (uint32_t)k);
    uint32_t mag = (uint32_t)(-(k + 1)) + 1u;
    return sbp_wline_sub(f.width, 0u, f.msb - 1u, mag);
}

static inline int64_t wl_sdiv_i64(int64_t a, int64_t b) {
    if (b == 0) return 0;
    if (b > 0) return floor_div_i64(2 * a + b, 2 * b);
    return -floor_div_i64(2 * a - b, -2 * b);
}

static inline uint64_t wl_gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline int32_t w_cmp(uint32_t p, uint32_t a, uint32_t b) {
    static const int8_t R[6] = { 0, -2, -1, 1, 2, 0 };
    uint32_t ca = sbp_classify(p, a);
    uint32_t cb = sbp_classify(p, b);
    if (ca == 5u || cb == 5u) return 0;
    if (ca != cb) return R[ca] < R[cb] ? -1 : 1;
    uint32_t m = fmt_of(p).mask;
    uint32_t va = a & m, vb = b & m;
    return va < vb ? -1 : (va > vb ? 1 : 0);
}

static inline uint32_t w_scale_nat(uint32_t p, uint32_t a, uint64_t n) {
    if (n == 0ULL || w_is_zero(p, a)) return 0u;
    if (n == 1ULL) return w_mask(p, a);
    return wl_from_step(p, wl_to_step(p, a) * (int64_t)n);
}

SBP_EXPORT("sbp_word_from_steps")
uint32_t sbp_word_from_steps(uint32_t preset, int64_t k) {
    return wl_from_step(preset, k);
}

typedef struct { uint32_t q; uint32_t r; } wdiv_t;

static inline wdiv_t w_divmod(uint32_t p, uint32_t a, uint32_t b) {
    wdiv_t z = { 0u, 0u };
    if (!w_is_finite(p, a) || !w_is_pos(p, b)) return z;
    int64_t x = wl_to_step(p, a);
    int64_t y = wl_to_step(p, b);
    if (y <= 0) return z;
    int64_t q = floor_div_i64(x, y);
    int64_t r = x - q * y;
    wdiv_t out = { wl_from_step(p, q), wl_from_step(p, r) };
    return out;
}

static inline uint32_t w_mod_euc(uint32_t p, uint32_t a, uint32_t m) {
    if (!w_is_finite(p, a) || !w_is_pos(p, m)) return 0u;
    int64_t mv = wl_to_step(p, m);
    if (mv <= 0) return 0u;
    return wl_from_step(p, mod_euc_i64(wl_to_step(p, a), mv));
}

static inline uint32_t w_ring_mul(uint32_t p, uint32_t a, uint32_t b) {
    if (!w_is_finite(p, a) || !w_is_finite(p, b)) return w_nan(p);
    return wl_from_step(p, wl_to_step(p, a) * wl_to_step(p, b));
}

static inline uint32_t w_ring_mul_mod(uint32_t p, uint32_t a, uint32_t b, uint32_t m) {
    if (!w_is_pos(p, m)) return 0u;
    int64_t mv = wl_to_step(p, m);
    if (mv <= 0) return 0u;
    int64_t xv = mod_euc_i64(wl_to_step(p, a), mv);
    int64_t yv = mod_euc_i64(wl_to_step(p, b), mv);
    return wl_from_step(p, (xv * yv) % mv);
}

static inline uint32_t w_sdiv(uint32_t p, uint32_t a, uint32_t b) {
    if (w_is_zero(p, b) || !w_is_finite(p, a) || !w_is_finite(p, b)) return 0u;
    return wl_from_step(p, wl_sdiv_i64(wl_to_step(p, a), wl_to_step(p, b)));
}

static inline uint32_t w_srem(uint32_t p, uint32_t a, uint32_t b) {
    if (w_is_zero(p, b) || !w_is_finite(p, a) || !w_is_finite(p, b)) return 0u;
    int64_t x = wl_to_step(p, a), y = wl_to_step(p, b);
    return wl_from_step(p, x - wl_sdiv_i64(x, y) * y);
}

static inline uint32_t w_gcd(uint32_t p, uint32_t a, uint32_t b) {
    int64_t x = wl_to_step(p, a), y = wl_to_step(p, b);
    uint64_t ax = (x < 0) ? ((uint64_t)(-(x + 1)) + 1ULL) : (uint64_t)x;
    uint64_t ay = (y < 0) ? ((uint64_t)(-(y + 1)) + 1ULL) : (uint64_t)y;
    return wl_from_step(p, (int64_t)wl_gcd_u64(ax, ay));
}

static int w_mod_inverse(uint32_t p, uint32_t a, uint32_t m, uint32_t *out) {
    if (!w_is_pos(p, m)) return 0;
    int64_t r0 = wl_to_step(p, a), r1 = wl_to_step(p, m);
    if (r1 <= 0) return 0;
    int64_t mv = r1, s0 = 1, s1 = 0;
    while (r1 != 0) {
        int64_t q = wl_sdiv_i64(r0, r1);
        int64_t r2 = r0 - q * r1;
        int64_t s2 = s0 - q * s1;
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
    }
    if (r0 < 0) { r0 = -r0; s0 = -s0; }
    if (r0 != 1) return 0;
    if (out) *out = wl_from_step(p, mod_euc_i64(s0, mv));
    return 1;
}

static uint32_t wl_radical(uint32_t p, uint32_t n) {
    int64_t x = wl_to_step(p, n);
    if (x <= 1) return w_step(p);
    int64_t rad = 1;
    for (int64_t d = 2; d <= x / d; d++) {
        if (x % d == 0) {
            rad *= d;
            while (x % d == 0) x /= d;
        }
    }
    if (x > 1) rad *= x;
    return wl_from_step(p, rad);
}

static uint32_t wl_von_mangoldt_base(uint32_t p, uint32_t n) {
    int64_t x = wl_to_step(p, n);
    if (x <= 1) return w_step(p);
    for (int64_t d = 2; d <= x / d; d++) {
        if (x % d == 0) {
            while (x % d == 0) x /= d;
            return wl_from_step(p, x == 1 ? d : 1);
        }
    }
    return wl_from_step(p, x);
}

/* ========================================================================= */
/* N01: Sign Mirror Line & Signed Word Bijection                             */
/* ========================================================================= */

SBP_EXPORT("sbp_n01_not_sign")
uint64_t sbp_n01_not_sign(uint32_t preset, uint32_t c) { return pack_res(1u, sbp_klein_mirror(preset, c, 1u, 0u)); }

SBP_EXPORT("sbp_n01_not_mult")
uint64_t sbp_n01_not_mult(uint32_t preset, uint32_t c) { return pack_res(1u, sbp_klein_mirror(preset, c, 0u, 1u)); }

SBP_EXPORT("sbp_n01_not_msb")
uint64_t sbp_n01_not_msb(uint32_t preset, uint32_t c) { return pack_res(1u, sbp_klein_mirror(preset, c, 1u, 1u)); }

SBP_EXPORT("sbp_n01_disp2")
uint64_t sbp_n01_disp2(uint32_t preset, uint32_t c) { return w_add_res(preset, c, c); }

SBP_EXPORT("sbp_n01_chamber2")
uint32_t sbp_n01_chamber2(uint32_t preset, uint32_t c) {
    sbp_fmt_t f = fmt_of(preset);
    if (f.width < 2u) return 0u;
    return ((c & f.mask) >> (f.width - 2u)) & 3u;
}

SBP_EXPORT("sbp_n01_quarter_shift")
uint64_t sbp_n01_quarter_shift(uint32_t preset, uint32_t c) {
    sbp_fmt_t f = fmt_of(preset);
    if (f.width < 2u) return pack_res(1u, 0u);
    return pack_res(1u, sbp_wline_add(f.width, 0u, c & f.mask, 1u << (f.width - 2u)));
}

SBP_EXPORT("sbp_n01_signed_word")
uint64_t sbp_n01_signed_word(uint32_t preset, uint32_t c) {
    sbp_fmt_t f = fmt_of(preset);
    uint32_t v = c & f.mask;
    uint32_t h = f.msb;
    uint32_t step = w_step(preset);
    if (v < h) return pack_res(1u, v);
    uint32_t mag_off = sbp_wline_sub(f.width, 0u, v, h);
    return w_add_res(preset, h + mag_off, step);
}

SBP_EXPORT("sbp_n01_of_signed_word")
uint64_t sbp_n01_of_signed_word(uint32_t preset, uint32_t k) {
    sbp_fmt_t f = fmt_of(preset);
    if (w_is_neg(preset, k)) return pack_res(1u, k & f.mask);
    uint32_t adj = w_sub(preset, k, w_step(preset));
    return pack_res(1u, (adj & f.mask) | f.msb);
}

/* ========================================================================= */
/* N02 / N03 / N04 / N05 / N06 / N07 / N08                                   */
/* ========================================================================= */

SBP_EXPORT("sbp_n02_is_disk")
uint32_t sbp_n02_is_disk(uint32_t preset, uint32_t r) {
    return (w_is_pos(preset, r) && w_cmp(preset, r, w_one(preset)) < 0) ? 1u : 0u;
}

SBP_EXPORT("sbp_n02_is_exterior")
uint32_t sbp_n02_is_exterior(uint32_t preset, uint32_t r) {
    return (w_is_pos(preset, r) && w_cmp(preset, r, w_one(preset)) >= 0) ? 1u : 0u;
}

SBP_EXPORT("sbp_n02_rad_recip")
uint64_t sbp_n02_rad_recip(uint32_t preset, uint32_t r) { return w_recip_res(preset, r); }

SBP_EXPORT("sbp_n02_scalar_to_rho")
uint64_t sbp_n02_scalar_to_rho(uint32_t preset, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    if (f.width < 2u) return pack_res(1u, 0u);
    return pack_res(1u, sbp_wline_sub(f.width, 0u, w & f.mask, 1u << (f.width - 2u)));
}

SBP_EXPORT("sbp_n03_phase_rot90") uint64_t sbp_n03_phase_rot90(uint32_t preset, uint32_t t) { return sbp_n01_quarter_shift(preset, t); }
SBP_EXPORT("sbp_n03_phase_conj")  uint64_t sbp_n03_phase_conj(uint32_t preset, uint32_t t)  { return sbp_n01_not_sign(preset, t); }
SBP_EXPORT("sbp_n03_phase_neg")   uint64_t sbp_n03_phase_neg(uint32_t preset, uint32_t t)   { return sbp_n01_not_msb(preset, t); }
SBP_EXPORT("sbp_n03_phase_imag")  uint64_t sbp_n03_phase_imag(uint32_t preset, uint32_t t)  { return sbp_n01_not_mult(preset, t); }

SBP_EXPORT("sbp_n03_phase_disp2")
uint64_t sbp_n03_phase_disp2(uint32_t preset, uint32_t t) {
    sbp_fmt_t f = fmt_of(preset);
    uint32_t d2 = sbp_wline_add(f.width, 0u, t, t);
    return pack_res(1u, sbp_wline_add(f.width, 0u, d2, 1u));
}

SBP_EXPORT("sbp_n04_gray_not_sign")
uint64_t sbp_n04_gray_not_sign(uint32_t preset, uint32_t g) {
    sbp_fmt_t f = fmt_of(preset);
    if (f.width < 1u) return pack_res(1u, 0u);
    return pack_res(1u, (g & f.mask) ^ (1u << (f.width - 1u)));
}

SBP_EXPORT("sbp_n04_gray_not_mult")
uint64_t sbp_n04_gray_not_mult(uint32_t preset, uint32_t g) {
    sbp_fmt_t f = fmt_of(preset);
    if (f.width < 2u) return pack_res(1u, 0u);
    return pack_res(1u, (g & f.mask) ^ (1u << (f.width - 2u)));
}

SBP_EXPORT("sbp_n04_gray_not_msb")
uint64_t sbp_n04_gray_not_msb(uint32_t preset, uint32_t g) {
    sbp_fmt_t f = fmt_of(preset);
    if (f.width < 2u) return pack_res(1u, 0u);
    return pack_res(1u, (g & f.mask) ^ ((1u << (f.width - 1u)) | (1u << (f.width - 2u))));
}

SBP_EXPORT("sbp_n04_gray_circle_step_xor")
uint64_t sbp_n04_gray_circle_step_xor(uint32_t preset, uint32_t t) {
    sbp_fmt_t f = fmt_of(preset);
    uint32_t v = t & f.mask;
    return pack_res(1u, sbp_gray_encode(v) ^ sbp_gray_encode(sbp_wline_add(f.width, 0u, v, 1u)));
}

SBP_EXPORT("sbp_n05_crebase")
uint64_t sbp_n05_crebase(uint32_t preset, uint32_t m, uint32_t x, uint32_t num, uint32_t den) {
    if (w_is_zero(preset, den)) return pack_res(1u, w_mask(preset, m));
    return w_add_res(preset, m, w_div(preset, w_mul(preset, w_sub(preset, x, m), num), den));
}

SBP_EXPORT("sbp_n05_lerp")
uint64_t sbp_n05_lerp(uint32_t preset, uint32_t a, uint32_t b, uint32_t num, uint32_t den) {
    return sbp_n05_crebase(preset, a, b, num, den);
}

SBP_EXPORT("sbp_n05_mobius_u_to_r")
uint64_t sbp_n05_mobius_u_to_r(uint32_t preset, uint32_t u) {
    uint32_t one = w_one(preset);
    return pack_u32_pair(w_sub(preset, u, one), w_add(preset, u, one));
}

SBP_EXPORT("sbp_n06_not_rebase")     uint64_t sbp_n06_not_rebase(uint32_t preset, uint32_t b) { return w_recip_res(preset, b); }
SBP_EXPORT("sbp_n06_is_fine")        uint32_t sbp_n06_is_fine(uint32_t preset, uint32_t b)    { return sbp_n02_is_disk(preset, b); }
SBP_EXPORT("sbp_n06_is_coarse")      uint32_t sbp_n06_is_coarse(uint32_t preset, uint32_t b)  { return sbp_n02_is_exterior(preset, b); }
SBP_EXPORT("sbp_n06_rebase_compose") uint64_t sbp_n06_rebase_compose(uint32_t preset, uint32_t b1, uint32_t b2) { return w_mul_res(preset, b1, b2); }
SBP_EXPORT("sbp_n06_rebase_ratio")   uint64_t sbp_n06_rebase_ratio(uint32_t preset, uint32_t b1, uint32_t b2)   { return w_div_res(preset, b1, b2); }

static uint32_t wl_rad_is_disk(uint32_t W, uint32_t r) {
    if (W < 3u) return 0u;
    uint32_t v = r & mask_bits(W);
    return (v >= 2u && v < (1u << (W - 1u))) ? 1u : 0u;
}

static uint32_t wl_rad_is_ext(uint32_t W, uint32_t r) {
    if (W < 3u) return 0u;
    uint32_t m = mask_bits(W);
    uint32_t v = r & m;
    return (v >= (1u << (W - 1u)) && v <= m - 2u) ? 1u : 0u;
}

SBP_EXPORT("sbp_n07_cx_spiral_step")
uint32_t sbp_n07_cx_spiral_step(uint32_t wr, uint32_t wt, uint32_t w) {
    return sbp_wline_add(wr + wt, 0u, w, 1u);
}

SBP_EXPORT("sbp_n07_cx_gray_recip")
uint32_t sbp_n07_cx_gray_recip(uint32_t wr, uint32_t wt, uint32_t g) {
    uint32_t W = wr + wt;
    if (W < 1u) return 0u;
    return (g & mask_bits(W)) ^ (1u << (W - 1u));
}

SBP_EXPORT("sbp_n07_cx_is_disk")
uint32_t sbp_n07_cx_is_disk(uint32_t wr, uint32_t wt, uint32_t w) {
    uint32_t r = wt >= 32u ? 0u : ((w & mask_bits(wr + wt)) >> wt);
    return wl_rad_is_disk(wr, r);
}

SBP_EXPORT("sbp_n07_cx_is_exterior")
uint32_t sbp_n07_cx_is_exterior(uint32_t wr, uint32_t wt, uint32_t w) {
    uint32_t r = wt >= 32u ? 0u : ((w & mask_bits(wr + wt)) >> wt);
    return wl_rad_is_ext(wr, r);
}

SBP_EXPORT("sbp_n07_cx_is_sentinel")
uint32_t sbp_n07_cx_is_sentinel(uint32_t wr, uint32_t wt, uint32_t w) {
    return (!sbp_n07_cx_is_disk(wr, wt, w) && !sbp_n07_cx_is_exterior(wr, wt, w)) ? 1u : 0u;
}

SBP_EXPORT("sbp_n08_sent_neg")
uint32_t sbp_n08_sent_neg(uint32_t s) { return sbp_sentinel2_neg(s & 3u); }

SBP_EXPORT("sbp_n08_sent_add")
uint32_t sbp_n08_sent_add(uint32_t a, uint32_t b) {
    uint32_t x = a & 3u, y = b & 3u;
    if (x == 3u || y == 3u) return 3u;
    if (x == 0u) return y;
    if (y == 0u) return x;
    return x == y ? x : 3u;
}

SBP_EXPORT("sbp_n08_sent_mul")
uint32_t sbp_n08_sent_mul(uint32_t a, uint32_t b) {
    uint32_t x = a & 3u, y = b & 3u;
    if (x == 3u || y == 3u) return 3u;
    if (x == 0u && y == 0u) return 0u;
    if (x == 0u || y == 0u) return 3u;
    return x == y ? 2u : 1u;
}

SBP_EXPORT("sbp_n08_sent_recip")
uint32_t sbp_n08_sent_recip(uint32_t s) {
    uint32_t v = s & 3u;
    if (v == 0u) return 2u;
    if (v == 1u || v == 2u) return 0u;
    return 3u;
}

SBP_EXPORT("sbp_n08_sent_embed")
uint64_t sbp_n08_sent_embed(uint32_t preset, uint32_t s) {
    sbp_fmt_t f = fmt_of(preset);
    switch (s & 3u) {
        case 0u: return pack_res(1u, 0u);
        case 1u: return pack_res(1u, 1u);
        case 2u: return pack_res(1u, f.pos_inf);
        default: return pack_res(1u, f.nan);
    }
}

SBP_EXPORT("sbp_n08_sent_project")
int32_t sbp_n08_sent_project(uint32_t preset, uint32_t w) {
    sbp_fmt_t f = fmt_of(preset);
    uint32_t c = w & f.mask;
    if (c == 0u) return 0;
    if (c == 1u) return 1;
    if (c == f.pos_inf) return 2;
    if (c == f.nan) return 3;
    return -1;
}

/* ========================================================================= */
/* N09-N16: Analytic, Prime, Quadratic, Kuttaka, Pade, Divisor, Radical      */
/* ========================================================================= */

SBP_EXPORT("sbp_n09_radial_decay")
uint64_t sbp_n09_radial_decay(uint32_t preset, uint32_t log_word, uint32_t sn, uint32_t sd) {
    if (w_is_zero(preset, sd) || !w_is_pos(preset, log_word)) return pack_res(1u, w_nan(preset));
    if (w_cmp(preset, sn, sd) == 0) return w_recip_res(preset, log_word);
    if (w_is_zero(preset, sn)) return pack_res(1u, w_one(preset));
    if (w_cmp(preset, sn, w_neg(preset, sd)) == 0) return pack_res(1u, w_mask(preset, log_word));
    uint32_t inv = w_recip(preset, log_word);
    uint32_t one = w_one(preset);
    uint32_t d_inv = w_sub(preset, inv, one);
    uint32_t scaled = w_sdiv(preset, w_ring_mul(preset, d_inv, sn), sd);
    return w_add_res(preset, one, scaled);
}

SBP_EXPORT("sbp_n09a_spf")
uint64_t sbp_n09a_spf(uint32_t preset, uint32_t n) {
    uint32_t step = w_step(preset);
    if (!w_is_pos(preset, n)) return pack_res(1u, 0u);
    if (w_cmp(preset, n, step) == 0) return pack_res(1u, step);
    uint32_t d = w_add(preset, step, step);
    for (int i = 0; i < 512 && w_cmp(preset, w_ring_mul(preset, d, d), n) <= 0; i++) {
        if (w_is_zero(preset, w_mod_euc(preset, n, d))) return pack_res(1u, d);
        d = w_add(preset, d, step);
    }
    return pack_res(1u, w_mask(preset, n));
}

SBP_EXPORT("sbp_n09a_is_prime")
uint32_t sbp_n09a_is_prime(uint32_t preset, uint32_t n) {
    uint32_t step = w_step(preset);
    uint32_t two = w_add(preset, step, step);
    uint32_t spf = (uint32_t)sbp_n09a_spf(preset, n);
    return (w_cmp(preset, n, two) >= 0 && w_cmp(preset, spf, n) == 0) ? 1u : 0u;
}

SBP_EXPORT("sbp_n10_phase_osc_polar")
uint64_t sbp_n10_phase_osc_polar(uint32_t preset, uint32_t rho_disp,
                                 uint32_t sn, uint32_t sd, uint32_t tn, uint32_t td) {
    uint32_t dr = w_is_zero(preset, sd) ? 0u : w_sdiv(preset, w_ring_mul(preset, rho_disp, sn), sd);
    uint32_t dt = w_is_zero(preset, td) ? 0u : w_sdiv(preset, w_ring_mul(preset, rho_disp, tn), td);
    return pack_u32_pair(w_sub(preset, w_one(preset), dr), w_neg(preset, dt));
}

SBP_EXPORT("sbp_n11_gauss_kernel")
uint64_t sbp_n11_gauss_kernel(uint32_t preset, uint32_t tn, uint32_t td, uint32_t d) {
    if (w_is_zero(preset, td)) return pack_res(1u, w_nan(preset));
    sbp_fmt_t f = fmt_of(preset);
    uint32_t d2 = w_ring_mul(preset, d, d);
    uint32_t step_d = w_ring_mul(preset, d2, sbp_word_from_steps(preset, (int64_t)f.rdx));
    uint32_t scaled = w_sdiv(preset, w_ring_mul(preset, tn, step_d), td);
    return w_sub_res(preset, w_one(preset), scaled);
}

SBP_EXPORT("sbp_n11_gauss_time_mirror")
uint64_t sbp_n11_gauss_time_mirror(uint32_t preset, uint32_t tn, uint32_t td) {
    return pack_u32_pair(w_mask(preset, td), w_mask(preset, tn));
}

SBP_EXPORT("sbp_n12_qleg_neg_one")
uint64_t sbp_n12_qleg_neg_one(uint32_t preset, uint32_t p) {
    uint32_t step = w_step(preset);
    uint32_t two = w_add(preset, step, step);
    if (w_cmp(preset, p, two) <= 0 || w_is_zero(preset, w_mod_euc(preset, p, two))) {
        return pack_res(1u, 0u);
    }
    uint32_t half_pm1 = w_divmod(preset, w_sub(preset, p, step), two).q;
    return pack_res(1u, w_is_zero(preset, w_mod_euc(preset, half_pm1, two)) ? w_one(preset) : w_neg_one(preset));
}

SBP_EXPORT("sbp_n12_binom")
uint64_t sbp_n12_binom(uint32_t preset, uint32_t n, uint32_t k) {
    uint32_t step = w_step(preset);
    if (w_is_neg(preset, k) || w_cmp(preset, k, n) > 0) return pack_res(1u, 0u);
    uint32_t nk = w_sub(preset, n, k);
    if (w_cmp(preset, k, nk) > 0) k = nk;
    uint32_t res = step;
    uint32_t i = 0u;
    for (int iter = 0; iter < 512 && w_cmp(preset, i, k) < 0; iter++) {
        res = w_ring_mul(preset, res, w_sub(preset, n, i));
        i = w_add(preset, i, step);
        res = w_divmod(preset, res, i).q;
    }
    return pack_res(1u, res);
}

SBP_EXPORT("sbp_n13_sdiv")
uint64_t sbp_n13_sdiv(uint32_t preset, uint32_t a, uint32_t b) { return pack_res(1u, w_sdiv(preset, a, b)); }

SBP_EXPORT("sbp_n13_srem")
uint64_t sbp_n13_srem(uint32_t preset, uint32_t a, uint32_t b) { return pack_res(1u, w_srem(preset, a, b)); }

SBP_EXPORT("sbp_n13c_ram_exp_pade")
uint64_t sbp_n13c_ram_exp_pade(uint32_t preset, uint32_t u, uint32_t v, uint32_t k) {
    uint32_t p0 = w_one(preset), q0 = 0u;
    uint32_t p1 = w_scale_nat(preset, v, 2ULL), q1 = w_one(preset);
    uint32_t aj = w_mul(preset, u, u);
    for (uint32_t j = 1u; j <= k; j++) {
        uint32_t bj = w_scale_nat(preset, v, (uint64_t)(4u * j + 2u));
        uint32_t pn = w_add(preset, w_mul(preset, bj, p1), w_mul(preset, aj, p0));
        uint32_t qn = w_add(preset, w_mul(preset, bj, q1), w_mul(preset, aj, q0));
        p0 = p1; q0 = q1;
        p1 = pn; q1 = qn;
    }
    uint32_t uq = w_mul(preset, u, q1);
    return pack_u32_pair(w_add(preset, p1, uq), w_sub(preset, p1, uq));
}

SBP_EXPORT("sbp_n13d_padovan")
uint64_t sbp_n13d_padovan(uint32_t preset, uint32_t k) {
    uint32_t step = w_step(preset);
    if (k <= 2u) return pack_res(1u, step);
    uint32_t p0 = step, p1 = step, p2 = step;
    for (uint32_t i = 3u; i <= k; i++) {
        uint32_t pn = w_add(preset, p0, p1);
        p0 = p1; p1 = p2; p2 = pn;
    }
    return pack_res(1u, p2);
}

SBP_EXPORT("sbp_n13f_coprime_part")
uint64_t sbp_n13f_coprime_part(uint32_t preset, uint32_t f, uint32_t M) {
    if (!w_is_pos(preset, M) || !w_is_pos(preset, f)) return pack_res(1u, 0u);
    uint32_t step = w_step(preset);
    uint32_t r = M;
    for (int i = 0; i < 64; i++) {
        uint32_t g = w_gcd(preset, r, f);
        if (w_cmp(preset, g, step) <= 0) break;
        r = w_divmod(preset, r, g).q;
    }
    return pack_res(1u, r);
}

SBP_EXPORT("sbp_n13f_coprime_lift")
uint64_t sbp_n13f_coprime_lift(uint32_t preset, uint32_t n, uint32_t f, uint32_t M) {
    if (!w_is_pos(preset, f) || !w_is_pos(preset, M)) return pack_res(1u, 0u);
    uint32_t step = w_step(preset);
    uint32_t m_cop = (uint32_t)sbp_n13f_coprime_part(preset, f, M);
    uint32_t n0 = w_mod_euc(preset, n, f);
    if (w_cmp(preset, m_cop, step) <= 0) return pack_res(1u, n0);
    uint32_t inv = 0u;
    if (!w_mod_inverse(preset, f, m_cop, &inv)) return pack_res(1u, n0);
    uint32_t k = w_mod_euc(preset, w_ring_mul(preset, w_sub(preset, step, n0), inv), m_cop);
    return pack_res(1u, w_add(preset, n0, w_ring_mul(preset, f, k)));
}

SBP_EXPORT("sbp_n14_divisor_count")
uint64_t sbp_n14_divisor_count(uint32_t preset, uint32_t n) {
    if (!w_is_pos(preset, n)) return pack_res(1u, 0u);
    uint32_t step = w_step(preset);
    uint32_t two = w_add(preset, step, step);
    uint32_t cnt = 0u;
    uint32_t d = step;
    for (int i = 0; i < 512 && w_cmp(preset, w_ring_mul(preset, d, d), n) <= 0; i++) {
        wdiv_t dm = w_divmod(preset, n, d);
        if (w_is_zero(preset, dm.r)) cnt = w_add(preset, cnt, w_cmp(preset, dm.q, d) == 0 ? step : two);
        d = w_add(preset, d, step);
    }
    return pack_res(1u, cnt);
}

SBP_EXPORT("sbp_n14_divisor_sum")
uint64_t sbp_n14_divisor_sum(uint32_t preset, uint32_t n) {
    if (!w_is_pos(preset, n)) return pack_res(1u, 0u);
    uint32_t step = w_step(preset);
    uint32_t sum = 0u;
    uint32_t d = step;
    for (int i = 0; i < 512 && w_cmp(preset, w_ring_mul(preset, d, d), n) <= 0; i++) {
        wdiv_t dm = w_divmod(preset, n, d);
        if (w_is_zero(preset, dm.r)) {
            sum = w_add(preset, sum, d);
            if (w_cmp(preset, dm.q, d) != 0) sum = w_add(preset, sum, dm.q);
        }
        d = w_add(preset, d, step);
    }
    return pack_res(1u, sum);
}

SBP_EXPORT("sbp_n15_chebyshev_lcm")
uint64_t sbp_n15_chebyshev_lcm(uint32_t preset, uint32_t X) {
    uint32_t step = w_step(preset);
    uint32_t res = step;
    uint32_t i = w_add(preset, step, step);
    for (int iter = 0; iter < 512 && w_cmp(preset, i, X) <= 0; iter++) {
        uint32_t g = w_gcd(preset, res, i);
        res = w_ring_mul(preset, w_divmod(preset, res, g).q, i);
        i = w_add(preset, i, step);
    }
    return pack_res(1u, res);
}

SBP_EXPORT("sbp_n15_von_mangoldt_sbp")
uint64_t sbp_n15_von_mangoldt_sbp(uint32_t preset, uint32_t base_log_word, uint32_t n) {
    uint32_t step = w_step(preset);
    return pack_res(1u, (w_cmp(preset, wl_von_mangoldt_base(preset, n), step) > 0)
        ? w_mask(preset, base_log_word) : w_one(preset));
}

SBP_EXPORT("sbp_n16_is_squarefree")
uint32_t sbp_n16_is_squarefree(uint32_t preset, uint32_t n) {
    return (w_is_pos(preset, n) && w_cmp(preset, wl_radical(preset, n), n) == 0) ? 1u : 0u;
}

SBP_EXPORT("sbp_n16_rad_product")
uint64_t sbp_n16_rad_product(uint32_t preset, uint32_t a, uint32_t b, uint32_t c) {
    uint32_t step = w_step(preset);
    if (!w_is_pos(preset, a) || !w_is_pos(preset, b) || !w_is_pos(preset, c)) return pack_res(1u, step);
    uint32_t r1 = wl_radical(preset, a);
    uint32_t r12 = w_ring_mul(preset, r1, wl_radical(preset, (uint32_t)sbp_n13f_coprime_part(preset, r1, b)));
    return pack_res(1u, w_ring_mul(preset, r12, wl_radical(preset, (uint32_t)sbp_n13f_coprime_part(preset, r12, c))));
}

/* ========================================================================= */
/* N17-N33: Lattice, Hensel, Cohomology, Eisenstein, Walsh, CF, EC, Tensor   */
/* ========================================================================= */

SBP_EXPORT("sbp_n18_geom_sum")
uint64_t sbp_n18_geom_sum(uint32_t preset, uint32_t n_steps, uint32_t x, uint32_t y) {
    uint32_t sum = 0u, ypow = w_one(preset);
    for (uint32_t i = 0u; i < n_steps; i++) {
        sum = w_add(preset, w_mul(preset, sum, x), ypow);
        ypow = w_mul(preset, ypow, y);
    }
    return pack_res(1u, sum);
}

SBP_EXPORT("sbp_n19_hensel_inv_step")
uint64_t sbp_n19_hensel_inv_step(uint32_t preset, uint32_t a, uint32_t u, uint32_t m_sq) {
    uint32_t step = w_step(preset);
    uint32_t two = w_add(preset, step, step);
    return pack_res(1u, w_mod_euc(preset, w_ring_mul(preset, u, w_sub(preset, two, w_ring_mul(preset, a, u))), m_sq));
}

SBP_EXPORT("sbp_n19_hensel_sqrt_step")
uint64_t sbp_n19_hensel_sqrt_step(uint32_t preset, uint32_t D, uint32_t x, uint32_t u, uint32_t m_sq) {
    uint32_t diff = w_sub(preset, w_ring_mul(preset, x, x), D);
    return pack_res(1u, w_mod_euc(preset, w_sub(preset, x, w_ring_mul(preset, diff, u)), m_sq));
}

SBP_EXPORT("sbp_n20_coboundary")
uint64_t sbp_n20_coboundary(uint32_t preset, uint32_t m, uint32_t chi_g, uint32_t u) {
    uint32_t step = w_step(preset);
    return pack_res(1u, w_mod_euc(preset, w_ring_mul(preset, w_sub(preset, chi_g, step), u), m));
}

SBP_EXPORT("sbp_n20a_cup_1_1")
uint64_t sbp_n20a_cup_1_1(uint32_t preset, uint32_t m, uint32_t chi2_g, uint32_t c1_g, uint32_t c2_h) {
    return pack_res(1u, w_mod_euc(preset, w_ring_mul(preset, w_ring_mul(preset, c1_g, chi2_g), c2_h), m));
}

SBP_EXPORT("sbp_n20a_norm_sum")
uint64_t sbp_n20a_norm_sum(uint32_t preset, uint32_t m, uint32_t chi_g, uint32_t n_steps) {
    if (!w_is_pos(preset, m)) return pack_res(1u, 0u);
    uint32_t step = w_step(preset);
    uint32_t acc = 0u;
    uint32_t pw = w_mod_euc(preset, step, m);
    uint32_t ch = w_mod_euc(preset, chi_g, m);
    for (uint32_t i = 0u; i < n_steps; i++) {
        acc = w_mod_euc(preset, w_add(preset, acc, pw), m);
        pw = w_ring_mul_mod(preset, pw, ch, m);
    }
    return pack_res(1u, acc);
}

SBP_EXPORT("sbp_n21_uhp_cusp_steps")
uint64_t sbp_n21_uhp_cusp_steps(uint32_t preset, uint32_t p, uint32_t q) {
    uint32_t step = w_step(preset);
    uint32_t steps = 0u;
    for (int i = 0; i < 128 && !w_is_zero(preset, q); i++) {
        uint32_t r = w_srem(preset, p, q);
        p = q;
        q = r;
        steps = w_add(preset, steps, step);
    }
    return pack_res(1u, steps);
}

SBP_EXPORT("sbp_n21a_eis_is_unit")
uint32_t sbp_n21a_eis_is_unit(uint32_t preset, uint32_t a, uint32_t b) {
    uint32_t norm = w_add(preset, w_sub(preset, w_mul(preset, a, a), w_mul(preset, a, b)), w_mul(preset, b, b));
    return w_cmp(preset, norm, w_one(preset)) == 0 ? 1u : 0u;
}

SBP_EXPORT("sbp_n21a_eis_mul")
uint64_t sbp_n21a_eis_mul(uint32_t preset, uint32_t xa, uint32_t xb, uint32_t ya, uint32_t yb) {
    uint32_t ra = w_sub(preset, w_mul(preset, xa, ya), w_mul(preset, xb, yb));
    uint32_t rb = w_sub(preset, w_add(preset, w_mul(preset, xa, yb), w_mul(preset, xb, ya)), w_mul(preset, xb, yb));
    return pack_u32_pair(ra, rb);
}

SBP_EXPORT("sbp_n22_walsh_char")
uint64_t sbp_n22_walsh_char(uint32_t preset, uint32_t k, uint32_t x) {
    sbp_fmt_t f = fmt_of(preset);
    uint32_t v = (k & x) & f.mask;
    return pack_res(1u, (popcount_u32(v) & 1u) ? f.neg_one : f.one);
}

SBP_EXPORT("sbp_n22_hadamard_sequency")
uint64_t sbp_n22_hadamard_sequency(uint32_t preset, uint32_t k, uint32_t x) {
    sbp_fmt_t f = fmt_of(preset);
    return sbp_n22_walsh_char(preset, sbp_gray_encode(k & f.mask), x);
}

SBP_EXPORT("sbp_n23_idele_inv")
uint64_t sbp_n23_idele_inv(uint32_t preset, uint32_t a) { return w_recip_res(preset, a); }

SBP_EXPORT("sbp_n23_idele_norm2")
uint64_t sbp_n23_idele_norm2(uint32_t preset, uint32_t arch, uint32_t f0, uint32_t f1) {
    uint64_t pr = w_mul_res(preset, f0, f1);
    uint32_t p_sf = (uint32_t)(pr >> 32), p_w = (uint32_t)pr;
    uint64_t qr = w_div_res(preset, arch, p_w);
    uint32_t q_sf = (uint32_t)(qr >> 32), q_w = (uint32_t)qr;
    return pack_res(p_sf * q_sf, q_w);
}

SBP_EXPORT("sbp_n24_idele_even")
uint64_t sbp_n24_idele_even(uint32_t preset, uint32_t w) {
    return w_add_res(preset, w, w_neg(preset, w));
}

SBP_EXPORT("sbp_n25_ray_norm2")
uint64_t sbp_n25_ray_norm2(uint32_t preset, uint32_t lr, uint32_t li) {
    uint64_t r2 = w_mul_res(preset, lr, lr);
    uint64_t i2 = w_mul_res(preset, li, li);
    uint32_t r_sf = (uint32_t)(r2 >> 32), r_w = (uint32_t)r2;
    uint32_t i_sf = (uint32_t)(i2 >> 32), i_w = (uint32_t)i2;
    uint64_t sum = w_add_res(preset, r_w, i_w);
    uint32_t s_sf = (uint32_t)(sum >> 32), s_w = (uint32_t)sum;
    return pack_res(r_sf * i_sf * s_sf, s_w);
}

SBP_EXPORT("sbp_n26_chi5_polar")
uint64_t sbp_n26_chi5_polar(uint32_t preset, uint32_t wt, uint32_t n) {
    uint32_t w1 = w_step(preset);
    uint32_t w2 = w_add(preset, w1, w1);
    uint32_t w3 = w_add(preset, w2, w1);
    uint32_t w5 = w_add(preset, w3, w2);
    uint32_t r = w_mod_euc(preset, n, w5);
    if (w_is_zero(preset, r)) return pack_res(1u, 0u);
    if (wt < 2u) return pack_res(0u, 0u);
    uint32_t q = 1u << (wt - 2u);
    uint32_t th = (w_cmp(preset, r, w1) == 0) ? 0u : ((w_cmp(preset, r, w2) == 0) ? q : ((w_cmp(preset, r, w3) == 0) ? 3u * q : 2u * q));
    return pack_res(0u, th);
}

SBP_EXPORT("sbp_n26_chi5_reim")
uint64_t sbp_n26_chi5_reim(uint32_t preset, uint32_t n) {
    uint32_t w1 = w_step(preset);
    uint32_t w2 = w_add(preset, w1, w1);
    uint32_t w3 = w_add(preset, w2, w1);
    uint32_t w5 = w_add(preset, w3, w2);
    uint32_t r = w_mod_euc(preset, n, w5);
    uint32_t o = w_one(preset), no = w_neg_one(preset);
    if (w_cmp(preset, r, w1) == 0) return pack_u32_pair(o, 0u);
    if (w_cmp(preset, r, w2) == 0) return pack_u32_pair(0u, o);
    if (w_cmp(preset, r, w3) == 0) return pack_u32_pair(0u, no);
    if (w_is_zero(preset, r))      return pack_u32_pair(0u, 0u);
    return pack_u32_pair(no, 0u);
}

SBP_EXPORT("sbp_n27_cayley_u")
uint64_t sbp_n27_cayley_u(uint32_t preset, uint32_t a, uint32_t b) {
    return pack_u32_pair(w_sub(preset, b, a), w_add(preset, b, a));
}

SBP_EXPORT("sbp_n28_sinh_offset")
uint64_t sbp_n28_sinh_offset(uint32_t preset, uint32_t w) {
    uint64_t inv = w_recip_res(preset, w);
    uint32_t inv_sf = (uint32_t)(inv >> 32), inv_w = (uint32_t)inv;
    uint64_t diff = w_sub_res(preset, w, inv_w);
    uint32_t d_sf = (uint32_t)(diff >> 32), d_w = (uint32_t)diff;
    return pack_res(inv_sf * d_sf, d_w);
}

SBP_EXPORT("sbp_n28_pell_norm")
uint64_t sbp_n28_pell_norm(uint32_t preset, uint32_t D, uint32_t p, uint32_t q) {
    return w_sub_res(preset, w_mul(preset, p, p), w_mul(preset, D, w_mul(preset, q, q)));
}

SBP_EXPORT("sbp_n28_lambert_tanh_cf")
uint64_t sbp_n28_lambert_tanh_cf(uint32_t preset, uint32_t u, uint32_t v, uint32_t k) {
    uint32_t p0 = w_one(preset), q0 = 0u;
    uint32_t p1 = w_mask(preset, v), q1 = w_one(preset);
    uint32_t aj = w_mul(preset, u, u);
    for (uint32_t j = 1u; j <= k; j++) {
        uint32_t bj = w_scale_nat(preset, v, (uint64_t)(2u * j + 1u));
        uint32_t pn = w_add(preset, w_mul(preset, bj, p1), w_mul(preset, aj, p0));
        uint32_t qn = w_add(preset, w_mul(preset, bj, q1), w_mul(preset, aj, q0));
        p0 = p1; q0 = q1; p1 = pn; q1 = qn;
    }
    return pack_u32_pair(w_mul(preset, u, q1), p1);
}

SBP_EXPORT("sbp_n28b_ram_ln_ratio")
uint64_t sbp_n28b_ram_ln_ratio(uint32_t preset, uint32_t A, uint32_t B, uint32_t k) {
    uint32_t a = w_sub(preset, B, A), b = w_add(preset, B, A);
    uint32_t p0 = w_one(preset), q0 = 0u;
    uint32_t p1 = b, q1 = w_one(preset);
    uint32_t a2 = w_mul(preset, a, a);
    for (uint32_t j = 1u; j <= k; j++) {
        uint32_t bj = w_scale_nat(preset, b, (uint64_t)(2u * j + 1u));
        uint32_t aj = w_neg(preset, w_scale_nat(preset, a2, (uint64_t)(j * j)));
        uint32_t pn = w_add(preset, w_mul(preset, bj, p1), w_mul(preset, aj, p0));
        uint32_t qn = w_add(preset, w_mul(preset, bj, q1), w_mul(preset, aj, q0));
        p0 = p1; q0 = q1; p1 = pn; q1 = qn;
    }
    return pack_u32_pair(w_mul(preset, w_scale_nat(preset, a, 2ULL), q1), p1);
}

SBP_EXPORT("sbp_n29_curve_genus")
uint64_t sbp_n29_curve_genus(uint32_t preset, uint32_t d) {
    uint32_t step = w_step(preset);
    uint32_t two = w_add(preset, step, step);
    if (w_cmp(preset, d, step) < 0) return pack_res(1u, 0u);
    return pack_res(1u, w_divmod(preset, w_ring_mul(preset, w_sub(preset, d, step), w_sub(preset, d, two)), two).q);
}

SBP_EXPORT("sbp_n30_agm_geo")
uint64_t sbp_n30_agm_geo(uint32_t preset, uint32_t a, uint32_t b) {
    sbp_fmt_t f = fmt_of(preset);
    if (!w_is_pos(preset, a) || !w_is_pos(preset, b)) return pack_res(1u, f.nan);
    int64_t one = (int64_t)f.one;
    int64_t prod_pos = sbp_line_add_i64(one, (int64_t)(a & f.mask), (int64_t)(b & f.mask));
    return pack_res(1u, (uint32_t)(one + floor_div_i64(sbp_line_sub_i64(0, prod_pos, one), 2)));
}

SBP_EXPORT("sbp_n31_mat2_rank_mod")
uint32_t sbp_n31_mat2_rank_mod(uint32_t preset, uint32_t p, uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    if (w_cmp(preset, p, w_step(preset)) <= 0) return 0u;
    if (w_is_zero(preset, w_mod_euc(preset, a, p)) && w_is_zero(preset, w_mod_euc(preset, b, p)) &&
        w_is_zero(preset, w_mod_euc(preset, c, p)) && w_is_zero(preset, w_mod_euc(preset, d, p))) return 0u;
    uint32_t det = w_sub(preset, w_ring_mul(preset, a, d), w_ring_mul(preset, b, c));
    return w_is_zero(preset, w_mod_euc(preset, det, p)) ? 1u : 2u;
}

SBP_EXPORT("sbp_n32_dual_reading_step")
uint64_t sbp_n32_dual_reading_step(uint32_t preset, uint32_t state, uint32_t target) {
    uint64_t res = w_sub_res(preset, target, state);
    uint32_t r_sf = (uint32_t)(res >> 32), r_w = (uint32_t)res;
    uint64_t out = w_add_res(preset, state, r_w);
    uint32_t o_sf = (uint32_t)(out >> 32), o_w = (uint32_t)out;
    return pack_res(r_sf * o_sf, o_w);
}

SBP_EXPORT("sbp_n32_geo_reading_step")
uint64_t sbp_n32_geo_reading_step(uint32_t preset, uint32_t state, uint32_t target) {
    uint64_t ratio = w_div_res(preset, target, state);
    uint32_t r_sf = (uint32_t)(ratio >> 32), r_w = (uint32_t)ratio;
    uint64_t out = w_mul_res(preset, state, r_w);
    uint32_t o_sf = (uint32_t)(out >> 32), o_w = (uint32_t)out;
    return pack_res(r_sf * o_sf, o_w);
}

SBP_EXPORT("sbp_n32_lin_solver_step")
uint64_t sbp_n32_lin_solver_step(uint32_t preset, uint32_t mu_num, uint32_t mu_den,
                                 uint32_t m0, uint32_t b, uint32_t x) {
    if (w_is_zero(preset, mu_den)) return pack_res(1u, w_mask(preset, x));
    uint32_t res_b = w_sub(preset, b, x);
    uint32_t res_m = w_sub(preset, x, m0);
    uint32_t num = w_mul(preset, w_sub(preset, mu_den, mu_num),
                         w_sub(preset, w_mul(preset, res_b, mu_den), w_mul(preset, mu_num, res_m)));
    return w_add_res(preset, x, w_div(preset, num, w_mul(preset, mu_den, mu_den)));
}

SBP_EXPORT("sbp_n32_dff_switch_step")
uint64_t sbp_n32_dff_switch_step(uint32_t preset, uint32_t s, uint32_t sth, uint32_t m0, uint32_t b,
                                 uint32_t B, uint32_t C, uint32_t xn, uint32_t xd) {
    if (w_cmp(preset, s, sth) < 0) {
        uint32_t num = w_add(preset, xn, w_mul(preset, w_add(preset, w_scale_nat(preset, b, 2ULL), m0), xd));
        return pack_u32_pair(num, w_scale_nat(preset, xd, 4ULL));
    }
    return pack_u32_pair(w_mul(preset, w_mul(preset, B, C), xd), w_add(preset, xn, w_mul(preset, C, xd)));
}

SBP_EXPORT("sbp_n33_m2_pos_def")
uint32_t sbp_n33_m2_pos_def(uint32_t preset, uint32_t g11, uint32_t g12, uint32_t g22) {
    if (!w_is_pos(preset, g11)) return 0u;
    return w_is_pos(preset, w_sub(preset, w_mul(preset, g11, g22), w_mul(preset, g12, g12))) ? 1u : 0u;
}

SBP_EXPORT("sbp_n33_m2_contract_num")
uint64_t sbp_n33_m2_contract_num(uint32_t preset, uint32_t g11, uint32_t g12, uint32_t g22,
                                 uint32_t t11, uint32_t t12, uint32_t t22) {
    uint32_t mid = w_scale_nat(preset, w_mul(preset, g12, t12), 2ULL);
    return w_add_res(preset, w_sub(preset, w_mul(preset, g22, t11), mid), w_mul(preset, g11, t22));
}

SBP_EXPORT("sbp_n33_einstein_4d_trace")
uint64_t sbp_n33_einstein_4d_trace(uint32_t preset, uint32_t R, uint32_t Lambda) {
    return w_sub_res(preset, w_scale_nat(preset, Lambda, 4ULL), R);
}

/* ========================================================================= */
/* Preserved Pre-Existing Layer 2/3 Rocq-Vector Helpers                      */
/* ========================================================================= */

static inline int64_t sdiv_i64_raw(int64_t a, int64_t b) {
    if (b == 0) return 0;
    if (b > 0) return floor_div_i64(2 * a + b, 2 * b);
    return -floor_div_i64(2 * a - b, -2 * b);
}

static int64_t kuttaka_gcd_x_raw(int64_t a, int64_t b, int64_t *x_out) {
    int64_t r0 = a, r1 = b, s0 = 1, s1 = 0;
    while (r1 != 0) {
        int64_t q = sdiv_i64_raw(r0, r1);
        int64_t r2 = r0 - q * r1;
        int64_t s2 = s0 - q * s1;
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
    }
    if (r0 < 0) { r0 = -r0; s0 = -s0; }
    if (x_out) *x_out = s0;
    return r0;
}

SBP_EXPORT("sbp_zpow_mod")
int64_t sbp_zpow_mod(int64_t a, uint64_t k, int64_t p) {
    if (p <= 0) return 0;
    int64_t base = mod_euc_i64(a, p);
    int64_t res = 1 % p;
    while (k > 0ULL) {
        if (k & 1ULL) res = (res * base) % p;
        base = (base * base) % p;
        k >>= 1;
    }
    return res;
}

SBP_EXPORT("sbp_qleg")
int32_t sbp_qleg(int64_t p, int64_t n) {
    if (p <= 2) return 0;
    int64_t r = mod_euc_i64(n, p);
    if (r == 0) return 0;
    return sbp_zpow_mod(r, (uint64_t)((p - 1) / 2), p) == 1 ? 1 : -1;
}

SBP_EXPORT("sbp_kuttaka_gcd_val")
int64_t sbp_kuttaka_gcd_val(int64_t a, int64_t b) { return kuttaka_gcd_x_raw(a, b, 0); }

SBP_EXPORT("sbp_mod_inverse")
int64_t sbp_mod_inverse(int64_t a, int64_t m) {
    int64_t x = 0;
    if (m <= 0 || kuttaka_gcd_x_raw(a, m, &x) != 1) return -1;
    return mod_euc_i64(x, m);
}

SBP_EXPORT("sbp_von_mangoldt_base")
int64_t sbp_von_mangoldt_base(int64_t n) {
    if (n <= 1) return 1;
    for (int64_t d = 2; d <= n / d; d++) {
        if (n % d == 0) {
            while (n % d == 0) n /= d;
            return n == 1 ? d : 1;
        }
    }
    return n;
}

SBP_EXPORT("sbp_radical")
int64_t sbp_radical(int64_t n) {
    if (n <= 1) return 1;
    int64_t rad = 1;
    for (int64_t d = 2; d <= n / d; d++) {
        if (n % d == 0) {
            rad *= d;
            while (n % d == 0) n /= d;
        }
    }
    if (n > 1) rad *= n;
    return rad;
}

SBP_EXPORT("sbp_lattice_covolume2")
int64_t sbp_lattice_covolume2(int64_t a, int64_t b, int64_t c, int64_t d) {
    int64_t det = a * d - b * c;
    return det < 0 ? -det : det;
}

SBP_EXPORT("sbp_eisenstein_norm")
int64_t sbp_eisenstein_norm(int64_t a, int64_t b) { return a * a - a * b + b * b; }

SBP_EXPORT("sbp_elliptic_discriminant")
int64_t sbp_elliptic_discriminant(int64_t a, int64_t b) { return -16 * (4 * a * a * a + 27 * b * b); }
