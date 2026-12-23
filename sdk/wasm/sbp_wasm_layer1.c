/*
 * SBP 4/8/16/32-bit Pure-Integer WebAssembly SDK — Layer 1 (Klein, Gray, Polar, Complex L_C, RCYL, Conversions)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include "sbp_wasm_internal.h"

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

static inline uint32_t convert_sentinel(sbp_fmt_t to, uint32_t cls, uint32_t *out) {
    if (cls == 0u) { *out = 0u; return 1u; }
    if (cls == 1u) { *out = 1u; return 1u; }
    if (cls == 4u) { *out = to.pos_inf; return 1u; }
    if (cls == 5u) { *out = to.nan; return 1u; }
    return 0u;
}

/* Mutual 4/8/16/32-bit same-base pure integer format conversion */
SBP_EXPORT("sbp_convert_format")
uint32_t sbp_convert_format(uint32_t from_p, uint32_t to_p, uint32_t w, uint32_t inv_base) {
    sbp_fmt_t from = fmt_of(from_p), to = fmt_of(to_p);
    uint32_t cls = sbp_classify(from_p, w), sent = 0u;
    if (convert_sentinel(to, cls, &sent)) return sent;
    uint32_t neg = (cls == 2u);
    uint32_t pos_w = neg ? neg_word(from, w) : (w & from.mask);
    int32_t d = (int32_t)pos_w - (int32_t)from.one;
    int64_t d_to;
    if (to.lin_bits >= from.lin_bits) {
        d_to = (int64_t)d << (to.lin_bits - from.lin_bits);
    } else {
        uint32_t sh = from.lin_bits - to.lin_bits;
        uint32_t mag = round_half_away_u32(abs_i32(d), 1u << sh);
        d_to = d < 0 ? -(int64_t)mag : (int64_t)mag;
    }
    return clamp_pos_rail(to, (int64_t)to.one + d_to, neg, inv_base ? to.pos_inf : 0u, inv_base ? 0u : to.pos_inf);
}

SBP_EXPORT("sbp_convert_offset_format")
uint32_t sbp_convert_offset_format(uint32_t from_p, uint32_t to_p, uint32_t w) {
    sbp_fmt_t from = fmt_of(from_p), to = fmt_of(to_p);
    uint32_t cls = sbp_classify(from_p, w), sent = 0u;
    if (convert_sentinel(to, cls, &sent)) return sent;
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
