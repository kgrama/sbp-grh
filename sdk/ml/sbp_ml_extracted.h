/*
 * sbp_ml_extracted.h — Rocq 9.1.1 Coq-Extracted Scalar Reference Kernels & Golden Oracle
 *
 * GENERATED DIRECTLY FROM engine/SBPML_Extract.v via hardware_specs/sbp_ml_emit_c.ml.
 * Composes sdk/c/sbp_two_readings.h (P00F_TwoReadings) and P00/P04/N02/N03/N06 base.
 * ZERO float, ZERO double, ZERO <math.h>, ZERO int64_t/uint64_t/__int128, ZERO raw * / %.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ML_EXTRACTED_H
#define SBP_ML_EXTRACTED_H

#include <stdint.h>
#include <stddef.h>
#include "sbp_two_readings.h"

#ifdef __cplusplus
extern "C" {
#endif

/* 1. Format Constants (P04_Layout.sbp4 / sbp8, N02_RadialLogLine, N03_PhaseCircleLine) */
#define SBPML_S4_I     2
#define SBPML_S4_L     2
#define SBPML_S4_HALF  8
#define SBPML_S4_ONE   12
#define SBPML_S4_GAP   4
#define SBPML_S4_TOP   13
#define SBPML_S4_MASK  15
#define SBPML_S4_Q     4

#define SBPML_S8_I     3
#define SBPML_S8_L     5
#define SBPML_S8_HALF  128
#define SBPML_S8_ONE   192
#define SBPML_S8_GAP   64
#define SBPML_S8_TOP   253
#define SBPML_S8_MASK  255
#define SBPML_S8_Q     32

#define SBPML_P16_WR    8
#define SBPML_P16_WT    8
#define SBPML_P16_HR    128
#define SBPML_P16_QT    64
#define SBPML_P16_HT    128
#define SBPML_P16_RTOP  253

#define SBPML_P8_WR     4
#define SBPML_P8_WT     4
#define SBPML_P8_HR     8
#define SBPML_P8_QT     4
#define SBPML_P8_HT     8
#define SBPML_P8_RTOP   13

/* Coq-exact arithmetic shifts (zero C11 UB, zero raw * / %) */
static inline int32_t sbpml_ashr(int32_t x, int32_t k) {
    if (k <= 0) return x;
    if (k >= 31) return (x < 0) ? -1 : 0;
    return (x >= 0) ? (int32_t)((uint32_t)x >> (uint32_t)k)
                    : (int32_t)(~((~(uint32_t)x) >> (uint32_t)k));
}
static inline int32_t sbpml_shl(int32_t x, int32_t k) {
    if (k <= 0) return x;
    return (int32_t)((uint32_t)x << (uint32_t)k);
}

typedef struct { int32_t w; int32_t db; } sbpml_rebased_t;
typedef struct { int32_t rho; int32_t theta; int32_t beta; } sbpml_p8_rcyl_t;

/* 2. SBPML_Formats (P00_NumberLine.sbp_neg, P00F.mdisp, bit-shift 16b header) */
static inline uint8_t sbpml_s4_is_sentinel(int32_t w) {
    return (uint8_t)(w == 0 || w == 1 || w == 14 || w == 15);
}
static inline uint8_t sbpml_s8_is_sentinel(int32_t w) {
    return (uint8_t)(w == 0 || w == 1 || w == 254 || w == 255);
}
static inline int32_t sbpml_s4_neg(int32_t w) {
    return (w == 0 || w == 15) ? w : (15 - w);
}
static inline int32_t sbpml_s8_neg(int32_t w) {
    return (w == 0 || w == 255) ? w : (255 - w);
}
static inline uint8_t sbpml_s4_is_pos(int32_t w) { return (uint8_t)(w >= SBPML_S4_HALF); }
static inline uint8_t sbpml_s8_is_pos(int32_t w) { return (uint8_t)(w >= SBPML_S8_HALF); }
static inline int32_t sbpml_s4_abs(int32_t w) { return sbpml_s4_is_pos(w) ? w : sbpml_s4_neg(w); }
static inline int32_t sbpml_s8_abs(int32_t w) { return sbpml_s8_is_pos(w) ? w : sbpml_s8_neg(w); }
static inline int32_t sbpml_s4_geo_disp(int32_t w) { return sbpml_s4_abs(w) - SBPML_S4_ONE; }
static inline int32_t sbpml_s8_geo_disp(int32_t w) { return sbpml_s8_abs(w) - SBPML_S8_ONE; }
static inline uint16_t sbpml_hdr_pack(int32_t bid, int32_t soff) {
    return (uint16_t)(((bid & 15) << 12) | (soff & 4095));
}
static inline int32_t sbpml_hdr_base_id(uint16_t h) { return ((int32_t)h >> 12) & 15; }
static inline int32_t sbpml_hdr_s_off(uint16_t h) { return (int32_t)h & 4095; }

/* 3. SBPML_PolarOps (Polar16 8:8 & Dynamic-Scale Polar8 4:4 via P00J / P00M) */
static inline uint16_t sbpml_p16_pack(int32_t r, int32_t t) {
    return (uint16_t)(((r & 255) << 8) | (t & 255));
}
static inline int32_t sbpml_p16_rho(uint16_t w)   { return ((int32_t)w >> 8) & 255; }
static inline int32_t sbpml_p16_theta(uint16_t w) { return (int32_t)w & 255; }
static inline uint8_t sbpml_p16_is_sentinel(uint16_t w) {
    int32_t r = sbpml_p16_rho(w);
    return (uint8_t)(r == 0 || r == 1 || r == 254 || r == 255);
}
static inline uint8_t sbpml_p8_pack(int32_t r, int32_t t) {
    return (uint8_t)(((r & 15) << 4) | (t & 15));
}
static inline int32_t sbpml_p8_rho(uint8_t w)   { return ((int32_t)w >> 4) & 15; }
static inline int32_t sbpml_p8_theta(uint8_t w) { return (int32_t)w & 15; }
static inline uint8_t sbpml_p8_is_sentinel(uint8_t w) {
    int32_t r = sbpml_p8_rho(w);
    return (uint8_t)(r == 0 || r == 1 || r == 14 || r == 15);
}
static inline uint16_t sbpml_p16_conj(uint16_t w)  { return (uint16_t)(w ^ 0x00FFu); }
static inline uint16_t sbpml_p16_neg(uint16_t w)   { return (uint16_t)(w ^ 0x0080u); }
static inline uint16_t sbpml_p16_recip(uint16_t w) { return sbpml_p16_is_sentinel(w) ? w : (uint16_t)(w ^ 0xFFFFu); }
static inline uint16_t sbpml_p16_turn(uint16_t w, int32_t dth) {
    return sbpml_p16_pack(sbpml_p16_rho(w), (sbpml_p16_theta(w) + dth) & 255);
}
static inline uint16_t sbpml_p16_rot90(uint16_t w) { return sbpml_p16_turn(w, SBPML_P16_QT); }
static inline uint16_t sbpml_p16_sqrt(uint16_t w) {
    if (sbpml_p16_is_sentinel(w)) return w;
    return sbpml_p16_pack(SBPML_P16_HR + sbpml_ashr(sbpml_p16_rho(w) - SBPML_P16_HR, 1),
                          sbpml_ashr(sbpml_p16_theta(w), 1));
}
static inline sbpml_rebased_t sbpml_p16_rebase_rho(int32_t r) {
    int32_t db = 0;
    for (int i = 0; i < 4; ++i) {
        if (r >= 254) { r -= 64; db += 1; }
        else if (r <= 1) { r += 64; db -= 1; }
    }
    sbpml_rebased_t out = { r, db };
    return out;
}
static inline sbpml_rebased_t sbpml_p8_rebase_rho(int32_t r, int32_t b) {
    for (int i = 0; i < 4; ++i) {
        if (r >= 14) { r -= 4; b += 1; }
        else if (r <= 1) { r += 4; b -= 1; }
    }
    sbpml_rebased_t out = { r, b };
    return out;
}
static inline sbpml_rebased_t sbpml_p16_mul_rebased(uint16_t a, uint16_t b) {
    int32_t ra = sbpml_p16_rho(a), rb = sbpml_p16_rho(b);
    if (ra == 0 || rb == 0) { sbpml_rebased_t z = { 0, 0 }; return z; }
    sbpml_rebased_t rr = sbpml_p16_rebase_rho(ra + rb - SBPML_P16_HR);
    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, (sbpml_p16_theta(a) + sbpml_p16_theta(b)) & 255), rr.db };
    return out;
}
static inline sbpml_rebased_t sbpml_p16_div_rebased(uint16_t a, uint16_t b) {
    int32_t ra = sbpml_p16_rho(a), rb = sbpml_p16_rho(b);
    if (rb == 0) { sbpml_rebased_t nan = { (int32_t)sbpml_p16_pack(255, 0), 0 }; return nan; }
    if (ra == 0) { sbpml_rebased_t z = { 0, 0 }; return z; }
    sbpml_rebased_t rr = sbpml_p16_rebase_rho(ra - rb + SBPML_P16_HR);
    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, (sbpml_p16_theta(a) - sbpml_p16_theta(b)) & 255), rr.db };
    return out;
}

/* 4. SBPML_Convert (SBP4 <-> SBP8 <-> Polar16 <-> Polar8 via N02 quarter shift) */
static inline int32_t sbpml_clamp(int32_t x, int32_t lo, int32_t hi) {
    return (x < lo) ? lo : ((x > hi) ? hi : x);
}
static inline uint8_t sbpml_s4_to_s8(uint8_t w) {
    if (w == 0u) return 0u;
    if (w == 1u) return 1u;
    if (w == 14u) return 254u;
    if (w == 15u) return 255u;
    int32_t m = SBPML_S8_ONE + sbpml_shl(sbpml_s4_geo_disp((int32_t)w), 3);
    return (uint8_t)((w >= SBPML_S4_HALF) ? m : ((w >= 2u) ? sbpml_s8_neg(m) : 0));
}
static inline uint8_t sbpml_s8_to_s4_with_off(uint8_t w, int32_t soff) {
    if (w == 0u) return 0u;
    if (w == 1u) return 1u;
    if (w == 254u) return 14u;
    if (w == 255u) return 15u;
    int32_t m = sbpml_clamp(SBPML_S4_ONE + sbpml_ashr(sbpml_s8_geo_disp((int32_t)w) - soff, 3),
                            SBPML_S4_HALF, SBPML_S4_TOP);
    return (uint8_t)(sbpml_s8_is_pos((int32_t)w) ? m : sbpml_s4_neg(m));
}
static inline uint16_t sbpml_s8_to_p16(uint8_t w) {
    if (w == 0u) return sbpml_p16_pack(0, 0);
    if (w == 1u) return sbpml_p16_pack(1, 0);
    if (w == 254u) return sbpml_p16_pack(254, 0);
    if (w == 255u) return sbpml_p16_pack(255, 0);
    if (w >= SBPML_S8_HALF) return sbpml_p16_pack(((int32_t)w - SBPML_S8_GAP) & 255, 0);
    return sbpml_p16_pack((sbpml_s8_neg((int32_t)w) - SBPML_S8_GAP) & 255, SBPML_P16_HT);
}
static inline uint8_t sbpml_p16_to_s8(uint16_t w) {
    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);
    if (r == 0) return 0u;
    if (r == 1) return 1u;
    if (r == 254) return 254u;
    if (r == 255) return 255u;
    int32_t pos_w = sbpml_clamp(r + SBPML_S8_GAP, SBPML_S8_HALF, SBPML_S8_TOP);
    return (uint8_t)((t >= SBPML_P16_QT && t < SBPML_P16_QT + SBPML_P16_HT) ? sbpml_s8_neg(pos_w) : pos_w);
}
static inline sbpml_p8_rcyl_t sbpml_p16_to_p8_rcyl(uint16_t w, int32_t beta) {
    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);
    if (r == 0)   { sbpml_p8_rcyl_t o = { 0,  0, beta }; return o; }
    if (r == 1)   { sbpml_p8_rcyl_t o = { 1,  0, beta }; return o; }
    if (r == 254) { sbpml_p8_rcyl_t o = { 14, 0, beta }; return o; }
    if (r == 255) { sbpml_p8_rcyl_t o = { 15, 0, beta }; return o; }
    int32_t r4_raw = SBPML_P8_HR + sbpml_ashr(r - SBPML_P16_HR, 4);
    sbpml_rebased_t rb = sbpml_p8_rebase_rho(r4_raw, beta);
    sbpml_p8_rcyl_t o = { rb.w, sbpml_ashr(t, 4), rb.db };
    return o;
}
static inline uint16_t sbpml_p8_rcyl_to_p16(sbpml_p8_rcyl_t q) {
    if (q.rho == 0)  return sbpml_p16_pack(0, 0);
    if (q.rho == 1)  return sbpml_p16_pack(1, 0);
    if (q.rho == 14) return sbpml_p16_pack(254, 0);
    if (q.rho == 15) return sbpml_p16_pack(255, 0);
    int32_t r8_raw = SBPML_P16_HR + sbpml_shl(q.rho - SBPML_P8_HR, 4) + sbpml_shl(q.beta, 6);
    sbpml_rebased_t rr = sbpml_p16_rebase_rho(r8_raw);
    return sbpml_p16_pack(rr.w, sbpml_shl(q.theta, 4));
}

/* 5. SBPML_Linear (Geometric SBP4xSBP8 -> SBP8 + P00F Halve-and-Square Accumulation) */
static inline sbpml_rebased_t sbpml_s8_rebase_geo(int32_t raw, int32_t beta) {
    for (int i = 0; i < 4; ++i) {
        if (raw > SBPML_S8_TOP) { raw -= SBPML_S8_Q; beta += 1; }
        else if (raw < SBPML_S8_HALF) { raw += SBPML_S8_Q; beta -= 1; }
    }
    sbpml_rebased_t out = { raw, beta };
    return out;
}
static inline sbpml_rebased_t sbpml_s8_geo_mul_rebased(uint8_t a, uint8_t b) {
    if (a == 255u || b == 255u) { sbpml_rebased_t o = { 255, 0 }; return o; }
    if (a == 0u   || b == 0u)   { sbpml_rebased_t o = { 0, 0 }; return o; }
    uint8_t same = (uint8_t)(sbpml_s8_is_pos((int32_t)a) == sbpml_s8_is_pos((int32_t)b));
    if (a == 1u || a == 254u || b == 1u || b == 254u) {
        sbpml_rebased_t o = { same ? 254 : 1, 0 }; return o;
    }
    int32_t raw = sbp_tr_madd(SBPML_S8_I, SBPML_S8_L, sbpml_s8_abs((int32_t)a), sbpml_s8_abs((int32_t)b));
    sbpml_rebased_t rb = sbpml_s8_rebase_geo(raw, 0);
    sbpml_rebased_t out = { same ? rb.w : sbpml_s8_neg(rb.w), rb.db };
    return out;
}
static inline sbpml_rebased_t sbpml_s4_s8_mul_rebased(uint8_t w4, uint8_t x8) {
    return sbpml_s8_geo_mul_rebased(sbpml_s4_to_s8(w4), x8);
}
static inline int32_t sbpml_s8_geo_halve_k(int32_t a, int32_t k) {
    return SBPML_S8_ONE + sbpml_ashr(a - SBPML_S8_ONE, k);
}
static inline int32_t sbpml_s8_geo_square_k(int32_t a, int32_t k) {
    return SBPML_S8_ONE + sbpml_shl(a - SBPML_S8_ONE, k);
}
static inline sbpml_rebased_t sbpml_s8_sadd_hs_pos(int32_t a, int32_t b, int32_t k) {
    int32_t ah = sbpml_s8_geo_halve_k(a, k);
    int32_t bh = sbpml_s8_geo_halve_k(b, k);
    int32_t raw = sbpml_s8_geo_square_k(sbp_tr_madd(SBPML_S8_I, SBPML_S8_L, ah, bh), k);
    return sbpml_s8_rebase_geo(raw, 0);
}
static inline sbpml_rebased_t sbpml_s8_sadd_hs(uint8_t a, uint8_t b, int32_t k) {
    if (a == 255u || b == 255u) { sbpml_rebased_t o = { 255, 0 }; return o; }
    if (a == 0u) { sbpml_rebased_t o = { (int32_t)b, 0 }; return o; }
    if (b == 0u) { sbpml_rebased_t o = { (int32_t)a, 0 }; return o; }
    uint8_t pa = sbpml_s8_is_pos((int32_t)a), pb = sbpml_s8_is_pos((int32_t)b);
    int32_t ma = sbpml_s8_abs((int32_t)a), mb = sbpml_s8_abs((int32_t)b);
    if (pa == pb) {
        sbpml_rebased_t rb = sbpml_s8_sadd_hs_pos(ma, mb, k);
        sbpml_rebased_t out = { pa ? rb.w : sbpml_s8_neg(rb.w), rb.db };
        return out;
    }
    if (ma == mb) { sbpml_rebased_t z = { 0, 0 }; return z; }
    if (mb < ma) {
        sbpml_rebased_t rb = sbpml_s8_rebase_geo(sbp_tr_msub(SBPML_S8_I, SBPML_S8_L, ma, mb), 0);
        sbpml_rebased_t out = { pa ? rb.w : sbpml_s8_neg(rb.w), rb.db };
        return out;
    }
    sbpml_rebased_t rb = sbpml_s8_rebase_geo(sbp_tr_msub(SBPML_S8_I, SBPML_S8_L, mb, ma), 0);
    sbpml_rebased_t out = { pb ? rb.w : sbpml_s8_neg(rb.w), rb.db };
    return out;
}
static inline sbpml_rebased_t sbpml_s8_acc_step(int32_t acc_w, int32_t acc_b, int32_t term_w, int32_t term_b, int32_t k) {
    if (acc_w == 255 || term_w == 255) { sbpml_rebased_t n = { 255, 0 }; return n; }
    if (term_w == 0) { sbpml_rebased_t o = { acc_w, acc_b }; return o; }
    if (acc_w == 0)  { sbpml_rebased_t o = { term_w, term_b }; return o; }
    int32_t diff_b = term_b - acc_b;
    if (diff_b >= 4)  { sbpml_rebased_t o = { term_w, term_b }; return o; }
    if (diff_b <= -4) { sbpml_rebased_t o = { acc_w, acc_b }; return o; }
    sbpml_rebased_t al = sbpml_s8_rebase_geo(sbpml_s8_abs(term_w) + sbpml_shl(diff_b, 5), 0);
    uint8_t tw = (uint8_t)(sbpml_s8_is_pos(term_w) ? al.w : sbpml_s8_neg(al.w));
    sbpml_rebased_t sm = sbpml_s8_sadd_hs((uint8_t)acc_w, tw, k);
    sbpml_rebased_t out = { sm.w, acc_b + al.db + sm.db };
    return out;
}

/* 6. SBPML_Nonlin (ALL Non-Linear Functions Strictly in Polar16) */
static inline uint8_t sbpml_p16_is_neg_half(int32_t t) {
    return (uint8_t)(t >= SBPML_P16_QT && t < SBPML_P16_QT + SBPML_P16_HT);
}
static inline uint16_t sbpml_p16_softmax_shift(uint16_t x, uint16_t x_max) {
    if (sbpml_p16_is_sentinel(x)) return x;
    int32_t r = sbpml_clamp(sbpml_p16_rho(x) - sbpml_p16_rho(x_max) + SBPML_P16_HR, 2, SBPML_P16_HR);
    return sbpml_p16_pack(r, 0);
}
static inline sbpml_rebased_t sbpml_p16_softmax_accum_hs(uint16_t sum_w, uint16_t g_w, int32_t k) {
    if (sbpml_p16_rho(sum_w) == 0) { sbpml_rebased_t o = { (int32_t)g_w, 0 }; return o; }
    if (sbpml_p16_rho(g_w) == 0)   { sbpml_rebased_t o = { (int32_t)sum_w, 0 }; return o; }
    int32_t rs = SBPML_P16_HR + sbpml_ashr(sbpml_p16_rho(sum_w) - SBPML_P16_HR, k);
    int32_t rg = SBPML_P16_HR + sbpml_ashr(sbpml_p16_rho(g_w) - SBPML_P16_HR, k);
    int32_t raw = SBPML_P16_HR + sbpml_shl((rs + rg - SBPML_P16_HR) - SBPML_P16_HR, k);
    sbpml_rebased_t rr = sbpml_p16_rebase_rho(raw);
    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, 0), rr.db };
    return out;
}
static inline sbpml_rebased_t sbpml_p16_softmax_norm(uint16_t g_w, uint16_t sum_w) {
    return sbpml_p16_div_rebased(g_w, sum_w);
}
static inline sbpml_rebased_t sbpml_p16_rad_sq(uint16_t w) {
    if (sbpml_p16_is_sentinel(w)) { sbpml_rebased_t o = { (int32_t)w, 0 }; return o; }
    int32_t raw = SBPML_P16_HR + sbpml_shl(sbpml_p16_rho(w) - SBPML_P16_HR, 1);
    sbpml_rebased_t rr = sbpml_p16_rebase_rho(raw);
    sbpml_rebased_t out = { (int32_t)sbpml_p16_pack(rr.w, 0), rr.db };
    return out;
}
static inline uint16_t sbpml_p16_rmsnorm_inv_rms(uint16_t mean_sq_w) {
    return sbpml_p16_recip(sbpml_p16_sqrt(mean_sq_w));
}
static inline sbpml_rebased_t sbpml_p16_rmsnorm_scale(uint16_t x, uint16_t inv_rms, uint16_t gamma) {
    sbpml_rebased_t t = sbpml_p16_mul_rebased(x, inv_rms);
    sbpml_rebased_t y = sbpml_p16_mul_rebased((uint16_t)t.w, gamma);
    sbpml_rebased_t out = { y.w, t.db + y.db };
    return out;
}
static inline uint16_t sbpml_p16_layernorm_center(uint16_t x, uint16_t mean) {
    if (sbpml_p16_is_sentinel(x)) return x;
    int32_t r = sbpml_clamp(sbpml_p16_rho(x) - sbpml_p16_rho(mean) + SBPML_P16_HR, 2, SBPML_P16_RTOP);
    return sbpml_p16_pack(r, sbpml_p16_theta(x));
}
static inline uint16_t sbpml_p16_tanh(uint16_t w) {
    if (sbpml_p16_is_sentinel(w)) return w;
    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);
    int32_t sat = sbpml_clamp(sbpml_ashr(r, 2), 0, SBPML_P16_QT - 1);
    int32_t r_out = SBPML_P16_HR - (SBPML_P16_QT - 1 - sat);
    return sbpml_p16_pack(r_out, sbpml_p16_is_neg_half(t) ? SBPML_P16_HT : 0);
}
static inline uint16_t sbpml_p16_softcap(uint16_t w, int32_t cap_r) {
    if (sbpml_p16_is_sentinel(w)) return w;
    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);
    int32_t sat = sbpml_clamp(sbpml_ashr(r, 2), 0, SBPML_P16_QT - 1);
    int32_t cap = sbpml_clamp(cap_r, 66, SBPML_P16_RTOP);
    int32_t r_out = cap - (SBPML_P16_QT - 1 - sat);
    return sbpml_p16_pack(r_out, sbpml_p16_is_neg_half(t) ? SBPML_P16_HT : 0);
}
static inline uint16_t sbpml_p16_sigmoid(uint16_t w) {
    if (sbpml_p16_is_sentinel(w)) return (sbpml_p16_rho(w) == 0) ? sbpml_p16_pack(SBPML_P16_HR - 32, 0) : w;
    int32_t r = sbpml_p16_rho(w), t = sbpml_p16_theta(w);
    int32_t sat = sbpml_clamp(sbpml_ashr(r, 3), 0, 31);
    int32_t r_out = sbpml_p16_is_neg_half(t) ? ((SBPML_P16_HR - 32) - sat) : ((SBPML_P16_HR - 32) + sat);
    return sbpml_p16_pack(r_out, 0);
}
static inline sbpml_rebased_t sbpml_p16_silu(uint16_t w) {
    return sbpml_p16_mul_rebased(w, sbpml_p16_sigmoid(w));
}
static inline sbpml_rebased_t sbpml_p16_swiglu(uint16_t gate, uint16_t up) {
    sbpml_rebased_t sg = sbpml_p16_silu(gate);
    sbpml_rebased_t y = sbpml_p16_mul_rebased((uint16_t)sg.w, up);
    sbpml_rebased_t out = { y.w, sg.db + y.db };
    return out;
}
static inline sbpml_rebased_t sbpml_p16_gelu(uint16_t w) {
    uint16_t ws = sbpml_p16_is_sentinel(w) ? w
        : sbpml_p16_pack(sbpml_clamp(sbpml_p16_rho(w) + 16, 2, SBPML_P16_RTOP), sbpml_p16_theta(w));
    return sbpml_p16_mul_rebased(w, sbpml_p16_sigmoid(ws));
}
static inline sbpml_rebased_t sbpml_p16_geglu(uint16_t gate, uint16_t up) {
    sbpml_rebased_t gg = sbpml_p16_gelu(gate);
    sbpml_rebased_t y = sbpml_p16_mul_rebased((uint16_t)gg.w, up);
    sbpml_rebased_t out = { y.w, gg.db + y.db };
    return out;
}
static inline uint16_t sbpml_p16_relu(uint16_t w) {
    if (sbpml_p16_is_sentinel(w)) return (sbpml_p16_rho(w) == 1) ? 0u : w;
    return sbpml_p16_is_neg_half(sbpml_p16_theta(w)) ? 0u : w;
}

/* 7. SBPML_AttnLayers (Hermitian Polar16, GRU, SSM, MoE, PLE) */
static inline sbpml_rebased_t sbpml_p16_hermitian_prod(uint16_t q, uint16_t k) {
    return sbpml_p16_mul_rebased(q, sbpml_p16_conj(k));
}
static inline sbpml_rebased_t sbpml_gru_polar16_blend(uint8_t h, uint8_t h_tilde, uint16_t z, int32_t k) {
    uint16_t hp = sbpml_s8_to_p16(h), htp = sbpml_s8_to_p16(h_tilde);
    uint16_t diff = sbpml_p16_layernorm_center(htp, hp);
    sbpml_rebased_t gd = sbpml_p16_mul_rebased(z, diff);
    return sbpml_s8_sadd_hs(h, sbpml_p16_to_s8((uint16_t)gd.w), k);
}
static inline sbpml_rebased_t sbpml_ssm_polar16_step(uint16_t st, int32_t omega, int32_t decay_rho) {
    return sbpml_p16_mul_rebased(sbpml_p16_turn(st, omega), sbpml_p16_pack(decay_rho, 0));
}
static inline int32_t sbpml_moe_row_idx(int32_t e, int32_t r, int32_t lg) { return sbpml_shl(e, lg) | r; }
static inline int32_t sbpml_moe_row_expert(int32_t idx, int32_t lg) { return sbpml_ashr(idx, lg); }
static inline int32_t sbpml_moe_row_local(int32_t idx, int32_t lg) { return idx & (sbpml_shl(1, lg) - 1); }
static inline sbpml_rebased_t sbpml_ple_inject_s8(uint8_t x, uint8_t emb, uint16_t gate, int32_t k) {
    sbpml_rebased_t g = sbpml_p16_mul_rebased(sbpml_s8_to_p16(emb), sbpml_p16_sigmoid(gate));
    return sbpml_s8_sadd_hs(x, sbpml_p16_to_s8((uint16_t)g.w), k);
}

/* 8. SBPML_Train (Unified Geometric SBP8 SGD, Momentum, AdamW) */
static inline uint8_t sbpml_s8_geo_lr_shift(uint8_t g, int32_t lr_sh) {
    if (sbpml_s8_is_sentinel((int32_t)g)) return 0u;
    int32_t raw = sbpml_s8_abs((int32_t)g) - sbpml_shl(lr_sh, 3);
    if (raw < SBPML_S8_HALF) return 0u;
    int32_t m = sbpml_clamp(raw, SBPML_S8_HALF, SBPML_S8_TOP);
    return (uint8_t)(sbpml_s8_is_pos((int32_t)g) ? m : sbpml_s8_neg(m));
}
static inline sbpml_rebased_t sbpml_s8_sgd_step(uint8_t w, uint8_t g, int32_t lr_sh, int32_t k) {
    uint8_t step = sbpml_s8_geo_lr_shift(g, lr_sh);
    if (step == 0u) { sbpml_rebased_t o = { (int32_t)w, 0 }; return o; }
    return sbpml_s8_sadd_hs(w, (uint8_t)sbpml_s8_neg((int32_t)step), k);
}
typedef struct { uint8_t w; uint8_t v; int32_t db; } sbpml_mom_out_t;
static inline sbpml_mom_out_t sbpml_s8_mom_step(uint8_t w, uint8_t v, uint8_t g, int32_t beta_sh, int32_t lr_sh, int32_t k) {
    uint8_t v_dec = sbpml_s8_geo_lr_shift(v, beta_sh);
    sbpml_rebased_t vn = sbpml_s8_sadd_hs(v_dec, g, k);
    uint8_t step = sbpml_s8_geo_lr_shift((uint8_t)vn.w, lr_sh);
    sbpml_rebased_t wn = (step == 0u) ? (sbpml_rebased_t){ (int32_t)w, 0 }
                                      : sbpml_s8_sadd_hs(w, (uint8_t)sbpml_s8_neg((int32_t)step), k);
    sbpml_mom_out_t out = { (uint8_t)wn.w, (uint8_t)vn.w, wn.db };
    return out;
}
typedef struct { uint8_t w; uint8_t m; uint8_t v; int32_t db; } sbpml_adamw_out_t;
static inline sbpml_adamw_out_t sbpml_s8_adamw_step(uint8_t w, uint8_t m, uint8_t v, uint8_t g, int32_t wd_sh, int32_t lr_sh, int32_t k) {
    sbpml_rebased_t mn = sbpml_s8_sadd_hs(sbpml_s8_geo_lr_shift(m, 1), g, k);
    sbpml_rebased_t g2 = sbpml_s8_geo_mul_rebased(g, g);
    sbpml_rebased_t vn = sbpml_s8_sadd_hs(sbpml_s8_geo_lr_shift(v, 1), (uint8_t)g2.w, k);
    int32_t denom = (vn.w == 0 || sbpml_s8_is_sentinel(vn.w)) ? SBPML_S8_ONE
                    : sbpml_s8_geo_halve_k(sbpml_s8_abs(vn.w), 1);
    uint8_t ratio = 0u;
    if (mn.w != 0 && !sbpml_s8_is_sentinel(mn.w)) {
        sbpml_rebased_t rm = sbpml_s8_rebase_geo(sbp_tr_msub(SBPML_S8_I, SBPML_S8_L, sbpml_s8_abs(mn.w), denom), 0);
        ratio = (uint8_t)(sbpml_s8_is_pos(mn.w) ? rm.w : sbpml_s8_neg(rm.w));
    }
    uint8_t wd = sbpml_s8_geo_lr_shift(w, wd_sh);
    sbpml_rebased_t wdec = (wd == 0u) ? (sbpml_rebased_t){ (int32_t)w, 0 }
                                      : sbpml_s8_sadd_hs(w, (uint8_t)sbpml_s8_neg((int32_t)wd), k);
    uint8_t step = sbpml_s8_geo_lr_shift(ratio, lr_sh);
    sbpml_rebased_t wn = (step == 0u) ? (sbpml_rebased_t){ wdec.w, 0 }
                                      : sbpml_s8_sadd_hs((uint8_t)wdec.w, (uint8_t)sbpml_s8_neg((int32_t)step), k);
    sbpml_adamw_out_t out = { (uint8_t)wn.w, (uint8_t)mn.w, (uint8_t)vn.w, wdec.db + wn.db };
    return out;
}

/* 9. Live Coq-Extracted OCaml Golden Oracle Verification (Bit-Exact Parity) */
static inline int sbpml_verify_coq_oracle(void) {
    if (sbpml_s4_to_s8(0u) != 0u) return -1;
    if (sbpml_s4_to_s8(1u) != 1u) return -1;
    if (sbpml_s4_to_s8(2u) != 55u) return -1;
    if (sbpml_s4_to_s8(5u) != 79u) return -1;
    if (sbpml_s4_to_s8(7u) != 95u) return -1;
    if (sbpml_s4_to_s8(8u) != 160u) return -1;
    if (sbpml_s4_to_s8(10u) != 176u) return -1;
    if (sbpml_s4_to_s8(12u) != 192u) return -1;
    if (sbpml_s4_to_s8(13u) != 200u) return -1;
    if (sbpml_s4_to_s8(14u) != 254u) return -1;
    if (sbpml_s4_to_s8(15u) != 255u) return -1;
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(192u, 192u); if (r.w != 192 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(192u, 192u, 1); if (r.w != 192 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(192, 1, 192, -1, 1); if (r.w != 128 || r.db != 1) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(200u, 184u); if (r.w != 192 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(200u, 184u, 1); if (r.w != 192 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(200, 1, 184, -1, 1); if (r.w != 160 || r.db != 0) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(210u, 220u); if (r.w != 238 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(210u, 220u, 1); if (r.w != 238 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(210, 1, 220, -1, 1); if (r.w != 174 || r.db != 1) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(50u, 205u); if (r.w != 37 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(50u, 205u, 1); if (r.w != 0 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(50, 1, 205, -1, 1); if (r.w != 31 || r.db != 2) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(240u, 240u); if (r.w != 224 || r.db != 2) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(240u, 240u, 1); if (r.w != 224 || r.db != 2) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(240, 1, 240, -1, 1); if (r.w != 224 || r.db != 1) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(135u, 140u); if (r.w != 147 || r.db != -2) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(135u, 140u, 1); if (r.w != 146 || r.db != -2) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(135, 1, 140, -1, 1); if (r.w != 146 || r.db != -3) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(60u, 60u); if (r.w != 198 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(60u, 60u, 1); if (r.w != 59 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(60, 1, 60, -1, 1); if (r.w != 123 || r.db != 1) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(0u, 200u); if (r.w != 0 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(0u, 200u, 1); if (r.w != 200 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(0, 1, 200, -1, 1); if (r.w != 200 || r.db != -1) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(200u, 0u); if (r.w != 0 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(200u, 0u, 1); if (r.w != 200 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(200, 1, 0, -1, 1); if (r.w != 200 || r.db != 1) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(255u, 192u); if (r.w != 255 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(255u, 192u, 1); if (r.w != 255 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(255, 1, 192, -1, 1); if (r.w != 255 || r.db != 0) return -4; }
    { sbpml_rebased_t r = sbpml_s8_geo_mul_rebased(192u, 63u); if (r.w != 63 || r.db != 0) return -2; }
    { sbpml_rebased_t r = sbpml_s8_sadd_hs(192u, 63u, 1); if (r.w != 0 || r.db != 0) return -3; }
    { sbpml_rebased_t r = sbpml_s8_acc_step(192, 1, 63, -1, 1); if (r.w != 224 || r.db != 2) return -4; }
    if (sbpml_p16_tanh(32768u) != 24832u) return -5;
    if (sbpml_p16_softcap(32768u, 160) != 33024u) return -6;
    if (sbpml_p16_sigmoid(32768u) != 28672u) return -7;
    { sbpml_rebased_t r = sbpml_p16_silu(32768u); if (r.w != 28672 || r.db != 0) return -8; }
    { sbpml_rebased_t r = sbpml_p16_gelu(32768u); if (r.w != 29184 || r.db != 0) return -9; }
    if (sbpml_p16_relu(32768u) != 32768u) return -10;
    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(32768u, 1); if (q.rho != 8 || q.theta != 0 || q.beta != 1 || sbpml_p8_rcyl_to_p16(q) != 49152u) return -11; }
    if (sbpml_p16_tanh(46080u) != 28160u) return -5;
    if (sbpml_p16_softcap(46080u, 160) != 36352u) return -6;
    if (sbpml_p16_sigmoid(46080u) != 30208u) return -7;
    { sbpml_rebased_t r = sbpml_p16_silu(46080u); if (r.w != 43520 || r.db != 0) return -8; }
    { sbpml_rebased_t r = sbpml_p16_gelu(46080u); if (r.w != 44032 || r.db != 0) return -9; }
    if (sbpml_p16_relu(46080u) != 46080u) return -10;
    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(46080u, 1); if (q.rho != 11 || q.theta != 0 || q.beta != 1 || sbpml_p8_rcyl_to_p16(q) != 61440u) return -11; }
    if (sbpml_p16_tanh(46208u) != 28288u) return -5;
    if (sbpml_p16_softcap(46208u, 160) != 36480u) return -6;
    if (sbpml_p16_sigmoid(46208u) != 18944u) return -7;
    { sbpml_rebased_t r = sbpml_p16_silu(46208u); if (r.w != 32384 || r.db != 0) return -8; }
    { sbpml_rebased_t r = sbpml_p16_gelu(46208u); if (r.w != 31872 || r.db != 0) return -9; }
    if (sbpml_p16_relu(46208u) != 0u) return -10;
    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(46208u, 1); if (q.rho != 11 || q.theta != 8 || q.beta != 1 || sbpml_p8_rcyl_to_p16(q) != 61568u) return -11; }
    if (sbpml_p16_tanh(23072u) != 22272u) return -5;
    if (sbpml_p16_softcap(23072u, 160) != 30464u) return -6;
    if (sbpml_p16_sigmoid(23072u) != 27392u) return -7;
    { sbpml_rebased_t r = sbpml_p16_silu(23072u); if (r.w != 17696 || r.db != 0) return -8; }
    { sbpml_rebased_t r = sbpml_p16_gelu(23072u); if (r.w != 18208 || r.db != 0) return -9; }
    if (sbpml_p16_relu(23072u) != 23072u) return -10;
    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(23072u, 1); if (q.rho != 5 || q.theta != 2 || q.beta != 1 || sbpml_p8_rcyl_to_p16(q) != 36896u) return -11; }
    if (sbpml_p16_tanh(61640u) != 32000u) return -5;
    if (sbpml_p16_softcap(61640u, 160) != 40192u) return -6;
    if (sbpml_p16_sigmoid(61640u) != 32256u) return -7;
    { sbpml_rebased_t r = sbpml_p16_silu(61640u); if (r.w != 61128 || r.db != 0) return -8; }
    { sbpml_rebased_t r = sbpml_p16_gelu(61640u); if (r.w != 61384 || r.db != 0) return -9; }
    if (sbpml_p16_relu(61640u) != 61640u) return -10;
    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(61640u, 1); if (q.rho != 11 || q.theta != 12 || q.beta != 2 || sbpml_p8_rcyl_to_p16(q) != 61632u) return -11; }
    if (sbpml_p16_tanh(0u) != 0u) return -5;
    if (sbpml_p16_softcap(0u, 160) != 0u) return -6;
    if (sbpml_p16_sigmoid(0u) != 24576u) return -7;
    { sbpml_rebased_t r = sbpml_p16_silu(0u); if (r.w != 0 || r.db != 0) return -8; }
    { sbpml_rebased_t r = sbpml_p16_gelu(0u); if (r.w != 0 || r.db != 0) return -9; }
    if (sbpml_p16_relu(0u) != 0u) return -10;
    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(0u, 1); if (q.rho != 0 || q.theta != 0 || q.beta != 1 || sbpml_p8_rcyl_to_p16(q) != 0u) return -11; }
    if (sbpml_p16_tanh(65280u) != 65280u) return -5;
    if (sbpml_p16_softcap(65280u, 160) != 65280u) return -6;
    if (sbpml_p16_sigmoid(65280u) != 65280u) return -7;
    { sbpml_rebased_t r = sbpml_p16_silu(65280u); if (r.w != 48640 || r.db != 3) return -8; }
    { sbpml_rebased_t r = sbpml_p16_gelu(65280u); if (r.w != 48640 || r.db != 3) return -9; }
    if (sbpml_p16_relu(65280u) != 65280u) return -10;
    { sbpml_p8_rcyl_t q = sbpml_p16_to_p8_rcyl(65280u, 1); if (q.rho != 15 || q.theta != 0 || q.beta != 1 || sbpml_p8_rcyl_to_p16(q) != 65280u) return -11; }
    { sbpml_rebased_t r = sbpml_s8_sgd_step(200u, 180u, 2, 1); if (r.w != 228 || r.db != 0) return -12; }
    { sbpml_mom_out_t r = sbpml_s8_mom_step(200u, 160u, 180u, 1, 2, 1); if (r.w != 200u || r.v != 140u || r.db != 0) return -13; }
    { sbpml_adamw_out_t r = sbpml_s8_adamw_step(200u, 160u, 170u, 180u, 3, 2, 1); if (r.w != 225u || r.m != 140u || r.v != 138u || r.db != 1) return -14; }
    { sbpml_rebased_t r = sbpml_gru_polar16_blend(190u, 210u, 30720u, 1); if (r.w != 202 || r.db != 0) return -15; }
    { sbpml_rebased_t r = sbpml_ssm_polar16_step(38440u, 17, 124); if (r.w != 37433 || r.db != 0) return -16; }
    { sbpml_rebased_t r = sbpml_ple_inject_s8(195u, 205u, 35840u, 1); if (r.w != 192 || r.db != 0) return -17; }
    return 0;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_ML_EXTRACTED_H */
