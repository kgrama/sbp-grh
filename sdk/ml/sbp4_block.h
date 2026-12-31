/*
 * sbp4_block.h — Sub-byte SBP4 & Polar4 (2:2) Block Format (4.5 bpe)
 *
 * Unlike SBP8/Polar8 (which already have full 8-bit dynamic range and need NO
 * per-block scale), sub-byte 4-bit words genuinely benefit from a shared
 * superblock offset s (arbitrary base step Q > 0, zero float scale):
 *   - 32 elements packed into 16 bytes (2 nibbles/byte) + 1 int16_t offset s
 *   - Total = 18 bytes / 32 elements = 4.5 bits/element (1.89x smaller than Q8_0,
 *     3.56x smaller than FP16, 7.11x smaller than FP32).
 *
 * Formats:
 *   - SBP4:   MSB=0x8, ONE=0xC, MASK=0xF (structural sign XOR, add around ONE)
 *   - Polar4: (rho:2 | theta:2), R_MID=2, theta mod 4 (exact 0/90/180/270 deg)
 *
 * Zero float, zero double, zero libm, zero multiply inside the hot loop.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP4_BLOCK_H
#define SBP4_BLOCK_H

#include <stddef.h>
#include <stdint.h>
#include "sbp_ai_kernel.h"

#if defined(__AVX2__)
#include <immintrin.h>
#elif defined(__wasm_simd128__)
#include <wasm_simd128.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define SBP4_QK       32u
#define SBP4_BYTES    16u
#define SBP4_MSB      0x08u
#define SBP4_ONE      0x0Cu
#define SBP4_MASK     0x0Fu
#define POLAR4_R_MID  2u
#define POLAR4_T_MASK 0x03u

/* Exact 18-byte block: 4.5 bits/element (verified via _Static_assert below) */
typedef struct {
    int16_t s;                 /* shared superblock offset (integer; arbitrary base Q > 0) */
    uint8_t qs[SBP4_BYTES];    /* 32 packed 4-bit SBP4 or Polar4 words (low nibble = even) */
} sbp4_blk32_t;

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
_Static_assert(sizeof(sbp4_blk32_t) == 18u, "sbp4_blk32_t must be exactly 18 bytes (4.5 bpe)");
#endif

/* Pack/unpack helpers (0..31 within a block) */
static inline void sbp4_set(sbp4_blk32_t *blk, uint32_t idx, uint8_t nib) {
    uint8_t b = blk->qs[idx >> 1];
    nib &= 0x0Fu;
    blk->qs[idx >> 1] = (idx & 1u) ? (uint8_t)((b & 0x0Fu) | (nib << 4))
                                   : (uint8_t)((b & 0xF0u) | nib);
}

static inline uint8_t sbp4_get(const sbp4_blk32_t *blk, uint32_t idx) {
    uint8_t b = blk->qs[idx >> 1];
    return (idx & 1u) ? (uint8_t)((b >> 4) & 0x0Fu) : (uint8_t)(b & 0x0Fu);
}

/* Polar4 (2:2) pack / rho / theta / exact 90-degree wrap-free turn */
static inline uint8_t polar4_pack(uint8_t rho, uint8_t th) {
    return (uint8_t)(((rho & 0x03u) << 2) | (th & 0x03u));
}
static inline uint8_t polar4_rho(uint8_t w)   { return (uint8_t)((w >> 2) & 0x03u); }
static inline uint8_t polar4_theta(uint8_t w) { return (uint8_t)(w & 0x03u); }
static inline uint8_t polar4_turn(uint8_t w, uint8_t dth) {
    return (uint8_t)((w & 0x0Cu) | ((w + dth) & 0x03u));
}
static inline uint8_t polar4_rot90(uint8_t w) { return polar4_turn(w, 1u); }

/* Rebase-aware adder bridge: exact SBP4 sign-folded delta (matches AVX2/WASM 0-LSB)
 * and Polar4 radial delta via sbp_uop_delta */
static inline int32_t sbp4_delta_uop(uint8_t a, uint8_t b) {
    uint8_t wa = (uint8_t)(a & 0x0Fu), wb = (uint8_t)(b & 0x0Fu);
    uint8_t sa = (uint8_t)(wa < SBP4_MSB), sb = (uint8_t)(wb < SBP4_MSB);
    int32_t da = (int32_t)(sa ? (SBP4_MASK - wa) : wa) - (int32_t)SBP4_ONE;
    int32_t db = (int32_t)(sb ? (SBP4_MASK - wb) : wb) - (int32_t)SBP4_ONE;
    return (sa ^ sb) ? -(da + db) : (da + db);
}
static inline int32_t polar4_delta_uop(uint8_t a, uint8_t b) {
    sbp_uop_cfg_t c = sbp_uop_polar4();
    return sbp_uop_delta(&c, (uint16_t)(a & 0x0Fu), (uint16_t)(b & 0x0Fu));
}

/* Result of a hoisted SBP4 block dot: local delta sum + combined superblock scale */
typedef struct {
    int32_t delta_sum; /* pure-add hot-loop delta sum across all blocks */
    int32_t scale_sum; /* hoisted integer sum of (s_a + s_b) */
} sbp4_dot_res_t;

/* Pure-SBP4 single-block dot product (ZERO multiply, ZERO float, ZERO rebase in loop).
 * AVX2 unpacks all 32 nibbles from 16 bytes in one register! */
static inline int32_t sbp4_dot_block_delta(const sbp4_blk32_t *a, const sbp4_blk32_t *b) {
#if defined(__AVX2__)
    const __m128i va16 = _mm_loadu_si128((const __m128i *)(const void *)a->qs);
    const __m128i vb16 = _mm_loadu_si128((const __m128i *)(const void *)b->qs);
    const __m128i lo_mask = _mm_set1_epi8(0x0F);
    /* Expand 16 bytes -> 32 nibbles in one 256-bit register (even in lo128, odd in hi128) */
    __m256i aw = _mm256_set_m128i(_mm_and_si128(_mm_srli_epi16(va16, 4), lo_mask),
                                  _mm_and_si128(va16, lo_mask));
    __m256i bw = _mm256_set_m128i(_mm_and_si128(_mm_srli_epi16(vb16, 4), lo_mask),
                                  _mm_and_si128(vb16, lo_mask));
    const __m256i v_msb  = _mm256_set1_epi8((char)SBP4_MSB);
    const __m256i v_one  = _mm256_set1_epi8((char)SBP4_ONE);
    const __m256i v_mask = _mm256_set1_epi8((char)SBP4_MASK);
    /* Structural sign mask: -1 if nibble < 8, 0 if nibble >= 8 */
    __m256i sa = _mm256_cmpgt_epi8(v_msb, aw);
    __m256i sb = _mm256_cmpgt_epi8(v_msb, bw);
    /* Reflect magnitude (0xF - nib) when negative, keep nib when positive */
    __m256i ma = _mm256_blendv_epi8(aw, _mm256_sub_epi8(v_mask, aw), sa);
    __m256i mb = _mm256_blendv_epi8(bw, _mm256_sub_epi8(v_mask, bw), sb);
    __m256i da = _mm256_sub_epi8(ma, v_one);
    __m256i db = _mm256_sub_epi8(mb, v_one);
    __m256i sm = _mm256_xor_si256(sa, sb);
    /* Sum in [-8, +6] fits comfortably in signed int8 (zero overflow!) */
    __m256i dp = _mm256_add_epi8(da, db);
    __m256i sd = _mm256_sub_epi8(_mm256_xor_si256(dp, sm), sm);
    /* Horizontal sum 32 signed int8 lanes -> int32 (exact, zero overflow) */
    __m256i lo = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(sd));
    __m256i hi = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(sd, 1));
    __m256i s16 = _mm256_add_epi16(lo, hi);
    __m256i ones = _mm256_set1_epi16(1);
    __m256i s32 = _mm256_madd_epi16(s16, ones);
    return sbp_hsum_i32(s32);
#elif defined(__wasm_simd128__)
    const v128_t va16 = wasm_v128_load(a->qs);
    const v128_t vb16 = wasm_v128_load(b->qs);
    const v128_t lo_m   = wasm_i8x16_splat(0x0F);
    const v128_t v_msb  = wasm_i8x16_splat((int8_t)SBP4_MSB);
    const v128_t v_one  = wasm_i8x16_splat((int8_t)SBP4_ONE);
    const v128_t v_mask = wasm_i8x16_splat((int8_t)SBP4_MASK);
    v128_t aw0 = wasm_v128_and(va16, lo_m);
    v128_t bw0 = wasm_v128_and(vb16, lo_m);
    v128_t aw1 = wasm_v128_and(wasm_u16x8_shr(va16, 4), lo_m);
    v128_t bw1 = wasm_v128_and(wasm_u16x8_shr(vb16, 4), lo_m);
    /* Even 16 nibbles */
    v128_t sa0 = wasm_i8x16_gt(v_msb, aw0);
    v128_t sb0 = wasm_i8x16_gt(v_msb, bw0);
    v128_t ma0 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, aw0), aw0, sa0);
    v128_t mb0 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, bw0), bw0, sb0);
    v128_t dp0 = wasm_i8x16_add(wasm_i8x16_sub(ma0, v_one), wasm_i8x16_sub(mb0, v_one));
    v128_t sm0 = wasm_v128_xor(sa0, sb0);
    v128_t sd0 = wasm_i8x16_sub(wasm_v128_xor(dp0, sm0), sm0);
    /* Odd 16 nibbles */
    v128_t sa1 = wasm_i8x16_gt(v_msb, aw1);
    v128_t sb1 = wasm_i8x16_gt(v_msb, bw1);
    v128_t ma1 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, aw1), aw1, sa1);
    v128_t mb1 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, bw1), bw1, sb1);
    v128_t dp1 = wasm_i8x16_add(wasm_i8x16_sub(ma1, v_one), wasm_i8x16_sub(mb1, v_one));
    v128_t sm1 = wasm_v128_xor(sa1, sb1);
    v128_t sd1 = wasm_i8x16_sub(wasm_v128_xor(dp1, sm1), sm1);
    /* Combine & horizontal widen sum: i8x16 -> i16x8 -> i32x4 -> i32 */
    v128_t s16 = wasm_i16x8_extadd_pairwise_i8x16(wasm_i8x16_add(sd0, sd1));
    v128_t s32 = wasm_i32x4_extadd_pairwise_i16x8(s16);
    return wasm_i32x4_extract_lane(s32, 0) + wasm_i32x4_extract_lane(s32, 1)
         + wasm_i32x4_extract_lane(s32, 2) + wasm_i32x4_extract_lane(s32, 3);
#else
    int32_t sum = 0;
    for (uint32_t i = 0u; i < SBP4_QK; ++i) {
        sum += sbp4_delta_uop(sbp4_get(a, i), sbp4_get(b, i));
    }
    return sum;
#endif
}

/* Multi-block SBP4 dot product (scale hoisted outside ALL blocks) */
static inline sbp4_dot_res_t sbp4_dot_blocks(const sbp4_blk32_t *A, const sbp4_blk32_t *B, size_t n_blocks) {
    sbp4_dot_res_t r = { 0, 0 };
    for (size_t i = 0u; i < n_blocks; ++i) {
        r.delta_sum += sbp4_dot_block_delta(&A[i], &B[i]);
        r.scale_sum += (int32_t)A[i].s + (int32_t)B[i].s;
    }
    return r;
}

/* P07L header field extractors (hdr_pack(base_id, s_off) = base_id * 4096 + s_off) */
static inline uint32_t p07l_hdr_base_id(int16_t hdr) {
    return ((uint32_t)(uint16_t)hdr >> 12) & 0x0Fu;
}
static inline uint32_t p07l_hdr_s_off(int16_t hdr) {
    return (uint32_t)(uint16_t)hdr & 0x0FFFu;
}

/* Direct packed P07L 18-byte sbp4_blk32_t linear dot product (zero 8-bit unpack).
 * Separates hdr_base_id (shift exponent) from hdr_s_off (scale offset). */
static inline sbp4_dot_res_t sbp4_dot_blocks_p07l(const sbp4_blk32_t *A, const sbp4_blk32_t *B, size_t n_blocks) {
    sbp4_dot_res_t r = { 0, 0 };
#if defined(__AVX2__)
    const __m128i m0f  = _mm_set1_epi8(0x0F);
    const __m128i v8_8 = _mm_set1_epi8(8);
#endif
    for (size_t b = 0u; b < n_blocks; ++b) {
        uint32_t ba = p07l_hdr_base_id(A[b].s);
        uint32_t bb = p07l_hdr_base_id(B[b].s);
        r.scale_sum += (int32_t)p07l_hdr_s_off(A[b].s) + (int32_t)p07l_hdr_s_off(B[b].s);
        int32_t bacc = 0;
#if defined(__AVX2__)
        __m128i va = _mm_loadu_si128((const __m128i *)(const void *)A[b].qs);
        __m128i vb = _mm_loadu_si128((const __m128i *)(const void *)B[b].qs);
        __m128i al = _mm_and_si128(va, m0f), ah = _mm_and_si128(_mm_srli_epi16(va, 4), m0f);
        __m128i bl = _mm_and_si128(vb, m0f), bh = _mm_and_si128(_mm_srli_epi16(vb, 4), m0f);
        __m128i dal = _mm_sub_epi8(_mm_sub_epi8(al, v8_8), _mm_cmpgt_epi8(v8_8, al));
        __m128i dah = _mm_sub_epi8(_mm_sub_epi8(ah, v8_8), _mm_cmpgt_epi8(v8_8, ah));
        __m128i dbl = _mm_sub_epi8(_mm_sub_epi8(bl, v8_8), _mm_cmpgt_epi8(v8_8, bl));
        __m128i dbh = _mm_sub_epi8(_mm_sub_epi8(bh, v8_8), _mm_cmpgt_epi8(v8_8, bh));
        __m256i p_lo = _mm256_madd_epi16(_mm256_cvtepi8_epi16(dal), _mm256_cvtepi8_epi16(dbl));
        __m256i p_hi = _mm256_madd_epi16(_mm256_cvtepi8_epi16(dah), _mm256_cvtepi8_epi16(dbh));
        bacc = sbp_hsum_i32(_mm256_add_epi32(p_lo, p_hi));
#else
        for (uint32_t i = 0u; i < SBP4_QK; ++i) {
            uint8_t wn = sbp4_get(&A[b], i);
            uint8_t zn = sbp4_get(&B[b], i);
            int ws = (wn >= SBP4_MSB) ? 0 : 1;
            int zs = (zn >= SBP4_MSB) ? 0 : 1;
            int32_t wm = ws ? (int32_t)(7u - wn) : (int32_t)(wn - SBP4_MSB);
            int32_t zm = zs ? (int32_t)(7u - zn) : (int32_t)(zn - SBP4_MSB);
            int32_t p = wm * zm;
            bacc += (ws ^ zs) ? -p : p;
        }
#endif
        uint32_t sh = ba + bb;
        r.delta_sum += (sh > 0u) ? (bacc << sh) : bacc;
    }
    return r;
}

/* Polar4 (2:2) exact block turn (32 elements in 16 bytes, wrap-free mod 4, 1x 128b SIMD op) */
static inline void polar4_turn_block(const sbp4_blk32_t *in, uint8_t dth, sbp4_blk32_t *out) {
    uint8_t dt = (uint8_t)(dth & 0x03u);
    uint8_t dt_pair = (uint8_t)(dt | (dt << 4));
    out->s = in->s;
#if defined(__AVX2__)
    __m128i v  = _mm_loadu_si128((const __m128i *)(const void *)in->qs);
    __m128i rm = _mm_set1_epi8((char)0xCCu);
    __m128i pm = _mm_set1_epi8((char)0x33u);
    __m128i vd = _mm_set1_epi8((char)dt_pair);
    __m128i o  = _mm_or_si128(_mm_and_si128(v, rm),
                              _mm_and_si128(_mm_add_epi8(_mm_and_si128(v, pm), vd), pm));
    _mm_storeu_si128((__m128i *)(void *)out->qs, o);
#elif defined(__wasm_simd128__)
    v128_t v  = wasm_v128_load(in->qs);
    v128_t rm = wasm_i8x16_splat((char)0xCCu);
    v128_t pm = wasm_i8x16_splat((char)0x33u);
    v128_t vd = wasm_i8x16_splat((char)dt_pair);
    wasm_v128_store(out->qs, wasm_v128_or(wasm_v128_and(v, rm),
                                          wasm_v128_and(wasm_i8x16_add(wasm_v128_and(v, pm), vd), pm)));
#else
    (void)dt_pair;
    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
        uint8_t b = in->qs[i];
        uint8_t lo = (uint8_t)((b & 0x0Cu) | ((b + dt) & 0x03u));
        uint8_t hi = (uint8_t)((b & 0xC0u) | ((((b >> 4) + dt) & 0x03u) << 4));
        out->qs[i] = (uint8_t)(hi | lo);
    }
#endif
}

/* ========================================================================= */
/* Rebaseable Polar4 (2:2) <-> Dual SBP4 Coordinate Split (mirror of P09AG)  */
/*   Polar4 is a complex number (rho:2 | theta:2) on L_rho x S^1_theta.      */
/*   SBP4 is a 1D real log number (MSB=0x8, ONE=0xC, TOP=0xD, MASK=0xF).     */
/*   Coordinate split (100% lossless on all 16 Polar4 words):                */
/*     rho_sbp4   = SBP4_ONE + (rho - POLAR4_R_MID)  in {10, 11, 12, 13}     */
/*     theta_sbp4 = SBP4_MSB + theta                 in { 8,  9, 10, 11}     */
/*   1 Polar4 blk32 (18 B, 4.5 bpe) <-> 2 SBP4 blk32 (rho + theta, 36 B).    */
/* ========================================================================= */

#define SBP4_TOP       0x0Du

typedef struct {
    uint8_t rho_sbp4;   /* SBP4 log-magnitude coordinate [10..13] (R_MID=2 -> ONE=12) */
    uint8_t theta_sbp4; /* SBP4 phase coordinate [8..11] (theta = theta_sbp4 & 3)     */
} sbp4_coords_t;

typedef struct {
    uint8_t word;  /* rebased Polar4 (2:2) nibble [0..15] */
    int32_t carry; /* floor((rho + drho) / 4) carried to block header */
} polar4_rebase_res_t;

static inline uint8_t polar4_clamp_rho(int32_t m) {
    if (m < 0) return 0u;
    if (m > 3) return 3u;
    return (uint8_t)m;
}

static inline uint8_t polar4_rot180(uint8_t w) { return polar4_turn(w, 2u); }

static inline uint8_t polar4_conj(uint8_t w) {
    uint8_t r = polar4_rho(w);
    uint8_t t = (uint8_t)((4u - polar4_theta(w)) & POLAR4_T_MASK);
    return polar4_pack(r, t);
}

/* Split 1 Polar4 complex word -> (rho_sbp4, theta_sbp4) (lossless on all 16 words) */
static inline sbp4_coords_t polar4_split_to_sbp4_coords(uint8_t w) {
    int32_t r = (int32_t)polar4_rho(w);
    uint8_t t = polar4_theta(w);
    sbp4_coords_t c;
    c.rho_sbp4   = (uint8_t)((int32_t)SBP4_ONE + (r - (int32_t)POLAR4_R_MID));
    c.theta_sbp4 = (uint8_t)(SBP4_MSB + t);
    return c;
}

/* Recombine (rho_sbp4, theta_sbp4) -> 1 Polar4 complex word */
static inline uint8_t sbp4_coords_to_polar4(uint8_t rho_sbp4, uint8_t theta_sbp4) {
    int32_t r_raw = ((int32_t)rho_sbp4 - (int32_t)SBP4_ONE) + (int32_t)POLAR4_R_MID;
    uint8_t r = polar4_clamp_rho(r_raw);
    uint8_t t = (uint8_t)(((int32_t)theta_sbp4 - (int32_t)SBP4_MSB) & (int32_t)POLAR4_T_MASK);
    return polar4_pack(r, t);
}

/* Exact radial rebase step: new_rho + 4 * carry == old_rho + drho (Euclidean div/mod) */
static inline polar4_rebase_res_t polar4_rebase_rho(uint8_t w, int32_t drho) {
    int32_t raw = (int32_t)polar4_rho(w) + drho;
    int32_t carry = raw >> 2; /* arithmetic right shift = floor(raw / 4) for 2's complement */
    uint8_t r_new = (uint8_t)(raw - carry * 4);
    polar4_rebase_res_t res = { polar4_pack(r_new, polar4_theta(w)), carry };
    return res;
}

/* P09L 16-bit header rebase offset shift (preserves 4-bit base_id, wraps 12-bit s_off) */
static inline int16_t p07l_hdr_pack(uint32_t base_id, uint32_t s_off) {
    return (int16_t)(((base_id & 0x0Fu) << 12) | (s_off & 0x0FFFu));
}

static inline int16_t p07l_hdr_shift_s(int16_t hdr, int32_t ds) {
    uint32_t bid = p07l_hdr_base_id(hdr);
    uint32_t s   = p07l_hdr_s_off(hdr);
    uint32_t s_new = (uint32_t)((int32_t)s + ds) & 0x0FFFu;
    return p07l_hdr_pack(bid, s_new);
}

/* Block-level fast switch: 1 Polar4 blk32 (18 B) -> 2 SBP4 blk32 (rho + theta, 36 B) */
static inline void polar4_blk_split_to_sbp4_coords(const sbp4_blk32_t *in,
                                                   sbp4_blk32_t *rho_out,
                                                   sbp4_blk32_t *theta_out) {
    rho_out->s = in->s;
    theta_out->s = in->s;
#if defined(__AVX2__)
    __m128i v    = _mm_loadu_si128((const __m128i *)(const void *)in->qs);
    __m128i m33  = _mm_set1_epi8((char)0x33u);
    __m128i v_aa = _mm_set1_epi8((char)0xAAu); /* (10 << 4) | 10 */
    __m128i v_88 = _mm_set1_epi8((char)0x88u); /* ( 8 << 4) |  8 */
    __m128i r_nib = _mm_add_epi8(v_aa, _mm_and_si128(_mm_srli_epi16(v, 2), m33));
    __m128i t_nib = _mm_add_epi8(v_88, _mm_and_si128(v, m33));
    _mm_storeu_si128((__m128i *)(void *)rho_out->qs, r_nib);
    _mm_storeu_si128((__m128i *)(void *)theta_out->qs, t_nib);
#elif defined(__wasm_simd128__)
    v128_t v    = wasm_v128_load(in->qs);
    v128_t m33  = wasm_i8x16_splat((char)0x33u);
    v128_t v_aa = wasm_i8x16_splat((char)0xAAu);
    v128_t v_88 = wasm_i8x16_splat((char)0x88u);
    wasm_v128_store(rho_out->qs,   wasm_i8x16_add(v_aa, wasm_v128_and(wasm_u16x8_shr(v, 2), m33)));
    wasm_v128_store(theta_out->qs, wasm_i8x16_add(v_88, wasm_v128_and(v, m33)));
#else
    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
        uint8_t b = in->qs[i];
        sbp4_coords_t c0 = polar4_split_to_sbp4_coords((uint8_t)(b & 0x0Fu));
        sbp4_coords_t c1 = polar4_split_to_sbp4_coords((uint8_t)(b >> 4));
        rho_out->qs[i]   = (uint8_t)((c1.rho_sbp4 << 4)   | c0.rho_sbp4);
        theta_out->qs[i] = (uint8_t)((c1.theta_sbp4 << 4) | c0.theta_sbp4);
    }
#endif
}

/* Block-level fast switch: 2 SBP4 blk32 (rho + theta) -> 1 Polar4 blk32 (18 B) */
static inline void sbp4_coords_blks_to_polar4(const sbp4_blk32_t *rho_in,
                                              const sbp4_blk32_t *theta_in,
                                              sbp4_blk32_t *out) {
    out->s = rho_in->s;
#if defined(__AVX2__)
    __m128i vr  = _mm_loadu_si128((const __m128i *)(const void *)rho_in->qs);
    __m128i vt  = _mm_loadu_si128((const __m128i *)(const void *)theta_in->qs);
    __m128i m0f = _mm_set1_epi8(0x0F);
    __m128i v10 = _mm_set1_epi8(10);
    __m128i v0  = _mm_setzero_si128();
    __m128i v3  = _mm_set1_epi8(3);
    __m128i rl  = _mm_min_epi8(_mm_max_epi8(_mm_sub_epi8(_mm_and_si128(vr, m0f), v10), v0), v3);
    __m128i rh  = _mm_min_epi8(_mm_max_epi8(_mm_sub_epi8(_mm_and_si128(_mm_srli_epi16(vr, 4), m0f), v10), v0), v3);
    __m128i r_pk = _mm_or_si128(_mm_slli_epi16(rl, 2), _mm_slli_epi16(rh, 6));
    __m128i t_pk = _mm_and_si128(vt, _mm_set1_epi8((char)0x33u));
    _mm_storeu_si128((__m128i *)(void *)out->qs, _mm_or_si128(r_pk, t_pk));
#elif defined(__wasm_simd128__)
    v128_t vr  = wasm_v128_load(rho_in->qs);
    v128_t vt  = wasm_v128_load(theta_in->qs);
    v128_t m0f = wasm_i8x16_splat(0x0F);
    v128_t v10 = wasm_i8x16_splat(10);
    v128_t v0  = wasm_i8x16_splat(0);
    v128_t v3  = wasm_i8x16_splat(3);
    v128_t rl  = wasm_i8x16_min(wasm_i8x16_max(wasm_i8x16_sub(wasm_v128_and(vr, m0f), v10), v0), v3);
    v128_t rh  = wasm_i8x16_min(wasm_i8x16_max(wasm_i8x16_sub(wasm_v128_and(wasm_u16x8_shr(vr, 4), m0f), v10), v0), v3);
    v128_t r_pk = wasm_v128_or(wasm_i16x8_shl(rl, 2), wasm_i16x8_shl(rh, 6));
    v128_t t_pk = wasm_v128_and(vt, wasm_i8x16_splat((char)0x33u));
    wasm_v128_store(out->qs, wasm_v128_or(r_pk, t_pk));
#else
    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
        uint8_t rb = rho_in->qs[i], tb = theta_in->qs[i];
        uint8_t w0 = sbp4_coords_to_polar4((uint8_t)(rb & 0x0Fu), (uint8_t)(tb & 0x0Fu));
        uint8_t w1 = sbp4_coords_to_polar4((uint8_t)(rb >> 4),    (uint8_t)(tb >> 4));
        out->qs[i] = (uint8_t)((w1 << 4) | w0);
    }
#endif
}

#ifdef __cplusplus
}
#endif

#endif /* SBP4_BLOCK_H */
