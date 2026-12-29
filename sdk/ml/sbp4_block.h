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

#if defined(__AVX2__)
#include <immintrin.h>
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
    const __m256i v_zero = _mm256_setzero_si256();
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
    (void)v_zero;
    int32_t tmp[8], sum = 0;
    _mm256_storeu_si256((__m256i *)(void *)tmp, s32);
    for (int t = 0; t < 8; ++t) sum += tmp[t];
    return sum;
#else
    int32_t sum = 0;
    for (uint32_t i = 0u; i < SBP4_QK; ++i) {
        uint8_t wa = sbp4_get(a, i), wb = sbp4_get(b, i);
        uint8_t sa = (uint8_t)(wa < SBP4_MSB), sb = (uint8_t)(wb < SBP4_MSB);
        int32_t da = (int32_t)(sa ? (SBP4_MASK - wa) : wa) - (int32_t)SBP4_ONE;
        int32_t db = (int32_t)(sb ? (SBP4_MASK - wb) : wb) - (int32_t)SBP4_ONE;
        sum += (sa ^ sb) ? -(da + db) : (da + db);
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

/* Polar4 (2:2) exact block turn (32 elements in 16 bytes, wrap-free mod 4) */
static inline void polar4_turn_block(const sbp4_blk32_t *in, uint8_t dth, sbp4_blk32_t *out) {
    uint8_t dt = (uint8_t)(dth & 0x03u);
    out->s = in->s;
    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
        uint8_t b = in->qs[i];
        uint8_t lo = (uint8_t)((b & 0x0Cu) | ((b + dt) & 0x03u));
        uint8_t hi = (uint8_t)((b & 0xC0u) | ((((b >> 4) + dt) & 0x03u) << 4));
        out->qs[i] = (uint8_t)(hi | lo);
    }
}

#ifdef __cplusplus
}
#endif

#endif /* SBP4_BLOCK_H */
