/*
 * sbp_altup.h — Standalone AltUp multi-stream indexing, Laurel & PLE helpers (pure 32-bit int)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ALTUP_H
#define SBP_ALTUP_H

#include <stdint.h>
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

/* 3D AltUp layout [n_embd, n_tokens, n_altup] bijection */
static inline int32_t sbp_altup_idx(int32_t n_embd, int32_t n_tokens, int32_t s, int32_t t, int32_t c) {
    return (s * n_tokens + t) * n_embd + c;
}
static inline int32_t sbp_altup_inv_s(int32_t n_embd, int32_t n_tokens, int32_t idx) {
    return idx / (n_tokens * n_embd);
}
static inline int32_t sbp_altup_inv_t(int32_t n_embd, int32_t n_tokens, int32_t idx) {
    return (idx / n_embd) % n_tokens;
}
static inline int32_t sbp_altup_inv_c(int32_t n_embd, int32_t idx) {
    return idx % n_embd;
}

#if defined(__AVX2__)
/* Exact 8-lane SBP16 dense_mac fast path (0-LSB identical when finite & no rebase).
 * Returns 1 and writes *out_acc if all 8 lanes succeeded without sentinel/rebase;
 * returns 0 otherwise so the caller falls back to scalar sbp_ai_dense_mac. */
static inline int sbp_altup_dense_mac8_avx2(__m256i vacc, __m256i vw, __m256i vx,
                                            __m256i *out_acc) {
    const __m256i v_lo   = _mm256_set1_epi32(2);
    const __m256i v_msb  = _mm256_set1_epi32(0x8000);
    const __m256i v_one  = _mm256_set1_epi32(0xC000);
    const __m256i v_gap  = _mm256_set1_epi32(0x4000);
    const __m256i v_mask = _mm256_set1_epi32(0xFFFF);
    const __m256i v_top  = _mm256_set1_epi32(0xFFFD);
    const __m256i v_m1   = _mm256_set1_epi32(0xFFFE); /* 2*msb - 2 for > check (>= 0xFFFF) */

    __m256i bad = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vacc), _mm256_cmpgt_epi32(vacc, v_top)),
        _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vw), _mm256_cmpgt_epi32(vw, v_top)),
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vx), _mm256_cmpgt_epi32(vx, v_top))));
    if (!_mm256_testz_si256(bad, bad)) return 0;

    __m256i sa   = _mm256_cmpgt_epi32(v_msb, vw);
    __m256i sb   = _mm256_cmpgt_epi32(v_msb, vx);
    __m256i ma   = _mm256_blendv_epi8(vw, _mm256_sub_epi32(v_mask, vw), sa);
    __m256i mb   = _mm256_blendv_epi8(vx, _mm256_sub_epi32(v_mask, vx), sb);
    __m256i raw  = _mm256_sub_epi32(_mm256_add_epi32(ma, mb), v_one);
    __m256i badm = _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, raw),
                                   _mm256_cmpgt_epi32(raw, v_top));
    if (!_mm256_testz_si256(badm, badm)) return 0;

    __m256i off_mag  = _mm256_sub_epi32(raw, v_gap);
    __m256i neg_p    = _mm256_xor_si256(sa, sb);
    __m256i term_off = _mm256_blendv_epi8(off_mag, _mm256_sub_epi32(v_mask, off_mag), neg_p);
    __m256i r_add    = sbp_vadd_i32_avx2(v_msb, v_m1, vacc, term_off);
    __m256i bada     = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, r_add),
                                       _mm256_cmpgt_epi32(r_add, v_top));
    if (!_mm256_testz_si256(bada, bada)) return 0;

    *out_acc = r_add;
    return 1;
}
#endif

/* AltUp predict/correct stream update using verified P07B sbp_ai_dense_mac */
static inline void sbp_altup_combine_sbp16(const uint16_t *streams, const uint16_t *coefs,
                                           uint16_t *out, int32_t n_altup, int32_t n_embd,
                                           int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    int32_t c = 0;
#if defined(__AVX2__)
    for (; c + 8 <= n_embd; c += 8) {
        __m256i vacc = _mm256_set1_epi32((int32_t)f.msb);
        int32_t s = 0;
        for (; s < n_altup; s++) {
            __m256i vw = _mm256_set1_epi32((int32_t)coefs[s]);
            __m256i vx = _mm256_cvtepu16_epi32(
                _mm_loadu_si128((const __m128i *)(const void *)(streams + (size_t)s * (size_t)n_embd + (size_t)c)));
            __m256i vnext;
            if (!sbp_altup_dense_mac8_avx2(vacc, vw, vx, &vnext)) break;
            vacc = vnext;
        }
        __m128i v16 = _mm_packus_epi32(_mm256_castsi256_si128(vacc),
                                       _mm256_extracti128_si256(vacc, 1));
        _mm_storeu_si128((__m128i *)(void *)(out + c), v16);
        if (s < n_altup) {
            for (int32_t k = 0; k < 8; k++) {
                uint32_t acc = (uint32_t)out[c + k];
                for (int32_t ss = s; ss < n_altup; ss++) {
                    acc = sbp_ai_dense_mac(&f, acc, (uint32_t)coefs[ss],
                                           (uint32_t)streams[ss * n_embd + c + k], beta);
                }
                out[c + k] = (uint16_t)acc;
            }
        }
    }
#endif
    for (; c < n_embd; c++) {
        uint32_t acc = f.msb;
        for (int32_t s = 0; s < n_altup; s++) {
            acc = sbp_ai_dense_mac(&f, acc, (uint32_t)coefs[s],
                                   (uint32_t)streams[s * n_embd + c], beta);
        }
        out[c] = (uint16_t)acc;
    }
}

/* PLE (Per-Layer Embedding) gated residual add via verified P07B sbp_ai_dense_mac */
static inline void sbp_ple_apply_sbp16(uint16_t *h, const uint16_t *ple, uint16_t gate,
                                       int32_t n_embd, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    int32_t i = 0;
#if defined(__AVX2__)
    if (gate >= 2u && gate <= f.top) {
        __m256i vgate = _mm256_set1_epi32((int32_t)gate);
        for (; i + 8 <= n_embd; i += 8) {
            __m256i vh   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(h + i)));
            __m256i vple = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(ple + i)));
            __m256i vout;
            if (sbp_altup_dense_mac8_avx2(vh, vgate, vple, &vout)) {
                __m128i v16 = _mm_packus_epi32(_mm256_castsi256_si128(vout),
                                               _mm256_extracti128_si256(vout, 1));
                _mm_storeu_si128((__m128i *)(void *)(h + i), v16);
            } else {
                for (int32_t k = 0; k < 8; k++) {
                    h[i + k] = (uint16_t)sbp_ai_dense_mac(&f, (uint32_t)h[i + k], (uint32_t)gate,
                                                          (uint32_t)ple[i + k], beta);
                }
            }
        }
    }
#endif
    for (; i < n_embd; i++) {
        h[i] = (uint16_t)sbp_ai_dense_mac(&f, (uint32_t)h[i], (uint32_t)gate,
                                          (uint32_t)ple[i], beta);
    }
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_ALTUP_H */
