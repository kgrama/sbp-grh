/*
 * sbp_guardrail.h — Standalone argmax-margin & guardrail checks
 * Pure 32-bit integer, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_GUARDRAIL_H
#define SBP_GUARDRAIL_H

#include <stdint.h>
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    int32_t top1_idx;
    int32_t top2_idx;
    int32_t top1_val;
    int32_t top2_val;
    int32_t margin;
} sbp_argmax_margin_t;

static inline sbp_argmax_margin_t sbp_guardrail_margin_u16(const uint16_t *logits, uint32_t n) {
    sbp_argmax_margin_t r = { -1, -1, 0, 0, 0 };
    if (!logits || n == 0u) return r;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    int32_t i1 = -1, i2 = -1;
    int32_t v1 = 0, v2 = 0;
    uint32_t i = 0u;
#if defined(__AVX2__)
    /* AVX2 16-lane fast-skip top-2 scan: skips 16-elem blocks whose max valid word <= v2
     * in 4 instructions while preserving exact scalar tie-breaking & index order. */
    const __m256i v_lo = _mm256_set1_epi16(2);
    const __m256i v_hi = _mm256_set1_epi16((short)0xFFFDu);
    for (; i + 16u <= n; i += 16u) {
        __m256i v  = _mm256_loadu_si256((const __m256i *)(const void *)(logits + i));
        __m256i ok = _mm256_and_si256(_mm256_cmpeq_epi16(_mm256_max_epu16(v, v_lo), v),
                                      _mm256_cmpeq_epi16(_mm256_min_epu16(v, v_hi), v));
        __m256i vm = _mm256_and_si256(v, ok);
        __m128i m  = _mm_max_epu16(_mm256_castsi256_si128(vm), _mm256_extracti128_si256(vm, 1));
        m = _mm_max_epu16(m, _mm_srli_si128(m, 8));
        m = _mm_max_epu16(m, _mm_srli_si128(m, 4));
        m = _mm_max_epu16(m, _mm_srli_si128(m, 2));
        int32_t bmax = (int32_t)(uint16_t)_mm_cvtsi128_si32(m);
        if (bmax == 0 || (i2 >= 0 && bmax <= v2)) continue;
        for (uint32_t k = 0u; k < 16u; ++k) {
            uint32_t u = (uint32_t)logits[i + k];
            if (sbp_ai_is_sentinel(&f, u)) continue;
            int32_t val = (int32_t)u;
            if (i1 < 0 || val > v1) { v2 = v1; i2 = i1; v1 = val; i1 = (int32_t)(i + k); }
            else if (i2 < 0 || val > v2) { v2 = val; i2 = (int32_t)(i + k); }
        }
    }
#endif
    for (; i < n; i++) {
        uint32_t u = (uint32_t)logits[i];
        if (sbp_ai_is_sentinel(&f, u)) continue; /* never let NaN / +-INF / 0 win argmax */
        int32_t v = (int32_t)u;
        if (i1 < 0 || v > v1) { v2 = v1; i2 = i1; v1 = v; i1 = (int32_t)i; }
        else if (i2 < 0 || v > v2) { v2 = v; i2 = (int32_t)i; }
    }
    if (i1 < 0) return r;
    r.top1_idx = i1; r.top2_idx = i2;
    r.top1_val = v1; r.top2_val = (i2 >= 0) ? v2 : v1;
    r.margin   = v1 - r.top2_val;
    return r;
}

static inline int32_t sbp_guardrail_accept_margin(const sbp_argmax_margin_t *m, int32_t min_margin) {
    return (m && m->top1_idx >= 0 && m->margin >= min_margin) ? 1 : 0;
}

/* Rebase-aware margin check routing subtraction through P07B sbp_ai_lin_sub.
 * beta is updated in place if the margin subtraction triggers a rebase. */
static inline sbp_argmax_margin_t sbp_guardrail_margin_u16_rebase(const uint16_t *logits,
                                                                  uint32_t n,
                                                                  int32_t *beta) {
    sbp_argmax_margin_t r = sbp_guardrail_margin_u16(logits, n);
    if (r.top1_idx >= 0) {
        sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
        uint32_t diff_off = sbp_ai_lin_sub(&f, (uint32_t)r.top1_val, (uint32_t)r.top2_val, beta);
        r.margin = (int32_t)diff_off - (int32_t)f.msb;
    }
    return r;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_GUARDRAIL_H */
