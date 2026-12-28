/*
 * sbp_guardrail.h — Standalone argmax-margin & guardrail checks
 * Pure 32-bit integer, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_GUARDRAIL_H
#define SBP_GUARDRAIL_H

#include <stdint.h>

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
    int32_t i1 = 0, i2 = -1;
    int32_t v1 = (int32_t)logits[0], v2 = -1;
    for (uint32_t i = 1u; i < n; i++) {
        int32_t v = (int32_t)logits[i];
        if (v > v1) { v2 = v1; i2 = i1; v1 = v; i1 = (int32_t)i; }
        else if (i2 < 0 || v > v2) { v2 = v; i2 = (int32_t)i; }
    }
    r.top1_idx = i1; r.top2_idx = i2;
    r.top1_val = v1; r.top2_val = (i2 >= 0) ? v2 : v1;
    r.margin   = v1 - r.top2_val;
    return r;
}

static inline int32_t sbp_guardrail_accept_margin(const sbp_argmax_margin_t *m, int32_t min_margin) {
    return (m && m->top1_idx >= 0 && m->margin >= min_margin) ? 1 : 0;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_GUARDRAIL_H */
