/*
 * sbp_fused_act.h — Standalone fused GLU / Add+RMSNorm / Add+RMSNorm+SiLU (SBP16)
 * Pure 32-bit integer, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_FUSED_ACT_H
#define SBP_FUSED_ACT_H

#include <stdint.h>
#include "sbp_ml.h"

#ifdef __cplusplus
extern "C" {
#endif

static inline void sbp_fused_add_rmsnorm_sbp16(const uint16_t *a,
                                               const uint16_t *b,
                                               const uint16_t *w,
                                               uint16_t *out,
                                               uint32_t n,
                                               uint16_t eps,
                                               int32_t *beta) {
    if (n == 0u) return;
    uint16_t sum_sq = (uint16_t)SBP_ML_SBP16_MSB;
    for (uint32_t i = 0u; i < n; i++) {
        uint16_t s = sbp_ml_sbp16_add(a[i], b[i], beta);
        out[i] = s;
        uint16_t sq = sbp_ml_sbp16_mul(s, s, beta);
        sum_sq = sbp_ml_sbp16_add(sum_sq, sq, beta);
    }
    uint16_t inv_n = sbp_ml_sbp16_div((uint16_t)SBP_ML_SBP16_ONE,
                                      (uint16_t)(SBP_ML_SBP16_ONE + (n & 0x0FFFu)), beta);
    uint16_t mean_sq = sbp_ml_sbp16_add(sbp_ml_sbp16_mul(sum_sq, inv_n, beta), eps, beta);
    uint16_t inv_rms = sbp_ml_sbp16_div((uint16_t)SBP_ML_SBP16_ONE, sbp_ml_sbp16_sqrt(mean_sq), beta);
    for (uint32_t i = 0u; i < n; i++) {
        uint16_t nrm = sbp_ml_sbp16_mul(out[i], inv_rms, beta);
        out[i] = w ? sbp_ml_sbp16_mul(nrm, w[i], beta) : nrm;
    }
}

static inline void sbp_fused_add_rms_silu_sbp16(const uint16_t *a,
                                                const uint16_t *b,
                                                const uint16_t *w,
                                                uint16_t *out,
                                                uint32_t n,
                                                uint16_t eps,
                                                int32_t *beta) {
    sbp_fused_add_rmsnorm_sbp16(a, b, w, out, n, eps, beta);
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_ml_silu_sbp16(out[i], beta);
}

static inline void sbp_fused_glu_sbp16(const uint16_t *gate,
                                       const uint16_t *up,
                                       uint16_t *out,
                                       uint32_t n,
                                       int32_t *beta) {
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_ml_swiglu_sbp16(up[i], gate[i], beta);
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_FUSED_ACT_H */
