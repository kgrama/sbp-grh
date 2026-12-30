/*
 * sbp_fused_act.h — Standalone fused GLU / Add+RMSNorm / Add+RMSNorm+SiLU (SBP16)
 * Pure 32-bit integer, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_FUSED_ACT_H
#define SBP_FUSED_ACT_H

#include <stdint.h>
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"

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
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t sum_sq = f.msb;
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t s = sbp_ai_lin_add(&f, (uint32_t)a[i], (uint32_t)b[i], beta);
        out[i] = (uint16_t)s;
        if (!sbp_ai_is_sentinel(&f, s) && s != f.msb) {
            uint32_t s_mag = (s < f.msb) ? (f.mask - s) : s;
            if (s_mag > f.top - f.gap) s_mag = f.top - f.gap;
            uint32_t s_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)s_mag);
            sum_sq = sbp_ai_dense_mac(&f, sum_sq, s_geo, s_geo, beta);
        }
    }
    /* Explicit off->geo switch before halving sqrt & scaling */
    int32_t mean_disp = ((int32_t)sum_sq - (int32_t)f.msb) / (int32_t)n;
    uint32_t mean_off = sbp_ai_lin_add(&f, (uint32_t)((int32_t)f.msb + mean_disp), (uint32_t)eps, beta);
    uint32_t mean_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)mean_off);
    uint32_t rms_geo  = sbp_ai_geo_sqrt(&f, mean_geo);
    uint32_t inv_rms  = sbp_ai_geo_div(&f, f.one, rms_geo, beta);
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t gamma = w ? (uint32_t)w[i] : f.one;
        uint32_t scale_geo = sbp_ai_geo_mul(&f, inv_rms, gamma, beta);
        out[i] = (uint16_t)sbp_k_scale_signed_geo(&f, (uint32_t)out[i], scale_geo, beta);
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
