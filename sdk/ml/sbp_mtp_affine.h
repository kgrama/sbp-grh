/*
 * sbp_mtp_affine.h — Standalone affine calibration & ratio-gated MTP verify
 * Pure 32-bit integer (Q8 fixed-point map).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_MTP_AFFINE_H
#define SBP_MTP_AFFINE_H

#include <stdint.h>
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    int32_t a_q8;  /* slope in Q8 (default 256 = 1.0) */
    int32_t b_q8;  /* bias  in Q8 (default 0) */
    int32_t n_fit;
} sbp_mtp_affine_t;

static inline void sbp_mtp_affine_init(sbp_mtp_affine_t *m) {
    m->a_q8 = 256; m->b_q8 = 0; m->n_fit = 0;
}

static inline int32_t sbp_mtp_affine_apply(const sbp_mtp_affine_t *m, int32_t est) {
    return ((m->a_q8 * est) >> 8) + (m->b_q8 >> 8);
}

/* Pure SBP16 affine MTP correction via single rebase-aware adder (zero Q8 fixed-point!) */
static inline uint16_t sbp_mtp_affine_apply_sbp16(uint16_t a_geo, uint16_t b_off,
                                                  uint16_t est_off, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    int32_t est_geo = sbp_ai_off_to_geo(&f, (int32_t)est_off);
    uint32_t prod_geo = sbp_ai_geo_mul(&f, (uint32_t)a_geo, (uint32_t)est_geo, beta);
    int32_t prod_off = sbp_ai_geo_to_off(&f, (int32_t)prod_geo);
    return (uint16_t)sbp_ai_lin_add(&f, (uint32_t)prod_off, (uint32_t)b_off, beta);
}

/* Integer ratio-gated acceptance: accept if draft == argmax, or (argmax - draft) <= tol */
static inline int32_t sbp_mtp_accept_ratio_i32(int32_t draft_tok, int32_t argmax_tok,
                                               int32_t draft_score, int32_t argmax_score,
                                               int32_t max_gap) {
    if (draft_tok == argmax_tok) return 1;
    int32_t gap = argmax_score - draft_score;
    return (gap >= 0 && gap <= max_gap) ? 1 : 0;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_MTP_AFFINE_H */
