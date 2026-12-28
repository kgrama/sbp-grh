/*
 * sbp_mtp_affine.h — Standalone affine calibration & ratio-gated MTP verify
 * Pure 32-bit integer (Q8 fixed-point map).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_MTP_AFFINE_H
#define SBP_MTP_AFFINE_H

#include <stdint.h>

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
