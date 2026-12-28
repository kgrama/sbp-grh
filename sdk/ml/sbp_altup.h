/*
 * sbp_altup.h — Standalone AltUp multi-stream indexing, Laurel & PLE helpers
 * Extracted from PTLF (logllama/docs/ptlf-spec/ptlf_altup_ple.v) — pure 32-bit int.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ALTUP_H
#define SBP_ALTUP_H

#include <stdint.h>
#include "sbp_ml.h"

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

/* AltUp predict/correct stream update using SBP16 offset/log ops */
static inline void sbp_altup_combine_sbp16(const uint16_t *streams, const uint16_t *coefs,
                                           uint16_t *out, int32_t n_altup, int32_t n_embd,
                                           int32_t *beta) {
    for (int32_t c = 0; c < n_embd; c++) {
        uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
        for (int32_t s = 0; s < n_altup; s++) {
            uint16_t term = sbp_ml_sbp16_mul(coefs[s], streams[s * n_embd + c], beta);
            acc = sbp_ml_sbp16_add(acc, term, beta);
        }
        out[c] = acc;
    }
}

/* PLE (Per-Layer Embedding) gated residual add in SBP16 */
static inline void sbp_ple_apply_sbp16(uint16_t *h, const uint16_t *ple, uint16_t gate,
                                       int32_t n_embd, int32_t *beta) {
    for (int32_t i = 0; i < n_embd; i++) {
        uint16_t term = sbp_ml_sbp16_mul(gate, ple[i], beta);
        h[i] = sbp_ml_sbp16_add(h[i], term, beta);
    }
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_ALTUP_H */
