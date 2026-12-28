/*
 * sbp_moe.h — Standalone 3D MoE flat expert addressing & routing helpers
 * Extracted from PTLF (logllama/docs/ptlf-spec/ptlf_moe.v) — pure 32-bit int.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_MOE_H
#define SBP_MOE_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Flat row bijection for 3D expert stack [ne0, n_rows_per_exp, n_experts] */
static inline int32_t sbp_moe_row_idx(int32_t n_rows_per_exp, int32_t expert, int32_t row) {
    return expert * n_rows_per_exp + row;
}
static inline int32_t sbp_moe_row_expert(int32_t n_rows_per_exp, int32_t flat_row) {
    return flat_row / n_rows_per_exp;
}
static inline int32_t sbp_moe_row_local(int32_t n_rows_per_exp, int32_t flat_row) {
    return flat_row % n_rows_per_exp;
}

/* Verify group G stays entirely within one expert when n_rows_per_exp % G == 0 */
static inline int32_t sbp_moe_group_stays_in_expert(int32_t n_rows_per_exp, int32_t g_size) {
    return (g_size > 0 && n_rows_per_exp > 0 && (n_rows_per_exp % g_size) == 0) ? 1 : 0;
}

/* 2D per-expert bias flat index: [n_rows, n_experts] */
static inline int32_t sbp_moe_bias_idx(int32_t n_rows, int32_t expert, int32_t row) {
    return expert * n_rows + row;
}

/* Count routing assignments per expert from ids[n_tokens * k_top] */
static inline void sbp_moe_count_routes(const int32_t *ids, int32_t n_tokens,
                                        int32_t k_top, int32_t n_experts,
                                        int32_t *counts) {
    for (int32_t e = 0; e < n_experts; e++) counts[e] = 0;
    int32_t total = n_tokens * k_top;
    for (int32_t i = 0; i < total; i++) {
        int32_t e = ids[i];
        if (e >= 0 && e < n_experts) counts[e]++;
    }
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_MOE_H */
