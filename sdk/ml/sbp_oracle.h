/*
 * sbp_oracle.h — Standalone 32-lane ternary-peel sign oracle (pure 32-bit int)
 * Zero external dependencies, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ORACLE_H
#define SBP_ORACLE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SBP_ORACLE_LANE_W          32u
#define SBP_ORACLE_THRESH_R        256
#define SBP_ORACLE_ROLE_ALTUP      2
#define SBP_ORACLE_ROLE_MOE        3
#define SBP_ORACLE_ROLE_HEAD       5
#define SBP_ORACLE_DEFAULT_REFRESH 1
#define SBP_ORACLE_DEFAULT_KFRAC_Q8 16

/* 12-byte 32-lane ternary-peel oracle block (3 bits/weight) */
typedef struct {
    uint32_t sign;
    uint32_t keep;
    int16_t  scale_r;
    uint8_t  c255;
    uint8_t  pad;
} sbp_oracle_blk_t;

typedef struct {
    sbp_oracle_blk_t *blks;
    int16_t          *row_scale_q12;
    size_t            n_rows;
    size_t            n_cols;
    size_t            nb; /* (n_cols + 31) / 32 */
    int32_t           role_id;
} sbp_oracle_tensor_t;

typedef struct {
    int32_t   refresh_period;
    int32_t   step_idx;
    size_t    k_budget;
    size_t    k_valid;
    int32_t   floor_score;
    uint32_t *cand_idx;
} sbp_oracle_cache_t;

/* Pure 32-bit oracle primitives */
static inline int32_t sbp_oracle_role_enabled(int32_t role_id) {
    return (role_id == SBP_ORACLE_ROLE_MOE || role_id == SBP_ORACLE_ROLE_HEAD) ? 1 : 0;
}

static inline int32_t sbp_oracle_should_refresh(int32_t refresh_period, int32_t step_idx) {
    if (refresh_period <= 0) return 0;
    return (step_idx % refresh_period == 0) ? 1 : 0;
}

static inline int32_t sbp_oracle_select_k(int32_t n_rows, int32_t k_frac_q8,
                                          int32_t min_k, int32_t max_k) {
    if (n_rows <= 0) return 0;
    if (k_frac_q8 < 1) k_frac_q8 = 1;
    if (k_frac_q8 > 256) k_frac_q8 = 256;
    int32_t k = (n_rows * k_frac_q8) >> 8;
    if (k < min_k) k = min_k;
    if (k > max_k) k = max_k;
    if (k > n_rows) k = n_rows;
    return k;
}

static inline int32_t sbp_oracle_c255_clamp(int32_t v) {
    if (v < 0) return 0;
    if (v > 255) return 255;
    return v;
}

static inline int32_t sbp_oracle_tile4_id(int32_t row)   { return row >> 2; }
static inline int32_t sbp_oracle_tile4_base(int32_t tid) { return tid << 2; }

static inline int32_t sbp_oracle_lane_weight(uint32_t sign_word, uint32_t keep_word, uint32_t lane) {
    uint32_t mask = 1u << (lane & 31u);
    if ((keep_word & mask) == 0u) return 0;
    return (sign_word & mask) ? -1 : 1;
}

/* Pack 32 signed int8 weights into one 12-byte ternary-peel oracle block */
static inline sbp_oracle_blk_t sbp_oracle_pack_i8_blk(const int8_t *w, size_t len, int32_t thresh) {
    sbp_oracle_blk_t blk;
    memset(&blk, 0, sizeof(blk));
    int32_t max_abs = 0;
    int32_t kept_sum = 0;
    int32_t kept_cnt = 0;
    for (size_t i = 0; i < len && i < SBP_ORACLE_LANE_W; i++) {
        int32_t wi = (int32_t)w[i];
        int32_t av = wi < 0 ? -wi : wi;
        if (av > max_abs) max_abs = av;
        if (av >= thresh) {
            uint32_t bit = 1u << (uint32_t)i;
            blk.keep |= bit;
            if (wi < 0) blk.sign |= bit;
            kept_sum += av;
            kept_cnt++;
        }
    }
    blk.scale_r = (int16_t)max_abs;
    blk.c255 = (uint8_t)sbp_oracle_c255_clamp(kept_cnt > 0 ? (kept_sum * 255) / (kept_cnt * (max_abs > 0 ? max_abs : 1)) : 0);
    return blk;
}

/* Ternary-peel dot product between one oracle block and 32 int8 activations */
static inline int32_t sbp_oracle_dot_blk_i8(const sbp_oracle_blk_t *blk, const int8_t *x) {
    uint32_t keep = blk->keep;
    uint32_t sign = blk->sign;
    int32_t acc = 0;
    while (keep != 0u) {
        uint32_t lsb = keep & (0u - keep);
        uint32_t lane = 0u;
        uint32_t tmp = lsb;
        while ((tmp >>= 1) != 0u) lane++;
        int32_t xv = (int32_t)x[lane];
        acc += (sign & lsb) ? -xv : xv;
        keep ^= lsb;
    }
    return (acc * (int32_t)blk->c255) >> 8;
}

/* Score one row across all blocks */
static inline int32_t sbp_oracle_score_row_i8(const sbp_oracle_tensor_t *ot, size_t row, const int8_t *x) {
    const sbp_oracle_blk_t *row_blks = ot->blks + row * ot->nb;
    int32_t total = 0;
    for (size_t b = 0; b < ot->nb; b++) {
        total += sbp_oracle_dot_blk_i8(&row_blks[b], x + b * SBP_ORACLE_LANE_W);
    }
    if (ot->row_scale_q12) {
        total = (total * (int32_t)ot->row_scale_q12[row]) >> 12;
    }
    return total;
}

/* Deduplicate candidate row indices by 4-row tile ID in place */
static inline size_t sbp_oracle_dedup_tiles4(uint32_t *cands, size_t n) {
    size_t out = 0;
    for (size_t i = 0; i < n; i++) {
        int32_t tid = sbp_oracle_tile4_id((int32_t)cands[i]);
        bool dup = false;
        for (size_t j = 0; j < out; j++) {
            if (sbp_oracle_tile4_id((int32_t)cands[j]) == tid) { dup = true; break; }
        }
        if (!dup) cands[out++] = cands[i];
    }
    return out;
}

/* Select top-K candidate rows via simple min-heap/replacement scan (no float) */
static inline size_t sbp_oracle_surface_top_k_i8(const sbp_oracle_tensor_t *ot,
                                                 const int8_t *x,
                                                 uint32_t *out_idx,
                                                 int32_t *out_scores,
                                                 size_t k) {
    if (!ot || !x || !out_idx || k == 0 || ot->n_rows == 0) return 0;
    if (k > ot->n_rows) k = ot->n_rows;
    size_t filled = 0;
    for (size_t r = 0; r < ot->n_rows; r++) {
        int32_t sc = sbp_oracle_score_row_i8(ot, r, x);
        if (filled < k) {
            out_idx[filled] = (uint32_t)r;
            if (out_scores) out_scores[filled] = sc;
            filled++;
        } else if (out_scores) {
            size_t min_i = 0;
            int32_t min_v = out_scores[0];
            for (size_t j = 1; j < k; j++) {
                if (out_scores[j] < min_v) { min_v = out_scores[j]; min_i = j; }
            }
            if (sc > min_v) {
                out_idx[min_i] = (uint32_t)r;
                out_scores[min_i] = sc;
            }
        }
    }
    return filled;
}

static inline void sbp_oracle_tensor_free(sbp_oracle_tensor_t *ot) {
    if (!ot) return;
    free(ot->blks);
    free(ot->row_scale_q12);
    memset(ot, 0, sizeof(*ot));
}

static inline void sbp_oracle_cache_init(sbp_oracle_cache_t *c, size_t n_rows,
                                         int32_t refresh_period, int32_t k_frac_q8) {
    memset(c, 0, sizeof(*c));
    c->refresh_period = refresh_period > 0 ? refresh_period : SBP_ORACLE_DEFAULT_REFRESH;
    c->k_budget = (size_t)sbp_oracle_select_k((int32_t)n_rows, k_frac_q8, 1, 16384);
    if (c->k_budget > 0) c->cand_idx = (uint32_t *)calloc(c->k_budget, sizeof(uint32_t));
}

static inline void sbp_oracle_cache_free(sbp_oracle_cache_t *c) {
    if (!c) return;
    free(c->cand_idx);
    memset(c, 0, sizeof(*c));
}

/* Pure SBP16 row scoring via the single rebase-aware adder (zero Q8/Q12 fixed-point!) */
static inline uint16_t sbp_oracle_score_row_sbp16(const uint16_t *w_row,
                                                  const uint16_t *x_row,
                                                  uint16_t row_scale_geo,
                                                  size_t len,
                                                  int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t acc = f.msb;
    for (size_t i = 0u; i < len; ++i) {
        acc = sbp_ai_dense_mac(&f, acc, (uint32_t)w_row[i], (uint32_t)x_row[i], beta);
    }
    int32_t acc_geo = sbp_ai_off_to_geo(&f, (int32_t)acc);
    uint32_t scaled_geo = sbp_ai_geo_mul(&f, (uint32_t)acc_geo, (uint32_t)row_scale_geo, beta);
    return (uint16_t)sbp_ai_geo_to_off(&f, (int32_t)scaled_geo);
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_ORACLE_H */
