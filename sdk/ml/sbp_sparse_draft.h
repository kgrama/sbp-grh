/*
 * sbp_sparse_draft.h — Unified Keep Sparsifier + NextX Transition + Draft-Pass Schedule
 * Pure 32-bit integer, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_SPARSE_DRAFT_H
#define SBP_SPARSE_DRAFT_H

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Unified keep sparsifier + layer draft schedule + nextx transition stats */
typedef struct {
    /* Keep sparsifier state (per-sequence block energy & live mask) */
    uint32_t  n_blocks;
    uint32_t  pct_prune;     /* 0..100 */
    uint32_t  e_floor;       /* energy floor below which block is dead */
    uint32_t *energy;        /* [n_blocks] accumulated unsigned integer energy */
    uint8_t  *live;          /* [n_blocks] 1 = live, 0 = pruned */
    uint32_t  built;
    uint32_t  dead_count;

    /* Strided approximate draft-pass schedule */
    int32_t   draft_enabled;
    int32_t   draft_pct;     /* percent of blocks kept in approximated layers */
    int32_t   draft_stride;  /* approximate every nth layer */
    int32_t   dense_tail;    /* top layers always kept dense */
    int32_t   n_layers;

    /* NextX sparse state-transition stats */
    uint32_t  steps;
    uint32_t  drafted;
    uint32_t  accepted;
} sbp_sparse_draft_t;

static inline void sbp_sparse_draft_init(sbp_sparse_draft_t *sd,
                                         uint32_t n_blocks,
                                         uint32_t pct_prune,
                                         uint32_t e_floor,
                                         int32_t draft_enabled,
                                         int32_t draft_pct,
                                         int32_t draft_stride,
                                         int32_t dense_tail,
                                         int32_t n_layers) {
    memset(sd, 0, sizeof(*sd));
    sd->n_blocks      = n_blocks;
    sd->pct_prune     = (pct_prune > 100u) ? 100u : pct_prune;
    sd->e_floor       = e_floor;
    sd->draft_enabled = draft_enabled;
    sd->draft_pct     = draft_pct;
    sd->draft_stride  = draft_stride;
    sd->dense_tail    = dense_tail;
    sd->n_layers      = n_layers;
    if (n_blocks > 0u) {
        sd->energy = (uint32_t *)calloc(n_blocks, sizeof(uint32_t));
        sd->live   = (uint8_t *)malloc(n_blocks);
        if (sd->live) memset(sd->live, 1, n_blocks);
    }
}

static inline void sbp_sparse_draft_free(sbp_sparse_draft_t *sd) {
    if (!sd) return;
    free(sd->energy);
    free(sd->live);
    memset(sd, 0, sizeof(*sd));
}

/* 1. Observe block activation energy during prompt/decode */
static inline void sbp_sparse_draft_observe(sbp_sparse_draft_t *sd, uint32_t blk, uint32_t e) {
    if (!sd || !sd->energy || blk >= sd->n_blocks) return;
    uint32_t v = sd->energy[blk];
    sd->energy[blk] = (0xFFFFFFFFu - v < e) ? 0xFFFFFFFFu : (v + e);
}

/* 2. Build dead-block live mask from energy floor & quietest pct_prune percent */
static inline uint32_t sbp_sparse_draft_build_mask(sbp_sparse_draft_t *sd) {
    if (!sd || !sd->energy || !sd->live || sd->n_blocks == 0u) return 0u;
    uint32_t dead = 0u;
    for (uint32_t i = 0u; i < sd->n_blocks; i++) {
        if (sd->energy[i] < sd->e_floor) { sd->live[i] = 0u; dead++; }
        else { sd->live[i] = 1u; }
    }
    uint32_t target = (sd->n_blocks * sd->pct_prune) / 100u;
    while (dead < target) {
        uint32_t min_i = sd->n_blocks;
        uint32_t min_e = 0xFFFFFFFFu;
        for (uint32_t i = 0u; i < sd->n_blocks; i++) {
            if (sd->live[i] && sd->energy[i] < min_e) { min_e = sd->energy[i]; min_i = i; }
        }
        if (min_i == sd->n_blocks) break;
        sd->live[min_i] = 0u;
        dead++;
    }
    sd->built = 1u;
    sd->dead_count = dead;
    return dead;
}

static inline int32_t sbp_sparse_draft_is_live(const sbp_sparse_draft_t *sd, uint32_t blk) {
    if (!sd || !sd->live || !sd->built || blk >= sd->n_blocks) return 1;
    return (int32_t)sd->live[blk];
}

/* 3. Layer schedule: decide whether layer_idx uses the sparse mask or runs dense */
static inline int32_t sbp_sparse_draft_layer_is_approx(const sbp_sparse_draft_t *sd, int32_t layer_idx) {
    if (!sd || !sd->draft_enabled || sd->draft_stride <= 0 || layer_idx < 0 || layer_idx >= sd->n_layers) return 0;
    if (layer_idx >= sd->n_layers - sd->dense_tail) return 0;
    return ((layer_idx % sd->draft_stride) == 0) ? 1 : 0;
}

static inline int32_t sbp_sparse_draft_layer_keep_pct(const sbp_sparse_draft_t *sd, int32_t layer_idx) {
    return sbp_sparse_draft_layer_is_approx(sd, layer_idx) ? sd->draft_pct : 100;
}

/* 4. Coupled NextX sparse state-transition step (pure P00F vadd, 8 rows in parallel) */
static inline void sbp_sparse_draft_step_sbp16(sbp_sparse_draft_t *sd,
                                               int32_t layer_idx,
                                               const uint16_t *h,
                                               const uint16_t *W,
                                               const uint16_t *emb,
                                               uint16_t *next_h,
                                               uint32_t nrow,
                                               uint32_t ncol,
                                               int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    int32_t use_sparse = sbp_sparse_draft_layer_is_approx(sd, layer_idx);
    uint32_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_lo     = _mm256_set1_epi32(2);
    const __m256i v_msb    = _mm256_set1_epi32(0x8000);
    const __m256i v_one    = _mm256_set1_epi32(0xC000);
    const __m256i v_gap    = _mm256_set1_epi32(0x4000);
    const __m256i v_mask   = _mm256_set1_epi32(0xFFFF);
    const __m256i v_2mp_m2 = _mm256_set1_epi32(0xFFFE);
    const __m256i v_top    = _mm256_set1_epi32(0xFFFD);
    for (; i + 8u <= nrow; i += 8u) {
        __m256i vacc = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(h + i)));
        uint32_t j = 0u;
        for (; j < ncol; j++) {
            if (use_sparse && !sbp_sparse_draft_is_live(sd, j)) continue;
            uint32_t ej = (uint32_t)emb[j];
            if (ej < 2u || ej > 0xFFFDu) break;
            __m256i vx = _mm256_set1_epi32((int32_t)ej);
            __m256i vw = _mm256_setr_epi32(
                (int32_t)W[(size_t)(i + 0u) * ncol + j], (int32_t)W[(size_t)(i + 1u) * ncol + j],
                (int32_t)W[(size_t)(i + 2u) * ncol + j], (int32_t)W[(size_t)(i + 3u) * ncol + j],
                (int32_t)W[(size_t)(i + 4u) * ncol + j], (int32_t)W[(size_t)(i + 5u) * ncol + j],
                (int32_t)W[(size_t)(i + 6u) * ncol + j], (int32_t)W[(size_t)(i + 7u) * ncol + j]);
            __m256i bad = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vacc), _mm256_cmpgt_epi32(vacc, v_top)),
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vw),   _mm256_cmpgt_epi32(vw, v_top)));
            if (!_mm256_testz_si256(bad, bad)) break;
            __m256i sa   = _mm256_cmpgt_epi32(v_msb, vw);
            __m256i sb   = _mm256_cmpgt_epi32(v_msb, vx);
            __m256i ma   = _mm256_blendv_epi8(vw, _mm256_sub_epi32(v_mask, vw), sa);
            __m256i mb   = _mm256_blendv_epi8(vx, _mm256_sub_epi32(v_mask, vx), sb);
            __m256i raw  = _mm256_sub_epi32(_mm256_add_epi32(ma, mb), v_one);
            __m256i badm = _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, raw), _mm256_cmpgt_epi32(raw, v_top));
            if (!_mm256_testz_si256(badm, badm)) break;
            __m256i off_mag  = _mm256_sub_epi32(raw, v_gap);
            __m256i term_off = _mm256_blendv_epi8(off_mag, _mm256_sub_epi32(v_mask, off_mag), _mm256_xor_si256(sa, sb));
            __m256i r_add    = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, vacc, term_off);
            __m256i bada     = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, r_add), _mm256_cmpgt_epi32(r_add, v_top));
            if (!_mm256_testz_si256(bada, bada)) break;
            vacc = r_add;
        }
        __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(vacc), _mm256_extracti128_si256(vacc, 1));
        _mm_storeu_si128((__m128i *)(void *)(next_h + i), p16);
        if (j < ncol) {
            for (uint32_t r = 0u; r < 8u; r++) {
                uint32_t acc = (uint32_t)next_h[i + r];
                const uint16_t *Wr = W + (size_t)(i + r) * (size_t)ncol;
                for (uint32_t jj = j; jj < ncol; jj++) {
                    if (use_sparse && !sbp_sparse_draft_is_live(sd, jj)) continue;
                    acc = sbp_ai_dense_mac(&f, acc, (uint32_t)Wr[jj], (uint32_t)emb[jj], beta);
                }
                next_h[i + r] = (uint16_t)acc;
            }
        }
    }
#endif
    for (; i < nrow; i++) {
        uint32_t acc = (uint32_t)h[i];
        const uint16_t *Wi = W + (size_t)i * (size_t)ncol;
        for (uint32_t j = 0u; j < ncol; j++) {
            if (use_sparse && !sbp_sparse_draft_is_live(sd, j)) continue;
            acc = sbp_ai_dense_mac(&f, acc, (uint32_t)Wi[j], (uint32_t)emb[j], beta);
        }
        next_h[i] = (uint16_t)acc;
    }
    if (sd) { sd->steps++; if (use_sparse) sd->drafted++; }
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_SPARSE_DRAFT_H */
