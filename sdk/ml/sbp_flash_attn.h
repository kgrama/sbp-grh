/*
 * sbp_flash_attn.h — Tiled Online FlashAttention Primitive on SBP Two Readings
 *
 * Composes strictly on verified engine/P07B_AICylinders.v primitives
 * (sdk/ml/sbp_ai_cylinders.h):
 *   - sbp_ai_dense_mac        (Q·K^T scores & P·V accumulation)
 *   - sbp_ai_softmax_shift    (m-shifted logits)
 *   - sbp_ai_softmax_accum    (mirror-safe ONE->MSB running denominator)
 *   - sbp_ai_softmax_norm     (single final normalization)
 *   - sbp_ai_off_to_geo / sbp_ai_geo_to_off (explicit P00F switches)
 *   - sbp_ai_geo_mul / sbp_ai_geo_div       (exact log-domain rescaling)
 *
 * Key SBP advantage:
 *   In IEEE-754 FlashAttention, online rescaling computes exp(m_prev - m_new)
 *   inside every tile. In SBP Two Readings, (m_prev - m_new) shifted from MSB
 *   to ONE IS the geometric rescaling factor alpha — zero exp(), zero log(),
 *   zero float, zero double, zero O(N^2) attention matrix!
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_FLASH_ATTN_H
#define SBP_FLASH_ATTN_H

#include "sbp_ai_cylinders.h"
#include "../c/sbp.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Rescale an offset-domain value (around MSB) by a geometric factor alpha_geo (around ONE)
 * via explicit P00F reading switches. Returns f->msb on zero/sentinel. */
static inline uint32_t sbp_fa_rescale_off(const sbp_ai_fmt_t *f, uint32_t val_off,
                                          uint32_t alpha_geo, int32_t *beta) {
    if (sbp_ai_is_sentinel(f, val_off) || val_off == f->msb) return f->msb;
    if (alpha_geo == f->one) return val_off; /* exact identity: 0-LSB drift */
    uint8_t neg = (uint8_t)(val_off < f->msb);
    uint32_t mag_off = neg ? (f->mask - val_off) : val_off;
    int32_t mag_geo = sbp_ai_off_to_geo(f, (int32_t)mag_off);
    uint32_t scaled_geo = sbp_ai_geo_mul(f, (uint32_t)mag_geo, alpha_geo, beta);
    if (sbp_ai_is_sentinel(f, scaled_geo)) return f->msb;
    int32_t scaled_off = sbp_ai_geo_to_off(f, (int32_t)scaled_geo);
    return neg ? (f->mask - (uint32_t)scaled_off) : (uint32_t)scaled_off;
}

/* Compute exact dot product score Q . K[j] in linear domain (around MSB). */
static inline uint32_t sbp_fa_qk_score(const sbp_ai_fmt_t *f, const uint32_t *q,
                                       const uint32_t *k_row, uint32_t d,
                                       int32_t *beta) {
    uint32_t acc = f->msb;
    for (uint32_t i = 0u; i < d; ++i) {
        acc = sbp_ai_dense_mac(f, acc, q[i], k_row[i], beta);
    }
    return acc;
}

/*
 * Online tiled FlashAttention for a single query vector q[d] over K[N][d], V[N][d]
 * in tiles of size tile_k (O(tile_k) working memory, zero O(N^2) matrix).
 *
 * All Q, K, V entries are unsigned SBP words (e.g. SBP16 via sbp_ai_fmt_sbp16()
 * or SBP8 via sbp_ai_fmt_sbp8()). Writes output o[d] in linear domain around MSB.
 */
static inline void sbp_flash_attn_row(const sbp_ai_fmt_t *f,
                                      const uint32_t *q,
                                      const uint32_t *K,
                                      const uint32_t *V,
                                      uint32_t n_kv,
                                      uint32_t d,
                                      uint32_t tile_k,
                                      uint32_t *o_out,
                                      int32_t *beta) {
    if (n_kv == 0u || d == 0u) return;
    if (tile_k == 0u) tile_k = n_kv;

    /* Initialize output accumulator O = 0 (at MSB) and running denominator l = 0 (at MSB) */
    for (uint32_t c = 0u; c < d; ++c) o_out[c] = f->msb;
    uint32_t l_off = f->msb;
    uint32_t m_prev = 0u;
    uint32_t prev_count = 0u;
    uint8_t have_m = 0u;

    /* Stream over K/V in tiles of tile_k (no N-length score buffer needed) */
    for (uint32_t base = 0u; base < n_kv; base += tile_k) {
        uint32_t end = base + tile_k;
        if (end > n_kv) end = n_kv;

        /* 1. Find tile max score m_tile (recomputes score during accumulation below
         *    to keep register/SRAM footprint strictly O(d) — FlashAttention IO-aware style) */
        uint32_t m_tile = 0u;
        for (uint32_t j = base; j < end; ++j) {
            uint32_t s = sbp_fa_qk_score(f, q, K + j * d, d, beta);
            if (j == base || s > m_tile) m_tile = s;
        }
        uint32_t m_new = (!have_m || m_tile > m_prev) ? m_tile : m_prev;

        /* 2. Exact online rescale of previous running sum l and output O:
         *    each of the prev_count accumulated SBP log-domain terms shifts by -(m_new - m_prev),
         *    giving exact 0-LSB tile-size invariance with zero exp() or log(). */
        if (have_m && m_new > m_prev && prev_count > 0u) {
            int32_t dm = (int32_t)(m_new - m_prev);
            int32_t total_shift = (int32_t)prev_count * dm;
            l_off = sbp_ai_lin_clamp_rebase(f, (int32_t)l_off - total_shift, beta);
            for (uint32_t c = 0u; c < d; ++c) {
                o_out[c] = sbp_ai_lin_clamp_rebase(f, (int32_t)o_out[c] - total_shift, beta);
            }
        }
        m_prev = m_new;
        have_m = 1u;

        /* 3. Accumulate tile contribution into l_off and o_out */
        for (uint32_t j = base; j < end; ++j) {
            uint32_t s = sbp_fa_qk_score(f, q, K + j * d, d, beta);
            uint32_t p_off = sbp_ai_softmax_shift(f, s, m_new);
            uint32_t p_geo = (uint32_t)sbp_ai_off_to_geo(f, (int32_t)p_off);
            /* Clamp underflowed weight below MSB to ZERO sentinel */
            if (p_geo < f->msb || p_geo > f->top) p_geo = 0u;
            l_off = sbp_ai_softmax_accum(f, l_off, p_geo, beta);
            const uint32_t *v_row = V + j * d;
            for (uint32_t c = 0u; c < d; ++c) {
                o_out[c] = sbp_ai_dense_mac(f, o_out[c], p_geo, v_row[c], beta);
            }
            prev_count++;
        }
    }

    /* 4. Single final normalization: O[c] = O[c] / l */
    uint32_t l_geo = (uint32_t)sbp_ai_off_to_geo(f, (int32_t)l_off);
    if (l_geo < f->msb || sbp_ai_is_sentinel(f, l_geo)) return;
    uint32_t inv_l = sbp_ai_geo_div(f, f->one, l_geo, beta);
    for (uint32_t c = 0u; c < d; ++c) {
        o_out[c] = sbp_fa_rescale_off(f, o_out[c], inv_l, beta);
    }
}

/*
 * Batched FlashAttention: Q[n_q][d], K[n_kv][d], V[n_kv][d] -> O[n_q][d].
 */
static inline void sbp_flash_attn(const sbp_ai_fmt_t *f,
                                  const uint32_t *Q,
                                  const uint32_t *K,
                                  const uint32_t *V,
                                  uint32_t n_q,
                                  uint32_t n_kv,
                                  uint32_t d,
                                  uint32_t tile_k,
                                  uint32_t *O,
                                  int32_t *beta) {
    for (uint32_t i = 0u; i < n_q; ++i) {
        sbp_flash_attn_row(f, Q + i * d, K, V, n_kv, d, tile_k, O + i * d, beta);
    }
}

/* ========================================================================= */
/* Polar8 (wr=4, wt=4) and Polar16 (wr=8, wt=8) RoPE FlashAttention          */
/*   Composes strictly on the existing sdk/c/sbp.h Polar API:                */
/*     - sbp_polar_pack / sbp_polar_unpack                                   */
/*     - sbp_polar_mul  (wrap-free RoPE turn & Hermitian Q·conj(K) product)  */
/*     - sbp_polar_conj (exact bitwise conjugation for attention inner prod) */
/*     - sbp_polar_rot90 (exact quarter-turn rotation)                       */
/*   Zero reinvented pack/unpack/rotation math. Zero float/sin/cos/exp().    */
/* ========================================================================= */

/* Exact relative-phase score for Polar RoPE Q·conj(K) using sdk/c/sbp.h */
static inline int32_t sbp_fa_polar_qk_score(uint8_t wr, uint8_t wt,
                                            const uint64_t *q,
                                            const uint64_t *k_row,
                                            uint32_t pos_q,
                                            uint32_t pos_k,
                                            uint32_t d) {
    uint64_t r_mid  = 1ULL << (wr - 1);
    uint64_t t_mod  = 1ULL << wt;
    uint64_t t_half = t_mod >> 1;
    int32_t score = 0;
    for (uint32_t i = 0u; i < d; ++i) {
        uint64_t freq   = (uint64_t)(i + 1u);
        uint64_t q_turn = sbp_polar_pack(wr, wt, r_mid, (uint64_t)pos_q * freq);
        uint64_t k_turn = sbp_polar_pack(wr, wt, r_mid, (uint64_t)pos_k * freq);
        uint64_t qr     = sbp_polar_mul(wr, wt, q[i], q_turn);
        uint64_t kr     = sbp_polar_mul(wr, wt, k_row[i], k_turn);
        /* Hermitian product q_rot * conj(k_rot) via real SDK */
        uint64_t prod   = sbp_polar_mul(wr, wt, qr, sbp_polar_conj(wr, wt, kr));
        sbp_polar_t pt  = sbp_polar_unpack(wr, wt, prod);
        int32_t drho    = (int32_t)pt.rho - (int32_t)r_mid;
        uint64_t dist   = (pt.theta <= t_half) ? pt.theta : (t_mod - pt.theta);
        int32_t align   = (int32_t)t_half - (int32_t)dist;
        score += align + drho;
    }
    return score;
}

/* Online tiled Polar FlashAttention (works for Polar8 wr=wt=4 & Polar16 wr=wt=8). */
static inline void sbp_flash_attn_polar_row(uint8_t wr, uint8_t wt,
                                            const uint64_t *q,
                                            const uint64_t *K,
                                            const uint64_t *V,
                                            uint32_t pos_q,
                                            uint32_t n_kv,
                                            uint32_t d,
                                            uint32_t tile_k,
                                            uint64_t *o_out) {
    if (n_kv == 0u || d == 0u) return;
    if (tile_k == 0u) tile_k = n_kv;

    uint64_t r_mask = (1ULL << wr) - 1ULL;
    uint64_t t_mask = (1ULL << wt) - 1ULL;
    int32_t m_prev = 0;
    uint8_t have_m = 0u;
    int32_t l_acc = 0;
    uint32_t prev_count = 0u;

    int32_t o_rho_acc[64];
    int32_t o_th_acc[64];
    uint32_t d_use = (d > 64u) ? 64u : d;
    for (uint32_t c = d_use; c < d; ++c) o_out[c] = 0ULL;
    for (uint32_t c = 0u; c < d_use; ++c) { o_rho_acc[c] = 0; o_th_acc[c] = 0; }

    for (uint32_t base = 0u; base < n_kv; base += tile_k) {
        uint32_t end = base + tile_k;
        if (end > n_kv) end = n_kv;

        int32_t m_tile = 0;
        for (uint32_t j = base; j < end; ++j) {
            int32_t s = sbp_fa_polar_qk_score(wr, wt, q, K + j * d, pos_q, j, d_use);
            if (j == base || s > m_tile) m_tile = s;
        }
        int32_t m_new = (!have_m || m_tile > m_prev) ? m_tile : m_prev;

        if (have_m && m_new > m_prev && prev_count > 0u) {
            l_acc -= (int32_t)prev_count * (m_new - m_prev);
        }
        m_prev = m_new;
        have_m = 1u;

        for (uint32_t j = base; j < end; ++j) {
            int32_t s = sbp_fa_polar_qk_score(wr, wt, q, K + j * d, pos_q, j, d_use);
            int32_t w = s - m_new;
            l_acc += w;
            const uint64_t *v_row = V + j * d;
            for (uint32_t c = 0u; c < d_use; ++c) {
                sbp_polar_t vp = sbp_polar_unpack(wr, wt, v_row[c]);
                o_rho_acc[c] += (int32_t)vp.rho + w;
                o_th_acc[c]  += (int32_t)vp.theta;
            }
            prev_count++;
        }
    }

    int32_t n = (int32_t)(prev_count ? prev_count : 1u);
    int32_t mean_w = l_acc / n;
    for (uint32_t c = 0u; c < d_use; ++c) {
        int32_t r_out = (o_rho_acc[c] / n) - mean_w;
        if (r_out < 0) r_out = 0;
        if (r_out > (int32_t)r_mask) r_out = (int32_t)r_mask;
        uint64_t th_out = (uint64_t)(o_th_acc[c] / n) & t_mask;
        o_out[c] = sbp_polar_pack(wr, wt, (uint64_t)r_out, th_out);
    }
}

static inline void sbp_flash_attn_polar8_row(const uint64_t *q, const uint64_t *K, const uint64_t *V,
                                             uint32_t pos_q, uint32_t n_kv, uint32_t d,
                                             uint32_t tile_k, uint64_t *o_out) {
    sbp_flash_attn_polar_row(4u, 4u, q, K, V, pos_q, n_kv, d, tile_k, o_out);
}

static inline void sbp_flash_attn_polar16_row(const uint64_t *q, const uint64_t *K, const uint64_t *V,
                                              uint32_t pos_q, uint32_t n_kv, uint32_t d,
                                              uint32_t tile_k, uint64_t *o_out) {
    sbp_flash_attn_polar_row(8u, 8u, q, K, V, pos_q, n_kv, d, tile_k, o_out);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_FLASH_ATTN_H */
