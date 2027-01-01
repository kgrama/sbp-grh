/*
 * sbp_ml.h — Clean Rocq-Verified SBP ML Library Public C11 API
 *
 * Exact 4-Role Format Hierarchy (built strictly on sdk/c/ and Rocq 9.1.1 core):
 *   1. Weights (Inference)  : Geometric 4-bit SBP4  (2:2, sbp4_blk32_t = 18 B / 32 elems)
 *   2. Activations, Acc &
 *      Training State       : Geometric 8-bit SBP8  (3:5, sbp8_blk32_t = 32 B + N06 beta)
 *   3. KV Cache             : Dynamic-Scale Polar8  (4:4, polar8_blk32_t = 32 B + N06 beta)
 *   4. ALL Non-Linear Ops   : Polar16               (8:8, sbp_polar16_t = uint16_t)
 *
 * Hard Guarantees:
 *   - ZERO float, ZERO double, ZERO <math.h>, ZERO -lm, ZERO LUTs.
 *   - ZERO int64_t, ZERO uint64_t, ZERO __int128 in ML arithmetic.
 *   - ZERO silent clamping (dynamic N06 rebase on overflow/underflow).
 *   - Mandatory OpenMP multi-threading + 100% AVX2 SIMD with bit-exact scalar fallback.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ML_H
#define SBP_ML_H

#include <stdint.h>
#include <stddef.h>
#include "sbp_ml_extracted.h"
#include "sbp_two_readings.h"
#include "sbp_micro.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* 1. Exact 4-Role Block & Word Types (32-Element Aligned Blocks)            */
/* ========================================================================= */

#define SBP_ML_BLK_LEN 32u

typedef uint16_t sbp_polar16_t;

/* Geometric 4-bit SBP4 weight block (18 B / 32 elems = 4.50 bpe):
   hdr = [4b base_id | 12b s_off], qs[i] = low nibble elem 2i | high nibble elem 2i+1 */
typedef struct {
    uint16_t hdr;
    uint8_t  qs[16];
} sbp4_blk32_t;

/* Geometric 8-bit SBP8 activation / accumulation / training master-weight block */
typedef struct {
    uint8_t ws[32];
    int8_t  beta;
} sbp8_blk32_t;

/* Dynamic-scale Polar8 (Wr=4, Wt=4) KV cache block (P00M_RebaseCylinder) */
typedef struct {
    uint8_t ks[32];
    int8_t  beta;
} polar8_blk32_t;

/* Activation backward kind selectors */
enum {
    SBP_ML_ACT_RELU    = 0,
    SBP_ML_ACT_TANH    = 1,
    SBP_ML_ACT_SIGMOID = 2,
    SBP_ML_ACT_SILU    = 3,
    SBP_ML_ACT_GELU    = 4
};

const char *sbp_ml_isa_name(void);

/* ========================================================================= */
/* 2. Block & Vector Converters (SBP4 <-> SBP8 <-> Polar16 <-> Polar8)       */
/* ========================================================================= */

void sbp_ml_s4_blk_to_s8_blk(const sbp4_blk32_t *src, sbp8_blk32_t *dst, size_t n_blks);
void sbp_ml_s8_blk_to_s4_blk(const sbp8_blk32_t *src, sbp4_blk32_t *dst, size_t n_blks);
void sbp_ml_s8_to_p16_n(const uint8_t *src, sbp_polar16_t *dst, size_t n);
void sbp_ml_p16_to_s8_n(const sbp_polar16_t *src, uint8_t *dst, size_t n);
void sbp_ml_p16_to_p8_blk(const sbp_polar16_t *src, polar8_blk32_t *dst, size_t n_blks);
void sbp_ml_p8_blk_to_p16(const polar8_blk32_t *src, sbp_polar16_t *dst, size_t n_blks);

/* Pure-integer IEEE-754 raw-bit ingest (zero float/double types!) */
void sbp_ml_f32bits_to_sbp8_blk(const uint32_t *bits, sbp8_blk32_t *dst, size_t n_blks);
void sbp_ml_f32bits_to_sbp4_blk(const uint32_t *bits, sbp4_blk32_t *dst, size_t n_blks);
void sbp_ml_bf16bits_to_sbp8_blk(const uint16_t *bits, sbp8_blk32_t *dst, size_t n_blks);
void sbp_ml_f16bits_to_sbp8_blk(const uint16_t *bits, sbp8_blk32_t *dst, size_t n_blks);

/* ========================================================================= */
/* 3. Linear Family (SBP4 x SBP8 -> Geometric SBP8, P00F Halve-and-Square)   */
/* ========================================================================= */

void sbp_ml_gemv(const sbp4_blk32_t *W, const sbp8_blk32_t *x, sbp8_blk32_t *y,
                 size_t M, size_t K_blks, int32_t hs_k);

void sbp_ml_gemm(const sbp4_blk32_t *W, const sbp8_blk32_t *X, sbp8_blk32_t *Y,
                 size_t B, size_t M, size_t K_blks, int32_t hs_k);

void sbp_ml_linear_backward(const sbp8_blk32_t *W_master, const sbp8_blk32_t *X,
                            const sbp8_blk32_t *dY, sbp8_blk32_t *dX, sbp8_blk32_t *dW,
                            size_t M, size_t K_blks, int32_t hs_k);

void sbp_ml_vec_add_s8(const sbp8_blk32_t *a, const sbp8_blk32_t *b, sbp8_blk32_t *out,
                       size_t n_blks, int32_t hs_k);

/* ========================================================================= */
/* 4. Non-Linear Family (ALL Strictly in Polar16: Wr=8, Wt=8)                */
/* ========================================================================= */

void sbp_ml_rope_p16(sbp_polar16_t *x, const int32_t *dtheta, size_t n_heads, size_t head_dim);
void sbp_ml_softmax_p16(const sbp_polar16_t *in, sbp_polar16_t *out,
                        size_t rows, size_t cols, int32_t hs_k);
void sbp_ml_rmsnorm_s8(const sbp8_blk32_t *x, const sbp_polar16_t *gamma, sbp8_blk32_t *out,
                       size_t rows, size_t n_blks, int32_t hs_k);
void sbp_ml_layernorm_s8(const sbp8_blk32_t *x, const sbp_polar16_t *gamma,
                         const sbp_polar16_t *beta_bias, sbp8_blk32_t *out,
                         size_t rows, size_t n_blks, int32_t hs_k);

void sbp_ml_tanh_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n);
void sbp_ml_softcap_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n, int32_t cap_rho);
void sbp_ml_sigmoid_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n);
void sbp_ml_silu_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n);
void sbp_ml_swiglu_p16(const sbp_polar16_t *gate, const sbp_polar16_t *up,
                       sbp_polar16_t *out, size_t n);
void sbp_ml_gelu_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n);
void sbp_ml_geglu_p16(const sbp_polar16_t *gate, const sbp_polar16_t *up,
                      sbp_polar16_t *out, size_t n);
void sbp_ml_relu_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n);
void sbp_ml_act_backward_p16(const sbp_polar16_t *x, const sbp_polar16_t *dy,
                             sbp_polar16_t *dx, size_t n, int32_t act_kind);

/* ========================================================================= */
/* 5. Attention & Dynamic-Scale Polar8 KV Cache Family                       */
/* ========================================================================= */

void sbp_ml_kv_cache_append(const sbp8_blk32_t *k_s8, const sbp8_blk32_t *v_s8,
                            const int32_t *rope_dtheta,
                            polar8_blk32_t *k_cache_pos, polar8_blk32_t *v_cache_pos,
                            size_t n_kv_heads, size_t head_blks);

void sbp_ml_gqa_attn(const sbp8_blk32_t *q_s8, const int32_t *rope_dtheta,
                     const polar8_blk32_t *k_cache, const polar8_blk32_t *v_cache,
                     sbp8_blk32_t *out_s8,
                     size_t n_q_heads, size_t n_kv_heads, size_t head_blks,
                     size_t seq_len, size_t q_pos, int32_t swa_win, int32_t causal,
                     int32_t hs_k);

/* ========================================================================= */
/* 6. Unified Geometric SBP8 Training & Dynamic SBP8 -> SBP4 Sync            */
/* ========================================================================= */

void sbp_ml_sgd_step(sbp8_blk32_t *W, const sbp8_blk32_t *G, size_t n_blks,
                     int32_t lr_sh, int32_t hs_k);
void sbp_ml_sgd_mom_step(sbp8_blk32_t *W, sbp8_blk32_t *V, const sbp8_blk32_t *G,
                         size_t n_blks, int32_t beta_sh, int32_t lr_sh, int32_t hs_k);
void sbp_ml_adamw_step(sbp8_blk32_t *W, sbp8_blk32_t *M, sbp8_blk32_t *V,
                       const sbp8_blk32_t *G, size_t n_blks,
                       int32_t wd_sh, int32_t lr_sh, int32_t hs_k);
void sbp_ml_sync_sbp8_to_sbp4(const sbp8_blk32_t *W_master, sbp4_blk32_t *W_infer,
                              size_t n_blks);

/* ========================================================================= */
/* 7. Extra Layers (Conv2D, GRU, Polar16 SSM, MoE, PLE)                      */
/* ========================================================================= */

void sbp_ml_conv2d(const sbp4_blk32_t *W, const sbp8_blk32_t *X, sbp8_blk32_t *Y,
                   size_t out_ch, size_t in_ch_blks, size_t H, size_t W_in,
                   size_t kh, size_t kw, int32_t hs_k);

void sbp_ml_gru_step(const sbp8_blk32_t *h_prev, const sbp8_blk32_t *h_tilde,
                     const sbp_polar16_t *z_gate, sbp8_blk32_t *h_out,
                     size_t n_blks, int32_t hs_k);

void sbp_ml_ssm_step(sbp_polar16_t *state, const int32_t *omega,
                     const int32_t *decay_rho, size_t n);

void sbp_ml_moe_route_topk(const sbp8_blk32_t *logits, size_t n_experts, size_t topk,
                           int32_t *expert_ids, sbp_polar16_t *weights, int32_t hs_k);

void sbp_ml_ple_apply(const sbp8_blk32_t *x, const sbp8_blk32_t *emb,
                      const sbp_polar16_t *gate, sbp8_blk32_t *out,
                      size_t n_blks, int32_t hs_k);

#ifdef __cplusplus
}
#endif
#endif /* SBP_ML_H */
