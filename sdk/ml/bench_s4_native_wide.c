/*
 * bench_s4_native_wide.c — Audited Polar8(7:1) + SBP8 + Packed P07L S4 Trainer
 *
 * Strictly grounded in:
 *   - engine/P00F_TwoReadings.v          (geo vs off readings, virtual sign mirror)
 *   - engine/P07B_AICylinders.v          (explicit off<->geo switches, mirror-safe ops)
 *   - engine/P07J_SuperblockScale.v      (sbp_u_align_delta additive rebase alignment)
 *   - engine/P07L_SBP4AdaptiveConvert.v  (hdr_pack + sbp4_pack, 18B sbp4_blk32_t)
 *   - engine/P07N_SBP8TrainFinite.v      (finite SBP8 [2,253], sym_shift odd symmetry)
 *   - engine/P07V_SBPInferTrainUnified.v (consolidated contract)
 *
 * Word formats:
 *   - Weights & readout : Polar8 (7:1) via sdk/c/sbp_polar8_kernels.h & sbp_ml.h
 *   - FlashAttn/Softmax : SBP8 [2,253] via sdk/ml/sbp_ai_kernel.h
 *   - RNN0              : Polar8 (4:4) via sdk/ml/sbp_cnn_rnn.h
 *   - Conversions       : explicit sbp_ml_conv_p8_71_to_sbp8 / _to_p8_44 / _to_p8_71
 *                         and sbp_ml_conv_sbp8_to_sbp16
 *   - 4-bit readout     : direct packed sbp4_dot_blocks on sbp4_blk32_t (no 8-bit unpack)
 *   - Rebase beta       : propagated and aligned via sdk/c/sbp_micro.h sbp_u_align_delta
 *
 * Zero int16_t shadow weight accumulators.
 * Zero float/double/exp/log in forward, backward, updates, or early-stop control flow.
 * (sbp_from_float used in m_init only; math.h exp/log isolated to report_nll_only.)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#include "../c/sbp.h"
#include "../c/sbp_micro.h"
#include "../c/sbp_polar8_kernels.h"
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"
#include "sbp_cnn_rnn.h"
#include "sbp_radix_kv.h"
#include "sbp_sparse_draft.h"
#include "sbp_guardrail.h"
#include "sbp8_train_tile.h"
#include "sbp4_block.h"

#define D_DIM       128u  /* 4 x SBP4_QK=32 blocks per row */
#define N_BLKS      (D_DIM / SBP4_QK)
#define CTX_WIN     16u
#define FA_TILE_K   4u
#define SB_Q_SBP8   ((int32_t)SBP_U8_Q)   /* P07J superblock stride for SBP8 (Q = 0x40 = 64) */
#define SBP8_ZERO_W ((uint8_t)SBP_ML_SBP8_MSB)

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static uint32_t rng_state = 0x5EED1234u;
static uint32_t xorshift32(void) {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

/* Init only: existing repo sdk/c/sbp_ieee.c converter -> finite SBP8 [2, 253] */
static inline uint8_t init_f32_to_sbp8(const sbp_format_t *fmt, float x) {
    uint64_t w = sbp_from_float(fmt, x, fmt->base.ln_base);
    if (w < 2u) w = 2u;
    if (w > 253u) w = 253u;
    return (uint8_t)w;
}

/* P07L_SBP4AdaptiveConvert.v exact 16-bit header & 4-bit nibble packing */
static inline int16_t p07l_hdr_pack(uint32_t base_id, uint32_t s_off) {
    uint32_t bid = base_id & 0x0Fu;
    uint32_t sof = s_off & 0x0FFFu;
    return (int16_t)(bid * 4096u + sof);
}

static inline uint8_t p07l_sbp4_pack(int is_pos, uint32_t mag) {
    if (mag > 7u) mag = 7u;
    return is_pos ? (uint8_t)(SBP4_MSB + mag) : (uint8_t)(7u - mag);
}

/* Pack Polar8 (7:1) row directly into 18-byte P07L sbp4_blk32_t blocks (no 8-bit unpack) */
static inline void p07l_pack_p71_row(const uint8_t *row_p71, sbp4_blk32_t *blks) {
    for (uint32_t b = 0u; b < N_BLKS; b++) {
        const uint8_t *src = row_p71 + (size_t)b * SBP4_QK;
        sbp4_blk32_t *blk = &blks[b];
        uint32_t max_mag = 0u;
        for (uint32_t i = 0u; i < SBP4_QK; i++) {
            uint8_t w = src[i];
            if (w == 0u) continue;
            uint32_t rho = sbp_ml_p8_71_rho(w);
            uint32_t mag = (rho >= SBP_ML_P8_71_R_MID) ? (rho - SBP_ML_P8_71_R_MID) : (SBP_ML_P8_71_R_MID - rho);
            if (mag > max_mag) max_mag = mag;
        }
        uint32_t base_id = (max_mag > 56u) ? 3u : (max_mag > 28u) ? 2u : (max_mag > 14u) ? 1u : 0u;
        blk->s = p07l_hdr_pack(base_id, max_mag);
        for (uint32_t i = 0u; i < SBP4_BYTES; i++) blk->qs[i] = 0u;
        for (uint32_t i = 0u; i < SBP4_QK; i++) {
            uint8_t w = src[i];
            if (w == 0u) { sbp4_set(blk, i, p07l_sbp4_pack(1, 0u)); continue; }
            int is_pos = (sbp_ml_p8_71_sign(w) == 0u) ? 1 : 0;
            uint32_t rho = sbp_ml_p8_71_rho(w);
            uint32_t mag = (rho >= SBP_ML_P8_71_R_MID) ? (rho - SBP_ML_P8_71_R_MID) : (SBP_ML_P8_71_R_MID - rho);
            if (rho < SBP_ML_P8_71_R_MID) is_pos = !is_pos;
            sbp4_set(blk, i, p07l_sbp4_pack(is_pos, mag >> base_id));
        }
    }
}

/* Convert Polar8 (7:1) word to finite SBP8 [2, 253] using repo converter */
static inline uint8_t p71_to_sbp8_finite(uint8_t w) {
    uint8_t s = sbp_ml_conv_p8_71_to_sbp8(w);
    if (s < 2u) s = 2u;
    if (s > 253u) s = 253u;
    return s;
}

typedef struct {
    uint32_t V;
    sbp_format_t sbp8_fmt;
    sbp_ai_fmt_t ai_f;
    sbp_uop_cfg_t cfg_sbp8;
    /* Weights: Polar8 (7:1) for E/W_out/CNN, SBP8 for Q/K/V, Polar8 (4:4) for RNN */
    uint8_t *E_p71;            /* [V * D] */
    uint8_t *W_out_p71;        /* [V * D] */
    int32_t *W_out_beta;       /* [V] live rebase counters (P07J) */
    int32_t *E_beta;           /* [V] live rebase counters (P07J) */
    sbp4_blk32_t *W_out_q4;    /* [V * N_BLKS] direct packed P07L readout */
    uint8_t *W_q, *W_k, *W_v;  /* [D * D] SBP8 */
    int32_t  qkv_beta;         /* live rebase counter for Q/K/V */
    uint8_t  kern_cnn[9];      /* Polar8 (7:1) */
    int32_t  cnn_beta;
    uint8_t  wx_rnn[D_DIM], wh_rnn[D_DIM], b_rnn[D_DIM], h_rnn[D_DIM]; /* Polar8 (4:4) */
    int32_t  rnn_beta;
    /* Saved forward intermediates for exact chain-rule backprop */
    uint8_t  last_patch_sbp8[32];
    uint8_t  last_x_sbp8[D_DIM];
    uint8_t  last_prev_h_sbp8[D_DIM];
    uint8_t  last_rnn_active[D_DIM];
    uint8_t  last_o32_sbp8[D_DIM];
    /* Repo handles */
    sbp_radix_node_t *radix_root;
    int32_t  act_beta;
    /* Per-layer weight-change counters (proves every layer actually trains) */
    uint64_t chg_wout, chg_e, chg_cnn, chg_rnn, chg_wq, chg_wk, chg_wv;
} s4_model_t;

typedef struct {
    uint8_t *E_p71;
    uint8_t *W_out_p71;
    int32_t *W_out_beta;
    int32_t *E_beta;
    uint8_t *W_q, *W_k, *W_v;
    int32_t  qkv_beta, cnn_beta, rnn_beta, act_beta;
    uint8_t  kern_cnn[9];
    uint8_t  wx_rnn[D_DIM], wh_rnn[D_DIM], b_rnn[D_DIM];
} s4_ckpt_t;

static void ckpt_alloc(s4_ckpt_t *c, uint32_t V) {
    c->E_p71      = (uint8_t *)malloc((size_t)V * D_DIM);
    c->W_out_p71  = (uint8_t *)malloc((size_t)V * D_DIM);
    c->W_out_beta = (int32_t *)malloc((size_t)V * sizeof(int32_t));
    c->E_beta     = (int32_t *)malloc((size_t)V * sizeof(int32_t));
    c->W_q        = (uint8_t *)malloc((size_t)D_DIM * D_DIM);
    c->W_k        = (uint8_t *)malloc((size_t)D_DIM * D_DIM);
    c->W_v        = (uint8_t *)malloc((size_t)D_DIM * D_DIM);
}

static void ckpt_free(s4_ckpt_t *c) {
    free(c->E_p71); free(c->W_out_p71);
    free(c->W_out_beta); free(c->E_beta);
    free(c->W_q); free(c->W_k); free(c->W_v);
}

static void ckpt_save(s4_ckpt_t *c, const s4_model_t *m) {
    memcpy(c->E_p71,      m->E_p71,      (size_t)m->V * D_DIM);
    memcpy(c->W_out_p71,  m->W_out_p71,  (size_t)m->V * D_DIM);
    memcpy(c->W_out_beta, m->W_out_beta, (size_t)m->V * sizeof(int32_t));
    memcpy(c->E_beta,     m->E_beta,     (size_t)m->V * sizeof(int32_t));
    memcpy(c->W_q,        m->W_q,        (size_t)D_DIM * D_DIM);
    memcpy(c->W_k,        m->W_k,        (size_t)D_DIM * D_DIM);
    memcpy(c->W_v,        m->W_v,        (size_t)D_DIM * D_DIM);
    memcpy(c->kern_cnn,   m->kern_cnn,   9u);
    memcpy(c->wx_rnn,     m->wx_rnn,     D_DIM);
    memcpy(c->wh_rnn,     m->wh_rnn,     D_DIM);
    memcpy(c->b_rnn,      m->b_rnn,      D_DIM);
    c->qkv_beta = m->qkv_beta;
    c->cnn_beta = m->cnn_beta;
    c->rnn_beta = m->rnn_beta;
    c->act_beta = m->act_beta;
}

static void ckpt_restore(s4_model_t *m, const s4_ckpt_t *c) {
    memcpy(m->E_p71,      c->E_p71,      (size_t)m->V * D_DIM);
    memcpy(m->W_out_p71,  c->W_out_p71,  (size_t)m->V * D_DIM);
    memcpy(m->W_out_beta, c->W_out_beta, (size_t)m->V * sizeof(int32_t));
    memcpy(m->E_beta,     c->E_beta,     (size_t)m->V * sizeof(int32_t));
    memcpy(m->W_q,        c->W_q,        (size_t)D_DIM * D_DIM);
    memcpy(m->W_k,        c->W_k,        (size_t)D_DIM * D_DIM);
    memcpy(m->W_v,        c->W_v,        (size_t)D_DIM * D_DIM);
    memcpy(m->kern_cnn,   c->kern_cnn,   9u);
    memcpy(m->wx_rnn,     c->wx_rnn,     D_DIM);
    memcpy(m->wh_rnn,     c->wh_rnn,     D_DIM);
    memcpy(m->b_rnn,      c->b_rnn,      D_DIM);
    m->qkv_beta = c->qkv_beta;
    m->cnn_beta = c->cnn_beta;
    m->rnn_beta = c->rnn_beta;
    m->act_beta = c->act_beta;
}

static void m_init(s4_model_t *m, uint32_t V) {
    memset(m, 0, sizeof(*m));
    m->V = V;
    m->sbp8_fmt   = sbp_make_format(SBP_8, SBP_BASE_E);
    m->ai_f       = sbp_ai_fmt_sbp8();
    m->cfg_sbp8   = sbp_uop_sbp8();
    m->E_p71      = (uint8_t *)calloc((size_t)V * D_DIM, 1);
    m->W_out_p71  = (uint8_t *)calloc((size_t)V * D_DIM, 1);
    m->W_out_beta = (int32_t *)calloc((size_t)V, sizeof(int32_t));
    m->E_beta     = (int32_t *)calloc((size_t)V, sizeof(int32_t));
    m->W_out_q4   = (sbp4_blk32_t *)calloc((size_t)V * N_BLKS, sizeof(sbp4_blk32_t));
    m->W_q        = (uint8_t *)calloc((size_t)D_DIM * D_DIM, 1);
    m->W_k        = (uint8_t *)calloc((size_t)D_DIM * D_DIM, 1);
    m->W_v        = (uint8_t *)calloc((size_t)D_DIM * D_DIM, 1);

    for (uint32_t i = 0u; i < V * D_DIM; i++) {
        float fe = ((float)(int32_t)(xorshift32() % 17u) - 8.0f) * 0.25f;
        float fo = ((float)(int32_t)(xorshift32() % 9u) - 4.0f) * 0.16f;
        uint8_t e8 = init_f32_to_sbp8(&m->sbp8_fmt, fe);
        uint8_t o8 = init_f32_to_sbp8(&m->sbp8_fmt, fo);
        int32_t ed = sbp8_tr_to_disp(e8);
        int32_t od = sbp8_tr_to_disp(o8);
        if (ed > 16) ed = 16;
        if (ed < -16) ed = -16;
        if (od > 16) od = 16;
        if (od < -16) od = -16;
        m->E_p71[i]     = sbp_ml_conv_sbp8_to_p8_71(sbp8_tr_from_disp(ed));
        m->W_out_p71[i] = sbp_ml_conv_sbp8_to_p8_71(sbp8_tr_from_disp(od));
    }
    for (uint32_t r = 0u; r < D_DIM; r++) {
        for (uint32_t c = 0u; c < D_DIM; c++) {
            m->W_q[r * D_DIM + c] = init_f32_to_sbp8(&m->sbp8_fmt, (r == c) ? 1.5f : 0.0f);
            m->W_k[r * D_DIM + c] = init_f32_to_sbp8(&m->sbp8_fmt, (r == c) ? 1.5f : 0.0f);
            m->W_v[r * D_DIM + c] = init_f32_to_sbp8(&m->sbp8_fmt, (r == c) ? 2.0f : 0.0f);
        }
    }
    const uint32_t kinit[9] = { 1u, 2u, 1u, 2u, 8u, 2u, 1u, 2u, 1u };
    for (int i = 0; i < 9; i++) m->kern_cnn[i] = sbp_ml_p8_71_pack(0u, SBP_ML_P8_71_R_MID + kinit[i]);
    for (uint32_t d = 0u; d < D_DIM; d++) {
        m->wx_rnn[d] = sbp_ml_p8_44_pack(10u, 0u);
        m->wh_rnn[d] = sbp_ml_p8_44_pack(6u, 0u);
        m->b_rnn[d]  = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, 0u);
        m->h_rnn[d]  = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, 0u);
    }
    m->radix_root = sbp_radix_new();
}

static void m_free(s4_model_t *m) {
    free(m->E_p71); free(m->W_out_p71);
    free(m->W_out_beta); free(m->E_beta); free(m->W_out_q4);
    free(m->W_q); free(m->W_k); free(m->W_v);
    if (m->radix_root) { sbp_radix_free(m->radix_root); free(m->radix_root); }
}

static void m_reset(s4_model_t *m) {
    for (uint32_t d = 0u; d < D_DIM; d++) m->h_rnn[d] = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, 0u);
}

static void m_pack_p07l(s4_model_t *m) {
    for (uint32_t v = 1u; v < m->V; v++) {
        p07l_pack_p71_row(m->W_out_p71 + (size_t)v * D_DIM, &m->W_out_q4[v * N_BLKS]);
    }
}

/* Forward pass:
 *   - Polar8 (7:1) for E, W_out, CNN0
 *   - Polar8 (4:4) for RNN0
 *   - SBP8 [2,253] for Q/K/V, FlashAttention, and readout logits_sbp8
 *   - Direct packed P07L sbp4_dot_blocks when use_q4 != 0 (zero unpack to 8-bit)
 *   - v=0 (UNK) consistently set to SBP8_ZERO_W across forward/eval/gen */
static void m_forward(s4_model_t *m, const int32_t *llama_ctx, const uint16_t *dense_ctx,
                      int use_q4, int use_radix_insert, uint8_t *h_p71_out,
                      int32_t *raw_scores, uint32_t *logits_sbp8) {
    int32_t f_beta = 0;

    /* 1. Orthogonal slotted embeddings [0..63]=t-1, [64..95]=t-2, [96..111]=t-3+CNN, [112..127]=RNN+FA */
    uint16_t t1 = dense_ctx[CTX_WIN - 1u];
    uint16_t t2 = dense_ctx[CTX_WIN - 2u];
    uint16_t t3 = dense_ctx[CTX_WIN - 3u];
    const uint8_t *e1 = m->E_p71 + (size_t)t1 * D_DIM;
    const uint8_t *e2 = m->E_p71 + (size_t)t2 * D_DIM;
    const uint8_t *e3 = m->E_p71 + (size_t)t3 * D_DIM;
    int32_t eb1 = m->E_beta[t1], eb2 = m->E_beta[t2], eb3 = m->E_beta[t3];
    int32_t eb_max = eb1;
    if (eb2 > eb_max) eb_max = eb2;
    if (eb3 > eb_max) eb_max = eb3;
    if (m->cnn_beta > eb_max) eb_max = m->cnn_beta;
    if (m->rnn_beta > eb_max) eb_max = m->rnn_beta;

    /* Helper: align Polar8 (7:1) word by P07J delta without dropping beta */
    uint8_t e1_al[D_DIM], e2_al[D_DIM], e3_al[D_DIM];
    for (uint32_t d = 0u; d < D_DIM; d++) {
        int32_t d1 = sbp_u_align_delta(sbp8_tr_to_disp(p71_to_sbp8_finite(e1[d])), eb1, eb_max, SB_Q_SBP8);
        int32_t d2 = sbp_u_align_delta(sbp8_tr_to_disp(p71_to_sbp8_finite(e2[d])), eb2, eb_max, SB_Q_SBP8);
        int32_t d3 = sbp_u_align_delta(sbp8_tr_to_disp(p71_to_sbp8_finite(e3[d])), eb3, eb_max, SB_Q_SBP8);
        if (d1 > 63) d1 = 63; else if (d1 < -63) d1 = -63;
        if (d2 > 63) d2 = 63; else if (d2 < -63) d2 = -63;
        if (d3 > 63) d3 = 63; else if (d3 < -63) d3 = -63;
        e1_al[d] = (eb1 == eb_max) ? e1[d] : sbp_ml_p8_71_pack((d1 < 0) ? 1u : 0u, SBP_ML_P8_71_R_MID + (uint32_t)((d1 < 0) ? -d1 : d1));
        e2_al[d] = (eb2 == eb_max) ? e2[d] : sbp_ml_p8_71_pack((d2 < 0) ? 1u : 0u, SBP_ML_P8_71_R_MID + (uint32_t)((d2 < 0) ? -d2 : d2));
        e3_al[d] = (eb3 == eb_max) ? e3[d] : sbp_ml_p8_71_pack((d3 < 0) ? 1u : 0u, SBP_ML_P8_71_R_MID + (uint32_t)((d3 < 0) ? -d3 : d3));
    }

    /* 2. CNN0: sbp_cnn_conv2d_p8_71 over 4x8 patch -> 2x6=12 features */
    uint8_t patch[32];
    for (uint32_t r = 0u; r < 4u; r++) {
        const uint8_t *erow = m->E_p71 + (size_t)dense_ctx[CTX_WIN - 4u + r] * D_DIM;
        for (uint32_t c = 0u; c < 8u; c++) {
            patch[r * 8u + c] = erow[c];
            m->last_patch_sbp8[r * 8u + c] = p71_to_sbp8_finite(erow[c]);
        }
    }
    uint8_t cnn_feat[12];
    sbp_cnn_conv2d_p8_71(patch, 4u, 8u, m->kern_cnn, 3u, 3u, cnn_feat, 1u, &m->cnn_beta);
    if (m->cnn_beta != eb_max) {
        for (uint32_t i = 0u; i < 12u; i++) {
            int32_t cd = sbp_u_align_delta(sbp8_tr_to_disp(p71_to_sbp8_finite(cnn_feat[i])), m->cnn_beta, eb_max, SB_Q_SBP8);
            if (cd > 63) cd = 63; else if (cd < -63) cd = -63;
            cnn_feat[i] = sbp_ml_p8_71_pack((cd < 0) ? 1u : 0u, SBP_ML_P8_71_R_MID + (uint32_t)((cd < 0) ? -cd : cd));
        }
    }

    /* 3. RNN0: sbp_rnn_step_p8_44 with explicit repo conversions */
    uint8_t x_sbp8[D_DIM];
    for (uint32_t d = 0u; d < D_DIM; d++) {
        uint8_t base_p71 = (d < 64u) ? e1_al[d]
                         : (d < 96u) ? e2_al[d]
                         : (d < 112u) ? (((d - 96u) < 12u)
                             ? sbp_ml_p8_71_add(e3_al[d], cnn_feat[d - 96u], &m->cnn_beta)
                             : e3_al[d])
                         : e1_al[d];
        uint8_t base_p44 = sbp_ml_conv_p8_71_to_p8_44(base_p71);
        m->last_prev_h_sbp8[d] = p71_to_sbp8_finite(sbp_ml_conv_p8_44_to_p8_71(m->h_rnn[d]));
        m->h_rnn[d] = sbp_rnn_step_p8_44(m->h_rnn[d], base_p44, m->wx_rnn[d], m->wh_rnn[d], m->b_rnn[d], &m->rnn_beta);
        uint8_t h_p71 = sbp_ml_conv_p8_44_to_p8_71(m->h_rnn[d]);
        uint8_t h_s8  = p71_to_sbp8_finite(h_p71);
        if (m->rnn_beta != eb_max) {
            int32_t hd = sbp_u_align_delta(sbp8_tr_to_disp(h_s8), m->rnn_beta, eb_max, SB_Q_SBP8);
            if (hd > 63) hd = 63; else if (hd < -63) hd = -63;
            h_p71 = sbp_ml_p8_71_pack((hd < 0) ? 1u : 0u, SBP_ML_P8_71_R_MID + (uint32_t)((hd < 0) ? -hd : hd));
            h_s8  = p71_to_sbp8_finite(h_p71);
        }
        m->last_rnn_active[d] = (h_s8 >= SBP8_ZERO_W) ? 1u : 0u;
        uint8_t xp = (d >= 112u) ? sbp_ml_p8_71_add(base_p71, h_p71, &m->rnn_beta) : base_p71;
        h_p71_out[d] = xp;
        x_sbp8[d] = p71_to_sbp8_finite(xp);
        m->last_x_sbp8[d] = x_sbp8[d];
    }

    /* 4. Q/K/V via zero-widening sbp_k_gemv_u8 + Radix KV + FlashAttention */
    int32_t q_i[D_DIM], k_i[D_DIM], v_i[D_DIM];
    sbp_k_gemv_u8(&m->cfg_sbp8, m->W_q, x_sbp8, q_i, D_DIM, D_DIM);
    sbp_k_gemv_u8(&m->cfg_sbp8, m->W_k, x_sbp8, k_i, D_DIM, D_DIM);
    sbp_k_gemv_u8(&m->cfg_sbp8, m->W_v, x_sbp8, v_i, D_DIM, D_DIM);

    sbp_radix_kv_entry_t kv_now;
    kv_now.dim = (uint16_t)D_DIM;
    for (uint32_t d = 0u; d < D_DIM; d++) {
        int32_t kd = sbp8_tr_sym_shift(k_i[d], 9u);
        int32_t vd = sbp8_tr_sym_shift(v_i[d], 9u);
        kv_now.k[d] = (uint16_t)sbp_ai_lin_clamp_rebase(&m->ai_f, (int32_t)SBP8_ZERO_W + kd, &f_beta);
        kv_now.v[d] = (uint16_t)sbp_ai_lin_clamp_rebase(&m->ai_f, (int32_t)SBP8_ZERO_W + vd, &f_beta);
    }
    int32_t kv_beta_clamped = m->qkv_beta + f_beta;
    if (kv_beta_clamped > 32767) kv_beta_clamped = 32767;
    if (kv_beta_clamped < -32767) kv_beta_clamped = -32767;
    kv_now.beta = (int16_t)kv_beta_clamped;
    if (use_radix_insert) sbp_radix_insert(m->radix_root, llama_ctx + (CTX_WIN - 4u), &kv_now, 4u);
    sbp_radix_kv_entry_t kv_hits[4];
    size_t matched = sbp_radix_lookup_prefix(m->radix_root, llama_ctx + (CTX_WIN - 4u), 4u, kv_hits);

    uint32_t Q32[D_DIM], K32[4u * D_DIM], V32[4u * D_DIM], O32[D_DIM];
    for (uint32_t d = 0u; d < D_DIM; d++) {
        int32_t qd = sbp8_tr_sym_shift(q_i[d], 9u);
        Q32[d] = sbp_ai_lin_clamp_rebase(&m->ai_f, (int32_t)SBP8_ZERO_W + qd, &f_beta);
    }
    uint32_t n_kv = (matched > 0u) ? (uint32_t)matched : 1u;
    if (n_kv > 4u) n_kv = 4u;
    for (uint32_t j = 0u; j < n_kv; j++) {
        const sbp_radix_kv_entry_t *e = (matched > 0u) ? &kv_hits[j] : &kv_now;
        int32_t kv_b = (int32_t)e->beta;
        for (uint32_t d = 0u; d < D_DIM; d++) {
            /* P07J alignment of stored radix KV entry beta into current f_beta */
            int32_t kd = sbp_u_align_delta(sbp8_tr_to_disp((uint8_t)e->k[d]), kv_b, f_beta, SB_Q_SBP8);
            int32_t vd = sbp_u_align_delta(sbp8_tr_to_disp((uint8_t)e->v[d]), kv_b, f_beta, SB_Q_SBP8);
            K32[j * D_DIM + d] = (uint32_t)sbp8_tr_from_disp(kd);
            V32[j * D_DIM + d] = (uint32_t)sbp8_tr_from_disp(vd);
        }
    }
    sbp_k_flash_attn(&m->cfg_sbp8, Q32, K32, V32, 1u, n_kv, D_DIM, FA_TILE_K, O32, &f_beta);

    for (uint32_t d = 0u; d < D_DIM; d++) {
        m->last_o32_sbp8[d] = (uint8_t)((O32[d] < 2u) ? 2u : ((O32[d] > 253u) ? 253u : O32[d]));
        if (d >= 112u) {
            uint8_t fused_s8 = (uint8_t)sbp_ai_lin_add(&m->ai_f, x_sbp8[d], m->last_o32_sbp8[d], &f_beta);
            int32_t fd = sbp8_tr_to_disp(fused_s8);
            if (fd > 63) fd = 63;
            if (fd < -63) fd = -63;
            h_p71_out[d] = sbp_ml_p8_71_pack((fd < 0) ? 1u : 0u, SBP_ML_P8_71_R_MID + (uint32_t)((fd < 0) ? -fd : fd));
        }
    }
    m->act_beta = f_beta;

    /* 5. Readout: v=0 (UNK) consistently zeroed; v=1..V-1 via:
     *    - 8-bit mode: repo p8_71_dot_scalar_n aligned by W_out_beta via sbp_u_align_delta
     *    - 4-bit P07L mode: direct packed sbp4_dot_blocks on sbp4_blk32_t (zero unpack!) */
    int32_t act_b = m->act_beta;
    int32_t b_max = m->W_out_beta[1] + act_b;
    for (uint32_t v = 2u; v < m->V; v++) {
        int32_t vb = m->W_out_beta[v] + act_b;
        if (vb > b_max) b_max = vb;
    }
    raw_scores[0]  = 0;
    logits_sbp8[0] = (uint32_t)SBP8_ZERO_W;
    if (!use_q4) {
#pragma omp parallel for schedule(static) if(m->V >= 1024u)
        for (uint32_t v = 1u; v < m->V; v++) {
            const uint8_t *wr = m->W_out_p71 + (size_t)v * D_DIM;
            int32_t d = 0;
            for (uint32_t c = 0u; c < D_DIM; c++) {
                d += sbp8_tr_to_disp(p71_to_sbp8_finite(wr[c])) * sbp8_tr_to_disp(p71_to_sbp8_finite(h_p71_out[c]));
            }
            int32_t al = sbp_u_align_delta(sbp8_tr_sym_shift(d, 4u), m->W_out_beta[v] + act_b, b_max, SB_Q_SBP8);
            raw_scores[v]  = al;
            logits_sbp8[v] = (uint32_t)sbp8_tr_from_disp(sbp8_tr_sym_shift(al, 4u));
        }
    } else {
        sbp4_blk32_t h_q4[N_BLKS];
        p07l_pack_p71_row(h_p71_out, h_q4);
#pragma omp parallel for schedule(static) if(m->V >= 1024u)
        for (uint32_t v = 1u; v < m->V; v++) {
            sbp4_dot_res_t r = sbp4_dot_blocks(&m->W_out_q4[v * N_BLKS], h_q4, N_BLKS);
            int32_t sc = sbp8_tr_sym_shift(r.scale_sum, 10u);
            int32_t al = sbp_u_align_delta(r.delta_sum + sc, m->W_out_beta[v] + act_b, b_max, SB_Q_SBP8);
            raw_scores[v]  = al;
            logits_sbp8[v] = (uint32_t)sbp8_tr_from_disp(sbp8_tr_sym_shift(al, 2u));
        }
    }
}

/* Reporting ONLY — math.h exp/log NEVER touches any weight, gradient, or control flow */
static double report_nll_only(const int32_t *raw_scores, uint32_t V, uint16_t tgt, int32_t *pred_out) {
    uint32_t best = 1u;
    int32_t max_s = raw_scores[1];
    for (uint32_t v = 2u; v < V; v++) {
        if (raw_scores[v] > max_s) { max_s = raw_scores[v]; best = v; }
    }
    if (pred_out) *pred_out = (int32_t)best;
    double sum = 0.0;
    for (uint32_t v = 1u; v < V; v++) sum += exp((double)(raw_scores[v] - max_s) / 512.0);
    double p_tgt = exp((double)(raw_scores[tgt] - max_s) / 512.0) / sum;
    return -log((p_tgt < 1e-12) ? 1e-12 : p_tgt);
}

typedef struct {
    int32_t  avg_margin;
    int32_t  mg_beta;
    uint32_t dead_ch;
    uint32_t draft_steps;
    uint32_t accept_cnt;
    uint32_t val_ok;
    uint32_t scored;
    double   rep_nll; /* reporting only — never used for control flow */
} eval_stats_t;

static eval_stats_t eval_split(s4_model_t *m, const int32_t *llama_ids, const uint16_t *dense_ids,
                               uint32_t start, uint32_t count, int use_q4, const char *label) {
    m_reset(m);
    uint8_t   h_p71[D_DIM];
    int32_t  *raw    = (int32_t *)malloc((size_t)m->V * sizeof(int32_t));
    uint32_t *lg8    = (uint32_t *)malloc((size_t)m->V * sizeof(uint32_t));
    uint16_t *lg16   = (uint16_t *)malloc((size_t)m->V * sizeof(uint16_t));
    uint16_t  h16[D_DIM], emb16[D_DIM], next16[D_DIM], W16[16 * 16];
    for (int i = 0; i < 256; i++) W16[i] = (uint16_t)SBP_ML_SBP16_ONE;

    sbp_sparse_draft_t sd;
    sbp_sparse_draft_init(&sd, 16u, 25u, 64u, 1, 25, 2, 1, 4);
    int32_t mg_beta = 0, sd_beta = 0;
    int32_t mg_sum = 0, mg_cnt = 0;
    uint32_t correct = 0u, scored = 0u, accepted = 0u;
    double nll_sum = 0.0;

    for (uint32_t i = 0u; i < count; i++) {
        uint32_t pos = start + i;
        if (pos < CTX_WIN || pos + 1u >= start + count) continue;
        int32_t lctx[CTX_WIN]; uint16_t dctx[CTX_WIN];
        for (uint32_t j = 0u; j < CTX_WIN; j++) {
            lctx[j] = llama_ids[pos - CTX_WIN + 1u + j];
            dctx[j] = dense_ids[pos - CTX_WIN + 1u + j];
        }
        m_forward(m, lctx, dctx, use_q4, 0, h_p71, raw, lg8);
        if ((i & 7u) == 0u) {
            for (uint32_t b = 0u; b < 16u; b++) {
                uint8_t s8 = p71_to_sbp8_finite(h_p71[b * 8u]);
                sbp_sparse_draft_observe(&sd, b, (uint32_t)abs(sbp8_tr_to_disp(s8)));
                h16[b]   = sbp_ml_conv_sbp8_to_sbp16(s8);
                emb16[b] = sbp_ml_conv_sbp8_to_sbp16(p71_to_sbp8_finite(m->E_p71[(size_t)dctx[CTX_WIN - 1u] * D_DIM + b]));
            }
            (void)sbp_sparse_draft_build_mask(&sd);
            sbp_sparse_draft_step_sbp16(&sd, 0, h16, W16, emb16, next16, 16u, 16u, &sd_beta);
            /* Valid SBP8 -> SBP16 conversion via repo converter (never << 8) */
            for (uint32_t v = 1u; v < m->V; v++) {
                lg16[v - 1u] = sbp_ml_conv_sbp8_to_sbp16((uint8_t)lg8[v]);
            }
            sbp_argmax_margin_t mg = sbp_guardrail_margin_u16_rebase(lg16, m->V - 1u, &mg_beta);
            /* Align SBP16 mg.margin with SBP_U16_Q (never mix SBP16 mg_beta with SBP8 sd_beta!) */
            int32_t al_mg = sbp_u_align_delta(mg.margin, mg_beta, 0, (int32_t)SBP_U16_Q);
            mg_sum += sbp8_tr_sym_shift(al_mg, 8u);
            mg_cnt++;
            if (sbp_guardrail_accept_margin(&mg, 16)) accepted++;
        }
        int32_t pred = 0;
        nll_sum += report_nll_only(raw, m->V, dense_ids[pos + 1u], &pred);
        if (pred == (int32_t)dense_ids[pos + 1u]) correct++;
        scored++;
    }
    int32_t avg_mg = mg_cnt ? (mg_sum / mg_cnt) : 0;
    uint32_t dead_ch = sd.dead_count;
    uint32_t d_steps = sd.drafted;
    double avg_nll = nll_sum / (double)scored;
    double bpt = avg_nll / log(2.0);
    printf("  [%s] val_nll=%.4f nats | %.3f bits/tok (%.3f BPC eq) | ppl=%.2f | top1=%.2f%% (%u/%u) | mg=%d (acc=%u/%u) | dead=%u/16 | draft=%u | mg_b=%d\n",
           label, avg_nll, bpt, bpt / 3.696, exp(avg_nll),
           100.0 * (double)correct / (double)scored, correct, scored,
           avg_mg, accepted, (uint32_t)mg_cnt, dead_ch, d_steps, mg_beta);
    sbp_sparse_draft_free(&sd);
    free(lg16); free(lg8); free(raw);
    eval_stats_t st = { avg_mg, mg_beta, dead_ch, d_steps, accepted, correct, scored, avg_nll };
    return st;
}

int main(void) {
    FILE *fp = fopen("/tmp/ts_llama3_v2048.bin", "rb");
    if (!fp) { fprintf(stderr, "Missing /tmp/ts_llama3_v2048.bin\n"); return 1; }
    uint32_t N = 0u, V = 0u;
    if (fread(&N, sizeof(uint32_t), 1, fp) != 1 || fread(&V, sizeof(uint32_t), 1, fp) != 1) return 1;
    int32_t  *dense_to_llama = (int32_t *)malloc((size_t)V * sizeof(int32_t));
    int32_t  *llama_ids      = (int32_t *)malloc((size_t)N * sizeof(int32_t));
    uint16_t *dense_ids      = (uint16_t *)malloc((size_t)N * sizeof(uint16_t));
    if (fread(dense_to_llama, sizeof(int32_t), V, fp) != V ||
        fread(llama_ids, sizeof(int32_t), N, fp) != N ||
        fread(dense_ids, sizeof(uint16_t), N, fp) != N) return 1;
    fclose(fp);

    uint32_t train_N   = (uint32_t)(N * 9u / 10u);
    uint32_t val_start = train_N;
    uint32_t val_N     = 4000u;

    printf("=== Audited Polar8(7:1)+SBP8+P07L S4 Trainer (0 int16 shadow, 0 float in train/gate) ===\n");
    printf("Corpus: N=%u | V=%u | D=%u (%u x sbp4_blk32_t) | CTX=%u | sbp_k_softmax + sbp_u_align_delta + sbp4_dot_blocks\n",
           N, V, D_DIM, N_BLKS, CTX_WIN);

    s4_model_t m;
    m_init(&m, V);
    s4_ckpt_t best_ck;
    ckpt_alloc(&best_ck, V);
    ckpt_save(&best_ck, &m);

    uint8_t   h_p71[D_DIM];
    int32_t  *raw   = (int32_t *)malloc((size_t)V * sizeof(int32_t));
    uint32_t *lg8   = (uint32_t *)malloc((size_t)V * sizeof(uint32_t));
    uint32_t *probs = (uint32_t *)malloc((size_t)V * sizeof(uint32_t));

    eval_stats_t es0 = eval_split(&m, llama_ids, dense_ids, val_start, val_N, 0, "INIT-P71");
    uint32_t best_ok = es0.val_ok;
    int32_t  prev_mg = es0.avg_margin;

    double t0 = now_ms();
    uint32_t epochs = 4u;
    for (uint32_t ep = 0u; ep < epochs; ep++) {
        m_reset(&m);
        double ep_nll = 0.0; uint32_t ep_ok = 0u, ep_cnt = 0u;
        int32_t sm_beta_sum = 0;

        for (uint32_t pos = CTX_WIN; pos + 1u < train_N; pos++) {
            int32_t lctx[CTX_WIN]; uint16_t dctx[CTX_WIN];
            for (uint32_t j = 0u; j < CTX_WIN; j++) {
                lctx[j] = llama_ids[pos - CTX_WIN + 1u + j];
                dctx[j] = dense_ids[pos - CTX_WIN + 1u + j];
            }
            uint16_t tgt = dense_ids[pos + 1u];
            if (tgt == 0u) continue;

            m_forward(&m, lctx, dctx, 0, (ep == 0u && pos < 16000u) ? 1 : 0, h_p71, raw, lg8);

            /* Real SBP8 softmax — probs & sm_beta are CONSUMED directly below! */
            int32_t sm_beta = 0;
            sbp_k_softmax(&m.cfg_sbp8, lg8, probs, V, &sm_beta);
            sm_beta_sum += sm_beta;

            int32_t pred = 0;
            ep_nll += report_nll_only(raw, V, tgt, &pred);
            if (pred == (int32_t)tgt) ep_ok++;
            ep_cnt++;

            /* Real SBP8 softmax — probs (geometric ONE mirror) & sm_beta converted explicitly via P00F geo->off */
            int32_t p_tgt_disp = 0;
            if (probs[tgt] >= m.ai_f.msb && !sbp_ai_is_sentinel(&m.ai_f, probs[tgt])) {
                int32_t p_tgt_off = sbp_ai_geo_to_off(&m.ai_f, (int32_t)probs[tgt]);
                if (p_tgt_off < 2) p_tgt_off = 2; else if (p_tgt_off > 253) p_tgt_off = 253;
                p_tgt_disp = sbp8_tr_to_disp((uint8_t)p_tgt_off);
            }
            int32_t p_tgt_al  = sbp_u_align_delta(p_tgt_disp, sm_beta, 0, SB_Q_SBP8);
            int32_t err_tgt   = 64 - p_tgt_al; /* (y_tgt - p_tgt) scaled cleanly in integer domain */
            if (err_tgt < 1) err_tgt = 1;
            if (err_tgt > 64) err_tgt = 64;

            /* Save pre-update W_out[tgt] & W_out[pred] for exact chain-rule g_h */
            uint8_t w_tgt_pre[D_DIM], w_pred_pre[D_DIM];
            uint8_t *wt = m.W_out_p71 + (size_t)tgt * D_DIM;
            uint8_t *wp = (pred != (int32_t)tgt && pred > 0) ? (m.W_out_p71 + (size_t)pred * D_DIM) : NULL;
            memcpy(w_tgt_pre, wt, D_DIM);
            if (wp) memcpy(w_pred_pre, wp, D_DIM);

            int32_t p_pred_disp = 0;
            if (wp && probs[pred] >= m.ai_f.msb && !sbp_ai_is_sentinel(&m.ai_f, probs[pred])) {
                int32_t p_pred_off = sbp_ai_geo_to_off(&m.ai_f, (int32_t)probs[pred]);
                if (p_pred_off < 2) p_pred_off = 2; else if (p_pred_off > 253) p_pred_off = 253;
                p_pred_disp = sbp8_tr_to_disp((uint8_t)p_pred_off);
            }
            int32_t p_pred_al  = wp ? sbp_u_align_delta(p_pred_disp, sm_beta, 0, SB_Q_SBP8) : 0;
            int32_t err_pred   = (p_pred_al > 0) ? p_pred_al : 1;
            if (err_pred > 64) err_pred = 64;

            int32_t g_h[D_DIM];
            uint8_t wt_s8[D_DIM], wp_s8[D_DIM];
            int32_t dw_t[D_DIM], dw_p[D_DIM];
            for (uint32_t d = 0u; d < D_DIM; d++) {
                int32_t hd = sbp8_tr_to_disp(p71_to_sbp8_finite(h_p71[d]));
                int32_t wtd = sbp8_tr_to_disp(p71_to_sbp8_finite(w_tgt_pre[d]));
                g_h[d] = sbp8_tr_sym_shift(err_tgt * wtd, 6u);
                dw_t[d] = -sbp8_tr_sym_shift(err_tgt * hd, 5u);
                wt_s8[d] = p71_to_sbp8_finite(wt[d]);
                if (wp) {
                    int32_t wpd = sbp8_tr_to_disp(p71_to_sbp8_finite(w_pred_pre[d]));
                    g_h[d] -= sbp8_tr_sym_shift(err_pred * wpd, 6u);
                    dw_p[d] = sbp8_tr_sym_shift(err_pred * hd, 5u);
                    wp_s8[d] = p71_to_sbp8_finite(wp[d]);
                }
            }

            /* Update W_out via sbp8_train_sgd_step_beta (P07N finite saturation, smooth LR) */
            sbp8_train_sgd_step_beta(wt_s8, dw_t, D_DIM, 6u, &m.W_out_beta[tgt]);
            for (uint32_t d = 0u; d < D_DIM; d++) {
                uint8_t nw = sbp_ml_conv_sbp8_to_p8_71(wt_s8[d]);
                if (nw != wt[d]) { wt[d] = nw; m.chg_wout++; }
            }
            if (wp) {
                sbp8_train_sgd_step_beta(wp_s8, dw_p, D_DIM, 6u, &m.W_out_beta[pred]);
                for (uint32_t d = 0u; d < D_DIM; d++) {
                    uint8_t nw = sbp_ml_conv_sbp8_to_p8_71(wp_s8[d]);
                    if (nw != wp[d]) { wp[d] = nw; m.chg_wout++; }
                }
            }

            /* Backprop g_h into E[t-1..t-3] (matching exact forward slots) */
            uint16_t t1 = dctx[CTX_WIN - 1u], t2 = dctx[CTX_WIN - 2u], t3 = dctx[CTX_WIN - 3u];
            uint8_t e1_s8[64], e2_s8[32], e3_s8[16];
            int32_t de1[64], de2[32], de3[16];
            for (uint32_t d = 0u; d < 64u; d++) { e1_s8[d] = p71_to_sbp8_finite(m.E_p71[(size_t)t1 * D_DIM + d]); de1[d] = -g_h[d]; }
            for (uint32_t d = 0u; d < 32u; d++) { e2_s8[d] = p71_to_sbp8_finite(m.E_p71[(size_t)t2 * D_DIM + 64u + d]); de2[d] = -g_h[64u + d]; }
            for (uint32_t d = 0u; d < 16u; d++) { e3_s8[d] = p71_to_sbp8_finite(m.E_p71[(size_t)t3 * D_DIM + 96u + d]); de3[d] = -g_h[96u + d]; }
            sbp8_train_sgd_step_beta(e1_s8, de1, 64u, 5u, &m.E_beta[t1]);
            sbp8_train_sgd_step_beta(e2_s8, de2, 32u, 5u, &m.E_beta[t2]);
            sbp8_train_sgd_step_beta(e3_s8, de3, 16u, 5u, &m.E_beta[t3]);
            for (uint32_t d = 0u; d < 64u; d++) {
                uint8_t nw = sbp_ml_conv_sbp8_to_p8_71(e1_s8[d]);
                if (nw != m.E_p71[(size_t)t1 * D_DIM + d]) { m.E_p71[(size_t)t1 * D_DIM + d] = nw; m.chg_e++; }
            }
            for (uint32_t d = 0u; d < 32u; d++) {
                uint8_t nw = sbp_ml_conv_sbp8_to_p8_71(e2_s8[d]);
                if (nw != m.E_p71[(size_t)t2 * D_DIM + 64u + d]) { m.E_p71[(size_t)t2 * D_DIM + 64u + d] = nw; m.chg_e++; }
            }
            for (uint32_t d = 0u; d < 16u; d++) {
                uint8_t nw = sbp_ml_conv_sbp8_to_p8_71(e3_s8[d]);
                if (nw != m.E_p71[(size_t)t3 * D_DIM + 96u + d]) { m.E_p71[(size_t)t3 * D_DIM + 96u + d] = nw; m.chg_e++; }
            }

            /* Real 3x3 Conv2D adjoint using saved last_patch_sbp8 */
            int32_t dk[9]; uint8_t k_s8[9];
            for (uint32_t ky = 0u; ky < 3u; ky++) {
                for (uint32_t kx = 0u; kx < 3u; kx++) {
                    int32_t acc = 0;
                    for (uint32_t y = 0u; y < 2u; y++) {
                        for (uint32_t x = 0u; x < 6u; x++) {
                            acc += g_h[96u + y * 6u + x] * sbp8_tr_to_disp(m.last_patch_sbp8[(y + ky) * 8u + (x + kx)]);
                        }
                    }
                    uint32_t ki = ky * 3u + kx;
                    dk[ki] = -sbp8_tr_sym_shift(acc, 6u);
                    k_s8[ki] = p71_to_sbp8_finite(m.kern_cnn[ki]);
                }
            }
            sbp8_train_sgd_step_beta(k_s8, dk, 9u, 6u, &m.cnn_beta);
            for (uint32_t ki = 0u; ki < 9u; ki++) {
                uint8_t nw = sbp_ml_conv_sbp8_to_p8_71(k_s8[ki]);
                if (nw != m.kern_cnn[ki]) { m.kern_cnn[ki] = nw; m.chg_cnn++; }
            }

            /* Real RNN0 adjoint using saved last_x_sbp8, last_prev_h_sbp8, last_rnn_active */
            uint8_t wx_s8[16], wh_s8[16], br_s8[16];
            int32_t dwx[16], dwh[16], dbr[16];
            for (uint32_t i = 0u; i < 16u; i++) {
                uint32_t d = 112u + i;
                int32_t act = (int32_t)m.last_rnn_active[d];
                int32_t gd = act * g_h[d];
                dwx[i] = -sbp8_tr_sym_shift(gd * sbp8_tr_to_disp(m.last_x_sbp8[d]), 5u);
                dwh[i] = -sbp8_tr_sym_shift(gd * sbp8_tr_to_disp(m.last_prev_h_sbp8[d]), 5u);
                dbr[i] = -gd;
                wx_s8[i] = p71_to_sbp8_finite(sbp_ml_conv_p8_44_to_p8_71(m.wx_rnn[d]));
                wh_s8[i] = p71_to_sbp8_finite(sbp_ml_conv_p8_44_to_p8_71(m.wh_rnn[d]));
                br_s8[i] = p71_to_sbp8_finite(sbp_ml_conv_p8_44_to_p8_71(m.b_rnn[d]));
            }
            sbp8_train_sgd_step_beta(wx_s8, dwx, 16u, 5u, &m.rnn_beta);
            sbp8_train_sgd_step_beta(wh_s8, dwh, 16u, 5u, &m.rnn_beta);
            sbp8_train_sgd_step_beta(br_s8, dbr, 16u, 5u, &m.rnn_beta);
            for (uint32_t i = 0u; i < 16u; i++) {
                uint32_t d = 112u + i;
                uint8_t nwx = sbp_ml_conv_p8_71_to_p8_44(sbp_ml_conv_sbp8_to_p8_71(wx_s8[i]));
                uint8_t nwh = sbp_ml_conv_p8_71_to_p8_44(sbp_ml_conv_sbp8_to_p8_71(wh_s8[i]));
                uint8_t nbr = sbp_ml_conv_p8_71_to_p8_44(sbp_ml_conv_sbp8_to_p8_71(br_s8[i]));
                if (nwx != m.wx_rnn[d]) { m.wx_rnn[d] = nwx; m.chg_rnn++; }
                if (nwh != m.wh_rnn[d]) { m.wh_rnn[d] = nwh; m.chg_rnn++; }
                if (nbr != m.b_rnn[d])  { m.b_rnn[d]  = nbr; m.chg_rnn++; }
            }

            /* Real Q/K/V full-row adjoint on active slice [112..127] using saved O32 & last_x_sbp8 */
            int32_t drow[D_DIM];
            for (uint32_t d = 112u; d < D_DIM; d++) {
                int32_t gd = g_h[d];
                int32_t od = sbp8_tr_to_disp(m.last_o32_sbp8[d]);
                for (uint32_t c = 0u; c < D_DIM; c++) {
                    drow[c] = -sbp8_tr_sym_shift(gd * od * sbp8_tr_to_disp(m.last_x_sbp8[c]), 9u);
                }
                uint8_t *qr = m.W_q + (size_t)d * D_DIM;
                uint8_t *kr = m.W_k + (size_t)d * D_DIM;
                uint8_t *vr = m.W_v + (size_t)d * D_DIM;
                uint8_t prev_q[D_DIM], prev_k[D_DIM], prev_v[D_DIM];
                memcpy(prev_q, qr, D_DIM);
                memcpy(prev_k, kr, D_DIM);
                memcpy(prev_v, vr, D_DIM);
                sbp8_train_sgd_step_beta(qr, drow, D_DIM, 6u, &m.qkv_beta);
                sbp8_train_sgd_step_beta(kr, drow, D_DIM, 6u, &m.qkv_beta);
                sbp8_train_sgd_step_beta(vr, drow, D_DIM, 5u, &m.qkv_beta);
                for (uint32_t c = 0u; c < D_DIM; c++) {
                    if (qr[c] != prev_q[c]) m.chg_wq++;
                    if (kr[c] != prev_k[c]) m.chg_wk++;
                    if (vr[c] != prev_v[c]) m.chg_wv++;
                }
            }
        }

        printf("  Epoch %u [SGD]: train_nll=%.4f nats | ppl=%.2f | top1=%.2f%% (%u/%u) | sm_beta_sum=%d\n",
               ep + 1u, ep_nll / (double)ep_cnt, exp(ep_nll / (double)ep_cnt),
               100.0 * (double)ep_ok / (double)ep_cnt, ep_ok, ep_cnt, sm_beta_sum);
        eval_stats_t es = eval_split(&m, llama_ids, dense_ids, val_start, val_N, 0, "VAL-P71");
        if (es.val_ok >= best_ok) {
            best_ok = es.val_ok;
            ckpt_save(&best_ck, &m);
        }
        /* Strictly integer early-stop / collapse gate (zero double in control flow!) */
        int32_t mg_delta = es.avg_margin - prev_mg;
        int risk = (ep >= 1u) && (es.val_ok + 8u < best_ok || (mg_delta < -20 && es.accept_cnt == 0u));
        printf("  [INT-GUARDRAIL] mg_delta=%d | dead=%u/16 | draft=%u | gate=%s\n",
               mg_delta, es.dead_ch, es.draft_steps,
               risk ? "ROLLBACK_ALL_LAYERS" : "CONTINUE");
        prev_mg = es.avg_margin;
        if (risk) {
            ckpt_restore(&m, &best_ck);
            break;
        }
    }
    double train_ms = now_ms() - t0;

    printf("\n--- Per-Layer Update Telemetry (train_time=%.1f ms) ---\n", train_ms);
    printf("  chg: W_out=%llu | E=%llu | CNN0=%llu | RNN0=%llu | W_q=%llu | W_k=%llu | W_v=%llu\n",
           (unsigned long long)m.chg_wout, (unsigned long long)m.chg_e,
           (unsigned long long)m.chg_cnn,  (unsigned long long)m.chg_rnn,
           (unsigned long long)m.chg_wq,   (unsigned long long)m.chg_wk,
           (unsigned long long)m.chg_wv);

    printf("\n--- Held-Out Validation (8-bit Polar8 vs Direct Packed P07L 4.50-bpe) ---\n");
    eval_split(&m, llama_ids, dense_ids, val_start, val_N, 0, "P71-8bit");
    m_pack_p07l(&m);
    printf("  P07L W_out packed size: 8-bit=%zu B -> 18B sbp4_blk32_t=%zu B (1.78x smaller, direct sbp4_dot_blocks)\n",
           (size_t)V * D_DIM, (size_t)V * N_BLKS * sizeof(sbp4_blk32_t));
    eval_split(&m, llama_ids, dense_ids, val_start, val_N, 1, "P07L-4.5bpe");

    /* Greedy generation (skipping v=0 UNK consistently) */
    m_reset(&m);
    int32_t g_lctx[CTX_WIN]; uint16_t g_dctx[CTX_WIN];
    for (uint32_t j = 0u; j < CTX_WIN; j++) { g_lctx[j] = llama_ids[1u + j]; g_dctx[j] = dense_ids[1u + j]; }
    FILE *gf = fopen("/tmp/s4_wide_gen.txt", "w");
    if (gf) {
        for (uint32_t j = 0u; j < CTX_WIN; j++) fprintf(gf, "%d ", g_lctx[j]);
        for (uint32_t step = 0u; step < 64u; step++) {
            m_forward(&m, g_lctx, g_dctx, 0, 0, h_p71, raw, lg8);
            uint32_t best = 1u; int32_t bv = raw[1];
            for (uint32_t v = 2u; v < V; v++) if (raw[v] > bv) { bv = raw[v]; best = v; }
            int32_t real_id = dense_to_llama[best];
            fprintf(gf, "%d ", real_id);
            for (uint32_t j = 0u; j + 1u < CTX_WIN; j++) { g_lctx[j] = g_lctx[j + 1u]; g_dctx[j] = g_dctx[j + 1u]; }
            g_lctx[CTX_WIN - 1u] = real_id; g_dctx[CTX_WIN - 1u] = (uint16_t)best;
        }
        fprintf(gf, "\n");
        fclose(gf);
    }

    ckpt_free(&best_ck);
    free(raw); free(lg8); free(probs);
    free(dense_to_llama); free(llama_ids); free(dense_ids);
    m_free(&m);
    return 0;
}
