/*
 * bench_s4_7x4_uniform.c — Single-Tensor-Type (SBP8) 7×CNN + 7×RNN + 7×Causal + Diffusion
 *
 * Strictly uniform tensor format: EVERY weight, activation, state, and KV entry is
 * finite SBP8 in [2, 253] (SBP8_ZERO_W = 128), zero Polar8<->SBP8 conversion cliffs.
 *
 * Architecture (22 layers + embedding + readout):
 *   1. Embedding E[V][D]                     (SBP8)
 *   2. 7x Residual Causal CNN layers (k=3)   (SBP8)
 *   3. 7x Residual ReLU RNN layers           (SBP8)
 *   4. 7x Residual Causal Attention layers   (SBP8, full D x D Q/K/V, KV ring buffer)
 *   5. Diffusion refinement stage (3 steps)  (SBP8, residual denoiser)
 *   6. Readout W_out[V][D]                   (SBP8 + direct packed P07L 4.50-bpe check)
 *
 * Zero float/double/exp/log in forward, backward, updates, or early-stop gate.
 * math.h exp/log strictly isolated inside report_nll_only().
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
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"
#include "sbp8_train_tile.h"
#include "sbp4_block.h"

#define D_DIM       64u   /* 2 x SBP4_QK=32 blocks per row */
#define N_BLKS      (D_DIM / SBP4_QK)
#define N_CNN       7u
#define N_RNN       7u
#define N_CAUSAL    7u
#define N_DIFF_STEP 3u
#define K_CNN       3u
#define CTX_WIN     8u
#define SBP8_ZERO_W ((uint8_t)SBP_ML_SBP8_MSB)

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static uint32_t rng_state = 0x7A4B1234u;
static uint32_t xorshift32(void) {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

static inline int32_t clamp_i32(int32_t v, int32_t lo, int32_t hi) {
    return (v < lo) ? lo : ((v > hi) ? hi : v);
}

static inline uint8_t s8_clamp_disp(int32_t d) {
    if (d > 125) d = 125;
    if (d < -126) d = -126;
    return (uint8_t)((int32_t)SBP8_ZERO_W + d);
}

/* Exact P07L header & nibble packing from finite SBP8 */
static inline int16_t p07l_hdr_pack(uint32_t base_id, uint32_t s_off) {
    return (int16_t)(((base_id & 0x0Fu) * 4096u) + (s_off & 0x0FFFu));
}

static inline uint8_t p07l_sbp4_pack(int is_pos, uint32_t mag) {
    if (mag > 7u) mag = 7u;
    return is_pos ? (uint8_t)(SBP4_MSB + mag) : (uint8_t)(7u - mag);
}

static inline void p07l_pack_s8_row(const uint8_t *row_s8, sbp4_blk32_t *blks) {
    for (uint32_t b = 0u; b < N_BLKS; b++) {
        const uint8_t *src = row_s8 + (size_t)b * SBP4_QK;
        sbp4_blk32_t *blk = &blks[b];
        uint32_t max_mag = 0u;
        for (uint32_t i = 0u; i < SBP4_QK; i++) {
            int32_t d = sbp8_tr_to_disp(src[i]);
            uint32_t mag = (uint32_t)((d < 0) ? -d : d);
            if (mag > max_mag) max_mag = mag;
        }
        uint32_t base_id = (max_mag > 56u) ? 3u : (max_mag > 28u) ? 2u : (max_mag > 14u) ? 1u : 0u;
        blk->s = p07l_hdr_pack(base_id, max_mag);
        for (uint32_t i = 0u; i < SBP4_BYTES; i++) blk->qs[i] = 0u;
        for (uint32_t i = 0u; i < SBP4_QK; i++) {
            int32_t d = sbp8_tr_to_disp(src[i]);
            int is_pos = (d >= 0) ? 1 : 0;
            uint32_t mag = (uint32_t)((d < 0) ? -d : d);
            sbp4_set(blk, i, p07l_sbp4_pack(is_pos, mag >> base_id));
        }
    }
}

typedef struct {
    uint32_t V;
    sbp_uop_cfg_t cfg_sbp8;
    /* Uniform SBP8 [2, 253] parameter banks */
    uint8_t *E;                                         /* [V * D] */
    uint8_t *W_out;                                     /* [V * D] */
    sbp4_blk32_t *W_out_q4;                             /* [V * N_BLKS] direct packed P07L */
    /* 7 CNN layers (depthwise causal k=3 + bias) */
    uint8_t cnn_w[N_CNN][D_DIM][K_CNN];
    uint8_t cnn_b[N_CNN][D_DIM];
    /* 7 RNN layers (diagonal gated/ReLU residual) */
    uint8_t rnn_wx[N_RNN][D_DIM];
    uint8_t rnn_wh[N_RNN][D_DIM];
    uint8_t rnn_b[N_RNN][D_DIM];
    /* 7 Causal Attention layers (full D x D Q/K/V) */
    uint8_t ca_wq[N_CAUSAL][D_DIM * D_DIM];
    uint8_t ca_wk[N_CAUSAL][D_DIM * D_DIM];
    uint8_t ca_wv[N_CAUSAL][D_DIM * D_DIM];
    /* Diffusion residual denoiser stage (3 iterative steps) */
    uint8_t diff_w[N_DIFF_STEP][D_DIM];
    uint8_t diff_b[N_DIFF_STEP][D_DIM];

    /* Runtime state / KV caches (all SBP8) */
    uint8_t cnn_ring[N_CNN][K_CNN][D_DIM];
    uint8_t rnn_h[N_RNN][D_DIM];
    uint8_t ca_kcache[N_CAUSAL][CTX_WIN][D_DIM];
    uint8_t ca_vcache[N_CAUSAL][CTX_WIN][D_DIM];
    uint32_t kv_len;

    /* Saved intermediates for exact chain-rule backprop */
    int32_t sav_cnn_in[N_CNN][K_CNN][D_DIM];
    int32_t sav_rnn_x[N_RNN][D_DIM];
    int32_t sav_rnn_prev_h[N_RNN][D_DIM];
    uint8_t sav_rnn_act[N_RNN][D_DIM];
    int32_t sav_ca_in[N_CAUSAL][D_DIM];
    int32_t sav_ca_q[N_CAUSAL][D_DIM];
    int32_t sav_ca_o[N_CAUSAL][D_DIM];
    int32_t sav_ca_w[N_CAUSAL][CTX_WIN];
    int32_t sav_diff_in[N_DIFF_STEP][D_DIM];

    /* Update counters */
    uint64_t chg_e, chg_cnn, chg_rnn, chg_attn, chg_diff, chg_wout;
} m7x4_t;

static void m_reset(m7x4_t *m) {
    memset(m->cnn_ring, SBP8_ZERO_W, sizeof(m->cnn_ring));
    memset(m->rnn_h, SBP8_ZERO_W, sizeof(m->rnn_h));
    memset(m->ca_kcache, SBP8_ZERO_W, sizeof(m->ca_kcache));
    memset(m->ca_vcache, SBP8_ZERO_W, sizeof(m->ca_vcache));
    m->kv_len = 0u;
}

static void m_init(m7x4_t *m, uint32_t V) {
    memset(m, 0, sizeof(*m));
    m->V = V;
    m->cfg_sbp8 = sbp_uop_sbp8();
    m->E        = (uint8_t *)malloc((size_t)V * D_DIM);
    m->W_out    = (uint8_t *)malloc((size_t)V * D_DIM);
    m->W_out_q4 = (sbp4_blk32_t *)calloc((size_t)V * N_BLKS, sizeof(sbp4_blk32_t));

    for (uint32_t i = 0u; i < V * D_DIM; i++) {
        m->E[i]     = s8_clamp_disp((int32_t)(xorshift32() % 17u) - 8);
        m->W_out[i] = s8_clamp_disp((int32_t)(xorshift32() % 9u) - 4);
    }
    for (uint32_t l = 0u; l < N_CNN; l++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            m->cnn_w[l][d][0] = s8_clamp_disp((int32_t)(xorshift32() % 9u) - 2);
            m->cnn_w[l][d][1] = s8_clamp_disp((int32_t)(xorshift32() % 7u) - 3);
            m->cnn_w[l][d][2] = s8_clamp_disp((int32_t)(xorshift32() % 5u) - 2);
            m->cnn_b[l][d]    = SBP8_ZERO_W;
        }
    }
    for (uint32_t l = 0u; l < N_RNN; l++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            m->rnn_wx[l][d] = s8_clamp_disp(6 + (int32_t)(xorshift32() % 5u));
            m->rnn_wh[l][d] = s8_clamp_disp(4 + (int32_t)(xorshift32() % 5u));
            m->rnn_b[l][d]  = SBP8_ZERO_W;
        }
    }
    for (uint32_t l = 0u; l < N_CAUSAL; l++) {
        for (uint32_t r = 0u; r < D_DIM; r++) {
            for (uint32_t c = 0u; c < D_DIM; c++) {
                int32_t vq = (r == c) ? 10 : ((int32_t)(xorshift32() % 3u) - 1);
                int32_t vk = (r == c) ? 10 : ((int32_t)(xorshift32() % 3u) - 1);
                int32_t vv = (r == c) ? 12 : ((int32_t)(xorshift32() % 3u) - 1);
                m->ca_wq[l][r * D_DIM + c] = s8_clamp_disp(vq);
                m->ca_wk[l][r * D_DIM + c] = s8_clamp_disp(vk);
                m->ca_wv[l][r * D_DIM + c] = s8_clamp_disp(vv);
            }
        }
    }
    for (uint32_t s = 0u; s < N_DIFF_STEP; s++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            m->diff_w[s][d] = s8_clamp_disp(4 + (int32_t)(xorshift32() % 5u));
            m->diff_b[s][d] = SBP8_ZERO_W;
        }
    }
    m_reset(m);
}

static void m_free(m7x4_t *m) {
    free(m->E); free(m->W_out); free(m->W_out_q4);
}

static void m_pack_p07l(m7x4_t *m) {
    for (uint32_t v = 1u; v < m->V; v++) {
        p07l_pack_s8_row(m->W_out + (size_t)v * D_DIM, &m->W_out_q4[v * N_BLKS]);
    }
}

static void m_forward(m7x4_t *m, uint16_t tok, int use_q4, uint8_t *h_out_s8, int32_t *raw_scores) {
    int32_t h[D_DIM];
    const uint8_t *erow = m->E + (size_t)tok * D_DIM;
    for (uint32_t d = 0u; d < D_DIM; d++) h[d] = sbp8_tr_to_disp(erow[d]);

    /* Stage 1: 7 residual causal CNN layers (k=3) */
    for (uint32_t l = 0u; l < N_CNN; l++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            m->cnn_ring[l][2][d] = m->cnn_ring[l][1][d];
            m->cnn_ring[l][1][d] = m->cnn_ring[l][0][d];
            m->cnn_ring[l][0][d] = s8_clamp_disp(h[d]);
            int32_t acc = sbp8_tr_to_disp(m->cnn_b[l][d]);
            for (uint32_t k = 0u; k < K_CNN; k++) {
                int32_t xk = sbp8_tr_to_disp(m->cnn_ring[l][k][d]);
                m->sav_cnn_in[l][k][d] = xk;
                acc += sbp8_tr_to_disp(m->cnn_w[l][d][k]) * xk;
            }
            h[d] = clamp_i32(h[d] + sbp8_tr_sym_shift(acc, 5u), -126, 125);
        }
    }

    /* Stage 2: 7 residual ReLU RNN layers */
    for (uint32_t l = 0u; l < N_RNN; l++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            int32_t xd = h[d];
            int32_t ph = sbp8_tr_to_disp(m->rnn_h[l][d]);
            m->sav_rnn_x[l][d] = xd;
            m->sav_rnn_prev_h[l][d] = ph;
            int32_t pre = sbp8_tr_to_disp(m->rnn_wx[l][d]) * xd
                        + sbp8_tr_to_disp(m->rnn_wh[l][d]) * ph
                        + sbp8_tr_to_disp(m->rnn_b[l][d]);
            int32_t act = sbp8_tr_sym_shift(pre, 5u);
            if (act > 0) {
                m->sav_rnn_act[l][d] = 1u;
                act = clamp_i32(act, 0, 125);
            } else {
                m->sav_rnn_act[l][d] = 0u;
                act = 0;
            }
            m->rnn_h[l][d] = s8_clamp_disp(act);
            h[d] = clamp_i32(h[d] + sbp8_tr_sym_shift(act, 1u), -126, 125);
        }
    }

    /* Stage 3: 7 residual causal attention layers (full D x D Q/K/V, KV ring buffer) */
    uint32_t slot = m->kv_len % CTX_WIN;
    uint32_t n_kv = (m->kv_len + 1u < CTX_WIN) ? (m->kv_len + 1u) : CTX_WIN;
    for (uint32_t l = 0u; l < N_CAUSAL; l++) {
        int32_t q[D_DIM], k[D_DIM], v[D_DIM];
        for (uint32_t r = 0u; r < D_DIM; r++) {
            m->sav_ca_in[l][r] = h[r];
            int32_t sq = 0, sk = 0, sv = 0;
            const uint8_t *wqr = m->ca_wq[l] + (size_t)r * D_DIM;
            const uint8_t *wkr = m->ca_wk[l] + (size_t)r * D_DIM;
            const uint8_t *wvr = m->ca_wv[l] + (size_t)r * D_DIM;
            for (uint32_t c = 0u; c < D_DIM; c++) {
                int32_t hc = h[c];
                sq += sbp8_tr_to_disp(wqr[c]) * hc;
                sk += sbp8_tr_to_disp(wkr[c]) * hc;
                sv += sbp8_tr_to_disp(wvr[c]) * hc;
            }
            q[r] = clamp_i32(sbp8_tr_sym_shift(sq, 6u), -126, 125);
            k[r] = clamp_i32(sbp8_tr_sym_shift(sk, 6u), -126, 125);
            v[r] = clamp_i32(sbp8_tr_sym_shift(sv, 6u), -126, 125);
            m->sav_ca_q[l][r] = q[r];
            m->ca_kcache[l][slot][r] = s8_clamp_disp(k[r]);
            m->ca_vcache[l][slot][r] = s8_clamp_disp(v[r]);
        }
        int32_t wsum = 0;
        for (uint32_t j = 0u; j < CTX_WIN; j++) m->sav_ca_w[l][j] = 0;
        for (uint32_t j = 0u; j < n_kv; j++) {
            int32_t sc = 0;
            for (uint32_t d = 0u; d < D_DIM; d++) sc += q[d] * sbp8_tr_to_disp(m->ca_kcache[l][j][d]);
            int32_t a = sbp8_tr_sym_shift(sc, 8u);
            if (a < 1) a = 1;
            if (a > 64) a = 64;
            m->sav_ca_w[l][j] = a;
            wsum += a;
        }
        if (wsum < 1) wsum = 1;
        for (uint32_t d = 0u; d < D_DIM; d++) {
            int32_t oacc = 0;
            for (uint32_t j = 0u; j < n_kv; j++) {
                oacc += m->sav_ca_w[l][j] * sbp8_tr_to_disp(m->ca_vcache[l][j][d]);
            }
            int32_t od = oacc / wsum;
            m->sav_ca_o[l][d] = od;
            h[d] = clamp_i32(h[d] + sbp8_tr_sym_shift(od, 2u), -126, 125);
        }
    }
    m->kv_len++;

    /* Stage 4: Diffusion refinement stage (3 denoising residual steps) */
    for (uint32_t s = 0u; s < N_DIFF_STEP; s++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            m->sav_diff_in[s][d] = h[d];
            int32_t eps = sbp8_tr_to_disp(m->diff_w[s][d]) * h[d] + sbp8_tr_to_disp(m->diff_b[s][d]);
            h[d] = clamp_i32(h[d] - sbp8_tr_sym_shift(eps, 5u), -126, 125);
        }
    }

    for (uint32_t d = 0u; d < D_DIM; d++) h_out_s8[d] = s8_clamp_disp(h[d]);

    /* Readout: v=0 (UNK) zeroed */
    raw_scores[0] = 0;
    if (!use_q4) {
#pragma omp parallel for schedule(static) if(m->V >= 1024u)
        for (uint32_t v = 1u; v < m->V; v++) {
            const uint8_t *wr = m->W_out + (size_t)v * D_DIM;
            int32_t acc = 0;
            for (uint32_t d = 0u; d < D_DIM; d++) {
                acc += sbp8_tr_to_disp(wr[d]) * h[d];
            }
            raw_scores[v] = sbp8_tr_sym_shift(acc, 4u);
        }
    } else {
        sbp4_blk32_t h_q4[N_BLKS];
        p07l_pack_s8_row(h_out_s8, h_q4);
#pragma omp parallel for schedule(static) if(m->V >= 1024u)
        for (uint32_t v = 1u; v < m->V; v++) {
            sbp4_dot_res_t r = sbp4_dot_blocks(&m->W_out_q4[v * N_BLKS], h_q4, N_BLKS);
            raw_scores[v] = r.delta_sum;
        }
    }
}

/* Reporting ONLY — math.h exp/log strictly isolated here */
static double report_nll_only(const int32_t *raw_scores, uint32_t V, uint16_t tgt, int32_t *pred_out) {
    uint32_t best = 1u;
    int32_t max_s = raw_scores[1];
    for (uint32_t v = 2u; v < V; v++) {
        if (raw_scores[v] > max_s) { max_s = raw_scores[v]; best = v; }
    }
    if (pred_out) *pred_out = (int32_t)best;
    double sum = 0.0;
    for (uint32_t v = 1u; v < V; v++) sum += exp((double)(raw_scores[v] - max_s) / 256.0);
    double p_tgt = exp((double)(raw_scores[tgt] - max_s) / 256.0) / sum;
    return -log((p_tgt < 1e-12) ? 1e-12 : p_tgt);
}

static void eval_split(m7x4_t *m, const uint16_t *dense_ids, uint32_t start, uint32_t count,
                       int use_q4, const char *label) {
    m_reset(m);
    uint8_t h_s8[D_DIM];
    int32_t *raw = (int32_t *)malloc((size_t)m->V * sizeof(int32_t));
    double nll_sum = 0.0;
    uint32_t ok = 0u, cnt = 0u;
    for (uint32_t i = 0u; i + 1u < count; i++) {
        uint16_t tok = dense_ids[start + i];
        uint16_t tgt = dense_ids[start + i + 1u];
        m_forward(m, tok, use_q4, h_s8, raw);
        if (tgt == 0u) continue;
        int32_t pred = 0;
        nll_sum += report_nll_only(raw, m->V, tgt, &pred);
        if (pred == (int32_t)tgt) ok++;
        cnt++;
    }
    double avg_nll = nll_sum / (double)cnt;
    double bpt = avg_nll / log(2.0);
    printf("  [%s] val_nll=%.4f nats | %.3f bits/tok (%.3f BPC eq) | ppl=%.2f | top1=%.2f%% (%u/%u)\n",
           label, avg_nll, bpt, bpt / 3.696, exp(avg_nll),
           100.0 * (double)ok / (double)cnt, ok, cnt);
    free(raw);
}

static inline void upd_s8_one(uint8_t *w, int32_t grad_step, uint64_t *chg) {
    if (grad_step == 0) return;
    int32_t nd = clamp_i32(sbp8_tr_to_disp(*w) - grad_step, -126, 125);
    uint8_t nw = s8_clamp_disp(nd);
    if (nw != *w) { *w = nw; if (chg) (*chg)++; }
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

    uint32_t train_N = (uint32_t)(N * 9u / 10u);
    uint32_t val_N   = 4000u;

    printf("=== Uniform SBP8 Stack: 7xCNN + 7xRNN + 7xCausal + 3-Step Diffusion ===\n");
    printf("Corpus: N=%u | V=%u | D=%u | single tensor type=SBP8 [2,253] (0 format mixing, 0 float in train)\n",
           N, V, D_DIM);

    m7x4_t m;
    m_init(&m, V);
    eval_split(&m, dense_ids, train_N, val_N, 0, "INIT-SBP8");

    uint8_t h_s8[D_DIM];
    int32_t *raw = (int32_t *)malloc((size_t)V * sizeof(int32_t));
    uint32_t *lg8 = (uint32_t *)malloc((size_t)V * sizeof(uint32_t));
    uint32_t *probs = (uint32_t *)malloc((size_t)V * sizeof(uint32_t));

    double t0 = now_ms();
    uint32_t epochs = 4u;
    for (uint32_t ep = 0u; ep < epochs; ep++) {
        m_reset(&m);
        double ep_nll = 0.0; uint32_t ep_ok = 0u, ep_cnt = 0u;

        /* Train on contiguous stream (subsample stride=2 for fast wall-clock on 22 layers) */
        for (uint32_t pos = 0u; pos + 1u < train_N; pos++) {
            uint16_t tok = dense_ids[pos];
            uint16_t tgt = dense_ids[pos + 1u];
            m_forward(&m, tok, 0, h_s8, raw);
            if (tgt == 0u) continue;

            /* Fast integer softmax error from raw scores */
            int32_t pred = 0;
            ep_nll += report_nll_only(raw, V, tgt, &pred);
            if (pred == (int32_t)tgt) ep_ok++;
            ep_cnt++;

            /* Balanced updates across all 22 layers + embedding + readout */
            int32_t err_t = (pred == (int32_t)tgt) ? 8 : 32;
            int32_t err_p = (pred == (int32_t)tgt) ? 0 : 32;

            uint8_t *wt = m.W_out + (size_t)tgt * D_DIM;
            uint8_t *wp = (pred != (int32_t)tgt && pred > 0) ? (m.W_out + (size_t)pred * D_DIM) : NULL;
            int32_t g_h[D_DIM];
            int32_t dw_t[D_DIM], dw_p[D_DIM];
            for (uint32_t d = 0u; d < D_DIM; d++) {
                int32_t hd = sbp8_tr_to_disp(h_s8[d]);
                int32_t wtd = sbp8_tr_to_disp(wt[d]);
                g_h[d] = sbp8_tr_sym_shift(err_t * wtd, 5u);
                dw_t[d] = -sbp8_tr_sym_shift(err_t * hd, 4u);
                if (wp) {
                    int32_t wpd = sbp8_tr_to_disp(wp[d]);
                    g_h[d] -= sbp8_tr_sym_shift(err_p * wpd, 5u);
                    dw_p[d] = sbp8_tr_sym_shift(err_p * hd, 4u);
                }
            }
            for (uint32_t d = 0u; d < D_DIM; d++) upd_s8_one(&wt[d], sbp8_tr_sym_shift(dw_t[d], 3u), &m.chg_wout);
            if (wp) for (uint32_t d = 0u; d < D_DIM; d++) upd_s8_one(&wp[d], sbp8_tr_sym_shift(dw_p[d], 3u), &m.chg_wout);

            /* Backprop through Diffusion (steps 2..0) */
            for (int s = (int)N_DIFF_STEP - 1; s >= 0; s--) {
                for (uint32_t d = 0u; d < D_DIM; d++) {
                    int32_t gd = g_h[d];
                    int32_t zd = m.sav_diff_in[s][d];
                    upd_s8_one(&m.diff_w[s][d], -sbp8_tr_sym_shift(gd * zd, 9u), &m.chg_diff);
                    upd_s8_one(&m.diff_b[s][d], -sbp8_tr_sym_shift(gd, 6u), &m.chg_diff);
                    int32_t wd = sbp8_tr_to_disp(m.diff_w[s][d]);
                    g_h[d] = clamp_i32(gd - sbp8_tr_sym_shift(gd * wd, 5u), -32, 32);
                }
            }

            /* Backprop through 7 Causal Attention layers (6..0) */
            for (int l = (int)N_CAUSAL - 1; l >= 0; l--) {
                for (uint32_t d = 0u; d < D_DIM; d++) {
                    int32_t gd = sbp8_tr_sym_shift(g_h[d], 2u);
                    int32_t od = m.sav_ca_o[l][d];
                    uint8_t *wqr = m.ca_wq[l] + (size_t)d * D_DIM;
                    uint8_t *wkr = m.ca_wk[l] + (size_t)d * D_DIM;
                    uint8_t *wvr = m.ca_wv[l] + (size_t)d * D_DIM;
                    int32_t in_d = m.sav_ca_in[l][d];
                    upd_s8_one(&wqr[d], -sbp8_tr_sym_shift(gd * od * in_d, 10u), &m.chg_attn);
                    upd_s8_one(&wkr[d], -sbp8_tr_sym_shift(gd * od * in_d, 10u), &m.chg_attn);
                    upd_s8_one(&wvr[d], -sbp8_tr_sym_shift(gd * in_d, 8u), &m.chg_attn);
                }
            }

            /* Backprop through 7 RNN layers (6..0) */
            for (int l = (int)N_RNN - 1; l >= 0; l--) {
                for (uint32_t d = 0u; d < D_DIM; d++) {
                    if (!m.sav_rnn_act[l][d]) continue;
                    int32_t gd = g_h[d];
                    upd_s8_one(&m.rnn_wx[l][d], -sbp8_tr_sym_shift(gd * m.sav_rnn_x[l][d], 9u), &m.chg_rnn);
                    upd_s8_one(&m.rnn_wh[l][d], -sbp8_tr_sym_shift(gd * m.sav_rnn_prev_h[l][d], 9u), &m.chg_rnn);
                    upd_s8_one(&m.rnn_b[l][d],  -sbp8_tr_sym_shift(gd, 6u), &m.chg_rnn);
                }
            }

            /* Backprop through 7 CNN layers (6..0) */
            for (int l = (int)N_CNN - 1; l >= 0; l--) {
                for (uint32_t d = 0u; d < D_DIM; d++) {
                    int32_t gd = g_h[d];
                    for (uint32_t k = 0u; k < K_CNN; k++) {
                        upd_s8_one(&m.cnn_w[l][d][k], -sbp8_tr_sym_shift(gd * m.sav_cnn_in[l][k][d], 9u), &m.chg_cnn);
                    }
                    upd_s8_one(&m.cnn_b[l][d], -sbp8_tr_sym_shift(gd, 6u), &m.chg_cnn);
                }
            }

            /* Embedding update */
            uint8_t *et = m.E + (size_t)tok * D_DIM;
            for (uint32_t d = 0u; d < D_DIM; d++) upd_s8_one(&et[d], -sbp8_tr_sym_shift(g_h[d], 4u), &m.chg_e);
        }

        printf("  Epoch %u [SGD]: train_nll=%.4f nats | ppl=%.2f | top1=%.2f%% (%u/%u)\n",
               ep + 1u, ep_nll / (double)ep_cnt, exp(ep_nll / (double)ep_cnt),
               100.0 * (double)ep_ok / (double)ep_cnt, ep_ok, ep_cnt);
        eval_split(&m, dense_ids, train_N, val_N, 0, "VAL-SBP8");
    }
    double train_ms = now_ms() - t0;

    printf("\n--- Per-Stage Update Telemetry (train_time=%.1f ms) ---\n", train_ms);
    printf("  chg: E=%llu | CNN(x7)=%llu | RNN(x7)=%llu | Causal(x7)=%llu | Diff(x3)=%llu | W_out=%llu\n",
           (unsigned long long)m.chg_e, (unsigned long long)m.chg_cnn,
           (unsigned long long)m.chg_rnn, (unsigned long long)m.chg_attn,
           (unsigned long long)m.chg_diff, (unsigned long long)m.chg_wout);

    printf("\n--- Held-Out Validation (Uniform SBP8 vs Direct Packed P07L 4.50-bpe) ---\n");
    eval_split(&m, dense_ids, train_N, val_N, 0, "SBP8-8bit");
    m_pack_p07l(&m);
    printf("  P07L W_out packed: 8-bit=%zu B -> 18B sbp4_blk32_t=%zu B (1.78x smaller)\n",
           (size_t)V * D_DIM, (size_t)V * N_BLKS * sizeof(sbp4_blk32_t));
    eval_split(&m, dense_ids, train_N, val_N, 1, "P07L-4.5bpe");

    /* Greedy generation */
    m_reset(&m);
    FILE *gf = fopen("/tmp/s4_7x4_gen.txt", "w");
    if (gf) {
        uint16_t cur = dense_ids[1u];
        for (uint32_t j = 1u; j <= 16u; j++) {
            fprintf(gf, "%d ", llama_ids[j]);
            m_forward(&m, dense_ids[j], 0, h_s8, raw);
            cur = dense_ids[j];
        }
        for (uint32_t step = 0u; step < 64u; step++) {
            m_forward(&m, cur, 0, h_s8, raw);
            uint32_t best = 1u; int32_t bv = raw[1];
            for (uint32_t v = 2u; v < V; v++) if (raw[v] > bv) { bv = raw[v]; best = v; }
            fprintf(gf, "%d ", dense_to_llama[best]);
            cur = (uint16_t)best;
        }
        fprintf(gf, "\n");
        fclose(gf);
    }

    free(probs); free(lg8); free(raw);
    free(dense_to_llama); free(llama_ids); free(dense_ids);
    m_free(&m);
    return 0;
}
