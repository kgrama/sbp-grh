/*
 * bench_s4_diff_tensor.c — Diffusion-CNN + Diffusion-RNN using EXISTING Repo SBP APIs
 *
 * Reuses directly (zero duplicate types or ad-hoc arithmetic):
 *   - sdk/ml/sbp_ml.h        : sbp_ml_sbp8_add, sbp_ml_sbp8_sub, sbp_ml_sbp8_mul, sbp_ml_relu_sbp8
 *   - sdk/ml/sbp_cnn_rnn.h   : sbp_tensor_desc_t, sbp_cnn_conv2d_sbp8, sbp_rnn_step_sbp8
 *   - sdk/c/sbp_micro.h      : sbp_u_align_delta, SBP_U8_Q (64)
 *   - sdk/ml/sbp_diffusion.h : sbp_diff_block_state_t, sbp_diff_block_init, sbp_diff_block_step_verify
 *   - sdk/ml/sbp4_block.h    : sbp4_blk32_t, sbp4_dot_blocks
 *   - engine/P07J_SuperblockScale.v + engine/P07W_DiffusionTensorRNN_CNN.v
 *
 * Every CNN, RNN, and Diffusion activation/weight is SBP8 [2, 253] using repo ops with live beta.
 * Zero float/double/exp/log in forward, backward, updates, or rebase alignment.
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
#include "sbp_cnn_rnn.h"
#include "sbp_diffusion.h"
#include "sbp8_train_tile.h"
#include "sbp4_block.h"

#define D_DIM       64u   /* 2 x SBP4_QK=32 blocks per row */
#define N_BLKS      (D_DIM / SBP4_QK)
#define PATCH_H     4u
#define PATCH_W     8u
#define CNN_OUT     12u   /* (4-3+1) * (8-3+1) = 2 * 6 = 12 */
#define N_CNN_DIFF  3u
#define N_RNN_DIFF  3u
#define SBP8_ZERO_W ((uint8_t)SBP_ML_SBP8_MSB)
#define SB_Q        ((int32_t)SBP_U8_Q)

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static uint32_t rng_state = 0xD1FF0077u;
static uint32_t xorshift32(void) {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

static inline uint8_t s8_finite(uint8_t w) {
    return (w < 2u) ? 2u : ((w > 253u) ? 253u : w);
}

/* Rebase-scaled SBP8 update: accumulates small gradients without rounding them to 0,
 * emitting an exact SBP8 step via sbp_ml_sbp8_sub and tracking live beta (P07J). */
static inline void upd_s8_rebase(uint8_t *w, int32_t *acc, int32_t grad,
                                 int32_t scale_q, int32_t *beta, uint64_t *chg) {
    int32_t a = *acc + grad;
    int32_t step = 0;
    while (a >= scale_q)  { a -= scale_q; step++; }
    while (a <= -scale_q) { a += scale_q; step--; }
    *acc = a;
    if (step == 0) return;
    uint8_t step_w = sbp8_tr_from_disp(step);
    int32_t lb = 0;
    uint8_t nw = sbp_ml_sbp8_sub(*w, step_w, &lb);
    if (lb > 0) nw = 253u;
    else if (lb < 0) nw = 2u;
    else nw = s8_finite(nw);
    if (beta) *beta += lb;
    if (nw != *w) { *w = nw; if (chg) (*chg)++; }
}

/* P07L packed 4.50-bpe readout helper */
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
        blk->s = (int16_t)(((base_id & 0x0Fu) * 4096u) + (max_mag & 0x0FFFu));
        for (uint32_t i = 0u; i < SBP4_BYTES; i++) blk->qs[i] = 0u;
        for (uint32_t i = 0u; i < SBP4_QK; i++) {
            int32_t d = sbp8_tr_to_disp(src[i]);
            int is_pos = (d >= 0) ? 1 : 0;
            uint32_t mag = (uint32_t)((d < 0) ? -d : d);
            if (mag >> base_id > 7u) mag = 7u << base_id;
            sbp4_set(blk, i, is_pos ? (uint8_t)(SBP4_MSB + (mag >> base_id))
                                    : (uint8_t)(7u - (mag >> base_id)));
        }
    }
}

typedef struct {
    uint32_t V;
    uint8_t *E;                          /* [V * D] SBP8 [2, 253] */
    uint8_t *W_out;                      /* [V * D] SBP8 [2, 253] */
    sbp4_blk32_t *W_out_q4;              /* [V * N_BLKS] packed P07L */
    int32_t *acc_e;                      /* [V * D] P07J rebase residual */
    int32_t *acc_wout;                   /* [V * D] P07J rebase residual */

    /* Existing repo sbp_cnn_conv2d_sbp8 3x3 kernels (3 diffusion sweeps) */
    uint8_t cnn_k[N_CNN_DIFF][9];
    int32_t acc_cnn_k[N_CNN_DIFF][9];
    int32_t beta_cnn;

    /* Existing repo sbp_rnn_step_sbp8 parameters (3 diffusion steps) */
    uint8_t rnn_wx[N_RNN_DIFF][D_DIM];
    uint8_t rnn_wh[N_RNN_DIFF][D_DIM];
    uint8_t rnn_b[N_RNN_DIFF][D_DIM];
    uint8_t rnn_wd[N_RNN_DIFF][D_DIM];
    uint8_t rnn_h[N_RNN_DIFF][D_DIM];
    int32_t acc_wx[N_RNN_DIFF][D_DIM];
    int32_t acc_wh[N_RNN_DIFF][D_DIM];
    int32_t acc_b[N_RNN_DIFF][D_DIM];
    int32_t acc_wd[N_RNN_DIFF][D_DIM];
    int32_t beta_rnn, beta_e, beta_wout, beta_act;

    /* Saved intermediates for backprop */
    uint8_t sav_patch[PATCH_H * PATCH_W];
    uint8_t sav_z_cnn[N_CNN_DIFF][D_DIM];
    uint8_t sav_z_rnn[N_RNN_DIFF][D_DIM];
    uint8_t sav_h_prev[N_RNN_DIFF][D_DIM];
    uint8_t sav_h_next[N_RNN_DIFF][D_DIM];

    uint64_t chg_e, chg_dcnn, chg_drnn, chg_wout;
    uint64_t denoise_err_sum, denoise_cnt;
} model_t;

static void m_reset(model_t *m) {
    memset(m->rnn_h, SBP8_ZERO_W, sizeof(m->rnn_h));
    m->beta_act = 0;
}

static void m_init(model_t *m, uint32_t V) {
    memset(m, 0, sizeof(*m));
    m->V = V;
    m->E        = (uint8_t *)malloc((size_t)V * D_DIM);
    m->W_out    = (uint8_t *)malloc((size_t)V * D_DIM);
    m->W_out_q4 = (sbp4_blk32_t *)calloc((size_t)V * N_BLKS, sizeof(sbp4_blk32_t));
    m->acc_e    = (int32_t *)calloc((size_t)V * D_DIM, sizeof(int32_t));
    m->acc_wout = (int32_t *)calloc((size_t)V * D_DIM, sizeof(int32_t));

    for (uint32_t i = 0u; i < V * D_DIM; i++) {
        m->E[i]     = s8_finite(sbp8_tr_from_disp((int32_t)(xorshift32() % 25u) - 12));
        m->W_out[i] = s8_finite(sbp8_tr_from_disp((int32_t)(xorshift32() % 13u) - 6));
    }
    const int32_t kinit[9] = { 0, 1, 0, 1, 2, 1, 0, 1, 0 };
    for (uint32_t s = 0u; s < N_CNN_DIFF; s++) {
        for (int i = 0; i < 9; i++) m->cnn_k[s][i] = s8_finite(sbp8_tr_from_disp(kinit[i]));
    }
    for (uint32_t s = 0u; s < N_RNN_DIFF; s++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            m->rnn_wx[s][d] = s8_finite(sbp8_tr_from_disp(2));
            m->rnn_wh[s][d] = s8_finite(sbp8_tr_from_disp(1));
            m->rnn_b[s][d]  = SBP8_ZERO_W;
            m->rnn_wd[s][d] = s8_finite(sbp8_tr_from_disp(1));
        }
    }
    m_reset(m);
}

static void m_free(model_t *m) {
    free(m->E); free(m->W_out); free(m->W_out_q4);
    free(m->acc_e); free(m->acc_wout);
}

static void m_pack_p07l(model_t *m) {
    for (uint32_t v = 1u; v < m->V; v++) {
        p07l_pack_s8_row(m->W_out + (size_t)v * D_DIM, &m->W_out_q4[v * N_BLKS]);
    }
}

/* Direct packed P07L 18-byte sbp4_blk32_t dot product aligned to 8-bit scale (zero 8-bit unpack!) */
static inline int32_t p07l_dot_blk32_aligned(const sbp4_blk32_t *w_blks, const sbp4_blk32_t *z_blks) {
    int32_t total = 0;
    for (uint32_t b = 0u; b < N_BLKS; b++) {
        uint32_t bw = ((uint32_t)(uint16_t)w_blks[b].s >> 12) & 0x0Fu;
        uint32_t bz = ((uint32_t)(uint16_t)z_blks[b].s >> 12) & 0x0Fu;
        int32_t bacc = 0;
        for (uint32_t i = 0u; i < SBP4_QK; i++) {
            uint8_t wn = sbp4_get(&w_blks[b], i);
            uint8_t zn = sbp4_get(&z_blks[b], i);
            int ws = (wn >= SBP4_MSB) ? 0 : 1;
            int zs = (zn >= SBP4_MSB) ? 0 : 1;
            int32_t wm = ws ? (int32_t)(7u - wn) : (int32_t)(wn - SBP4_MSB);
            int32_t zm = zs ? (int32_t)(7u - zn) : (int32_t)(zn - SBP4_MSB);
            int32_t p = wm * zm;
            bacc += (ws ^ zs) ? -p : p;
        }
        uint32_t sh = bw + bz;
        total += (sh > 0u) ? (bacc << sh) : bacc;
    }
    return total;
}

/* Forward using ONLY existing repo SBP8 CNN/RNN/ML functions */
static void m_forward(model_t *m, const uint16_t *ctx4, int add_noise, int use_q4,
                      uint8_t *z_out, int32_t *raw_scores) {
    int32_t f_beta = 0;
    const uint8_t *et = m->E + (size_t)ctx4[3] * D_DIM;
    uint8_t z[D_DIM];
    for (uint32_t d = 0u; d < D_DIM; d++) {
        int32_t noise = add_noise ? ((int32_t)(xorshift32() % 9u) - 4) : 0;
        z[d] = s8_finite(sbp_ml_sbp8_add(et[d], sbp8_tr_from_disp(noise), &f_beta));
    }

    /* Build 4x8 SBP8 patch from the 4 context token embeddings */
    uint8_t patch[PATCH_H * PATCH_W];
    for (uint32_t r = 0u; r < PATCH_H; r++) {
        const uint8_t *er = m->E + (size_t)ctx4[r] * D_DIM;
        for (uint32_t c = 0u; c < PATCH_W; c++) {
            patch[r * PATCH_W + c] = s8_finite(er[c]);
            m->sav_patch[r * PATCH_W + c] = patch[r * PATCH_W + c];
        }
    }

    /* Stage 1: Diffusion-CNN sweeps using repo sbp_cnn_conv2d_sbp8 (all SBP8!) */
    uint8_t cnn_feat[CNN_OUT];
    for (uint32_t s = 0u; s < N_CNN_DIFF; s++) {
        memcpy(m->sav_z_cnn[s], z, D_DIM);
        sbp_cnn_conv2d_sbp8(patch, PATCH_H, PATCH_W, m->cnn_k[s], 3u, 3u, cnn_feat, 1u, &m->beta_cnn);
        for (uint32_t i = 0u; i < CNN_OUT; i++) {
            z[i] = s8_finite(sbp_ml_sbp8_sub(z[i], cnn_feat[i], &f_beta));
        }
    }

    /* Stage 2: Diffusion-RNN steps using repo sbp_rnn_step_sbp8 (sign-aware geo->off switch!) */
    const sbp_ai_fmt_t ai_f = sbp_ai_fmt_sbp8();
    for (uint32_t s = 0u; s < N_RNN_DIFF; s++) {
        for (uint32_t d = 0u; d < D_DIM; d++) {
            m->sav_z_rnn[s][d] = z[d];
            m->sav_h_prev[s][d] = m->rnn_h[s][d];
            uint8_t hn = sbp_rnn_step_sbp8(m->rnn_h[s][d], et[d],
                                           m->rnn_wx[s][d], m->rnn_wh[s][d], m->rnn_b[s][d],
                                           &m->beta_rnn);
            hn = s8_finite(hn);
            m->rnn_h[s][d] = hn;
            m->sav_h_next[s][d] = hn;
            uint8_t diff = sbp_ml_sbp8_sub(z[d], hn, &f_beta);
            uint8_t eps_geo = sbp_ml_sbp8_mul(m->rnn_wd[s][d], diff, &f_beta);
            uint8_t eps_off = (uint8_t)sbp_cr_geo_to_off(&ai_f, (uint32_t)eps_geo);
            z[d] = s8_finite(sbp_ml_sbp8_sub(z[d], eps_off, &f_beta));
        }
    }
    m->beta_act = f_beta;
    memcpy(z_out, z, D_DIM);

    /* Readout (v=0 UNK zeroed; align beta_wout + beta_act against b_max via P07J) */
    int32_t b_max = (m->beta_wout >= m->beta_act) ? m->beta_wout : m->beta_act;
    raw_scores[0] = 0;
    if (!use_q4) {
#pragma omp parallel for schedule(static) if(m->V >= 1024u)
        for (uint32_t v = 1u; v < m->V; v++) {
            const uint8_t *wr = m->W_out + (size_t)v * D_DIM;
            int32_t acc = 0;
            for (uint32_t d = 0u; d < D_DIM; d++) {
                acc += sbp8_tr_to_disp(wr[d]) * sbp8_tr_to_disp(z[d]);
            }
            raw_scores[v] = sbp_u_align_delta(acc, m->beta_wout + m->beta_act, b_max, SB_Q);
        }
    } else {
        sbp4_blk32_t z_q4[N_BLKS];
        p07l_pack_s8_row(z, z_q4);
#pragma omp parallel for schedule(static) if(m->V >= 1024u)
        for (uint32_t v = 1u; v < m->V; v++) {
            int32_t acc = p07l_dot_blk32_aligned(&m->W_out_q4[v * N_BLKS], z_q4);
            raw_scores[v] = sbp_u_align_delta(acc, m->beta_wout + m->beta_act, b_max, SB_Q);
        }
    }
}

/* Reporting ONLY — math.h exp/log isolated here */
static double report_nll_only(const int32_t *raw_scores, uint32_t V, uint16_t tgt, int32_t *pred_out) {
    uint32_t best = 1u;
    int32_t max_s = raw_scores[1];
    for (uint32_t v = 2u; v < V; v++) {
        if (raw_scores[v] > max_s) { max_s = raw_scores[v]; best = v; }
    }
    if (pred_out) *pred_out = (int32_t)best;
    double sum = 0.0;
    for (uint32_t v = 1u; v < V; v++) sum += exp((double)(raw_scores[v] - max_s) / 4096.0);
    double p_tgt = exp((double)(raw_scores[tgt] - max_s) / 4096.0) / sum;
    return -log((p_tgt < 1e-12) ? 1e-12 : p_tgt);
}

static void eval_split(model_t *m, const uint16_t *dense_ids, uint32_t start, uint32_t count,
                       int use_q4, const char *label) {
    m_reset(m);
    uint8_t z_out[D_DIM];
    int32_t *raw = (int32_t *)malloc((size_t)m->V * sizeof(int32_t));
    sbp_diff_block_state_t dst;
    sbp_diff_block_init(&dst, 8, (int32_t)dense_ids[start]);
    double nll_sum = 0.0;
    uint32_t ok = 0u, cnt = 0u;
    uint64_t d_err = 0u, d_cnt = 0u;
    for (uint32_t i = 3u; i + 1u < count; i++) {
        uint16_t ctx4[4] = { dense_ids[start + i - 3u], dense_ids[start + i - 2u],
                             dense_ids[start + i - 1u], dense_ids[start + i] };
        uint16_t tgt = dense_ids[start + i + 1u];
        m_forward(m, ctx4, 0, use_q4, z_out, raw);
        const uint8_t *er = m->E + (size_t)ctx4[3] * D_DIM;
        for (uint32_t d = 0u; d < D_DIM; d++) {
            int32_t diff = sbp8_tr_to_disp(z_out[d]) - sbp8_tr_to_disp(er[d]);
            d_err += (uint64_t)((diff < 0) ? -diff : diff);
            d_cnt++;
        }
        if (tgt == 0u) continue;
        int32_t pred = 0;
        nll_sum += report_nll_only(raw, m->V, tgt, &pred);
        if (pred == (int32_t)tgt) ok++;
        if (dst.n_committed >= dst.block_len) sbp_diff_block_init(&dst, 8, pred);
        (void)sbp_diff_block_step_verify(&dst, &pred, 1);
        cnt++;
    }
    double avg_nll = nll_sum / (double)cnt;
    double bpt = avg_nll / log(2.0);
    printf("  [%s] val_nll=%.4f nats | %.3f bits/tok (%.3f BPC eq) | ppl=%.2f | top1=%.2f%% (%u/%u) | denoise_l1=%.2f\n",
           label, avg_nll, bpt, bpt / 3.696, exp(avg_nll),
           100.0 * (double)ok / (double)cnt, ok, cnt,
           (double)d_err / (double)d_cnt);
    free(raw);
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

    printf("=== Diffusion-CNN + Diffusion-RNN using EXISTING Repo SBP8 APIs (Rebase Scaling) ===\n");
    printf("APIs: sbp_cnn_conv2d_sbp8 + sbp_rnn_step_sbp8 + sbp_ml_sbp8_* + sbp_u_align_delta + sbp_diff_block_*\n");
    printf("Corpus: N=%u | V=%u | D=%u | 0 duplicate types | 0 float in train/denoise\n", N, V, D_DIM);

    model_t m;
    m_init(&m, V);
    eval_split(&m, dense_ids, train_N, val_N, 0, "INIT-REPO-SBP8");

    uint8_t z_out[D_DIM];
    int32_t *raw = (int32_t *)malloc((size_t)V * sizeof(int32_t));

    double t0 = now_ms();
    uint32_t epochs = 4u;
    for (uint32_t ep = 0u; ep < epochs; ep++) {
        m_reset(&m);
        double ep_nll = 0.0; uint32_t ep_ok = 0u, ep_cnt = 0u;
        m.denoise_err_sum = 0u; m.denoise_cnt = 0u;

        for (uint32_t pos = 3u; pos + 1u < train_N; pos++) {
            uint16_t ctx4[4] = { dense_ids[pos - 3u], dense_ids[pos - 2u],
                                 dense_ids[pos - 1u], dense_ids[pos] };
            uint16_t tgt = dense_ids[pos + 1u];
            m_forward(&m, ctx4, 1, 0, z_out, raw);

            const uint8_t *et = m.E + (size_t)ctx4[3] * D_DIM;
            int32_t g_denoise[D_DIM];
            for (uint32_t d = 0u; d < D_DIM; d++) {
                int32_t err = sbp8_tr_to_disp(z_out[d]) - sbp8_tr_to_disp(et[d]);
                g_denoise[d] = err;
                m.denoise_err_sum += (uint64_t)((err < 0) ? -err : err);
                m.denoise_cnt++;
            }
            if (tgt == 0u) continue;

            int32_t pred = 0;
            ep_nll += report_nll_only(raw, V, tgt, &pred);
            if (pred == (int32_t)tgt) ep_ok++;
            ep_cnt++;

            int32_t err_t = (pred == (int32_t)tgt) ? 8 : 32;
            int32_t err_p = (pred == (int32_t)tgt) ? 0 : 32;

            uint8_t *wt = m.W_out + (size_t)tgt * D_DIM;
            uint8_t *wp = (pred != (int32_t)tgt && pred > 0) ? (m.W_out + (size_t)pred * D_DIM) : NULL;
            int32_t g_z[D_DIM];
            for (uint32_t d = 0u; d < D_DIM; d++) {
                int32_t zd  = sbp8_tr_to_disp(z_out[d]);
                int32_t wtd = sbp8_tr_to_disp(wt[d]);
                int32_t gz  = sbp8_tr_sym_shift(err_t * wtd, 6u);
                if (wp) {
                    int32_t wpd = sbp8_tr_to_disp(wp[d]);
                    gz -= sbp8_tr_sym_shift(err_p * wpd, 6u);
                    upd_s8_rebase(&wp[d], &m.acc_wout[(size_t)pred * D_DIM + d],
                                  err_p * zd, 256, &m.beta_wout, &m.chg_wout);
                }
                upd_s8_rebase(&wt[d], &m.acc_wout[(size_t)tgt * D_DIM + d],
                              -(err_t * zd), 256, &m.beta_wout, &m.chg_wout);
                g_z[d] = gz + sbp8_tr_sym_shift(g_denoise[d], 3u);
            }

            /* Backprop through Diffusion-RNN (rebase scaling — zero rounding to 0) */
            for (int s = (int)N_RNN_DIFF - 1; s >= 0; s--) {
                for (uint32_t d = 0u; d < D_DIM; d++) {
                    int32_t gd = g_z[d];
                    int32_t zmh = sbp8_tr_to_disp(m.sav_z_rnn[s][d]) - sbp8_tr_to_disp(m.sav_h_next[s][d]);
                    int32_t gh = sbp8_tr_sym_shift(gd * sbp8_tr_to_disp(m.rnn_wd[s][d]), 6u);
                    upd_s8_rebase(&m.rnn_wd[s][d], &m.acc_wd[s][d], -(gd * zmh), 512, &m.beta_rnn, &m.chg_drnn);
                    upd_s8_rebase(&m.rnn_wx[s][d], &m.acc_wx[s][d], -(gh * sbp8_tr_to_disp(et[d])), 256, &m.beta_rnn, &m.chg_drnn);
                    upd_s8_rebase(&m.rnn_wh[s][d], &m.acc_wh[s][d], -(gh * sbp8_tr_to_disp(m.sav_h_prev[s][d])), 256, &m.beta_rnn, &m.chg_drnn);
                    upd_s8_rebase(&m.rnn_b[s][d],  &m.acc_b[s][d],  -gh, 64, &m.beta_rnn, &m.chg_drnn);
                }
            }

            /* Backprop through Diffusion-CNN 3x3 Conv2D adjoint (rebase scaling — zero rounding to 0) */
            for (int s = (int)N_CNN_DIFF - 1; s >= 0; s--) {
                for (uint32_t ky = 0u; ky < 3u; ky++) {
                    for (uint32_t kx = 0u; kx < 3u; kx++) {
                        int32_t acc = 0;
                        for (uint32_t y = 0u; y < 2u; y++) {
                            for (uint32_t x = 0u; x < 6u; x++) {
                                acc += g_z[y * 6u + x] * sbp8_tr_to_disp(m.sav_patch[(y + ky) * PATCH_W + (x + kx)]);
                            }
                        }
                        uint32_t ki = ky * 3u + kx;
                        upd_s8_rebase(&m.cnn_k[s][ki], &m.acc_cnn_k[s][ki], -acc, 1024, &m.beta_cnn, &m.chg_dcnn);
                    }
                }
            }

            /* Update embedding E[tok] (rebase scaling) */
            for (uint32_t d = 0u; d < D_DIM; d++) {
                upd_s8_rebase(m.E + (size_t)ctx4[3] * D_DIM + d,
                              &m.acc_e[(size_t)ctx4[3] * D_DIM + d],
                              -g_z[d], 64, &m.beta_e, &m.chg_e);
            }
        }

        printf("  Epoch %u [REPO-SBP8]: train_nll=%.4f nats | ppl=%.2f | top1=%.2f%% (%u/%u) | denoise_l1=%.2f\n",
               ep + 1u, ep_nll / (double)ep_cnt, exp(ep_nll / (double)ep_cnt),
               100.0 * (double)ep_ok / (double)ep_cnt, ep_ok, ep_cnt,
               (double)m.denoise_err_sum / (double)m.denoise_cnt);
        eval_split(&m, dense_ids, train_N, val_N, 0, "VAL-REPO-SBP8");
    }
    double train_ms = now_ms() - t0;

    printf("\n--- Per-Stage Update Telemetry (train_time=%.1f ms) ---\n", train_ms);
    printf("  chg: E=%llu (b=%d) | DiffCNN(x3)=%llu (b=%d) | DiffRNN(x3)=%llu (b=%d) | W_out=%llu (b=%d)\n",
           (unsigned long long)m.chg_e, m.beta_e,
           (unsigned long long)m.chg_dcnn, m.beta_cnn,
           (unsigned long long)m.chg_drnn, m.beta_rnn,
           (unsigned long long)m.chg_wout, m.beta_wout);

    printf("\n--- Held-Out Validation (Repo SBP8 vs Direct Packed P07L 4.50-bpe) ---\n");
    eval_split(&m, dense_ids, train_N, val_N, 0, "REPO-SBP8-8b");
    m_pack_p07l(&m);
    printf("  P07L W_out packed: 8-bit=%zu B -> 18B sbp4_blk32_t=%zu B (1.78x smaller)\n",
           (size_t)V * D_DIM, (size_t)V * N_BLKS * sizeof(sbp4_blk32_t));
    eval_split(&m, dense_ids, train_N, val_N, 1, "P07L-4.5bpe");

    /* Greedy generation */
    m_reset(&m);
    FILE *gf = fopen("/tmp/s4_p07w_gen.txt", "w");
    if (gf) {
        uint16_t ctx4[4] = { dense_ids[1], dense_ids[2], dense_ids[3], dense_ids[4] };
        for (uint32_t j = 1u; j <= 4u; j++) fprintf(gf, "%d ", llama_ids[j]);
        for (uint32_t step = 0u; step < 64u; step++) {
            m_forward(&m, ctx4, 0, 0, z_out, raw);
            uint32_t best = 1u; int32_t bv = raw[1];
            for (uint32_t v = 2u; v < V; v++) if (raw[v] > bv) { bv = raw[v]; best = v; }
            fprintf(gf, "%d ", dense_to_llama[best]);
            ctx4[0] = ctx4[1]; ctx4[1] = ctx4[2]; ctx4[2] = ctx4[3]; ctx4[3] = (uint16_t)best;
        }
        fprintf(gf, "\n");
        fclose(gf);
    }

    free(raw);
    free(dense_to_llama); free(llama_ids); free(dense_ids);
    m_free(&m);
    return 0;
}
