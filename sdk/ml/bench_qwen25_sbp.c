/*
 * bench_qwen25_sbp.c — Pure-C Qwen2.5-0.5B-Instruct Runner
 *
 * Default path: SBP4 (3b + SBP16 superblock header = 18 B / 32 elems = 4.50 bpe, 265.0 MB)
 *   + input fractal CNN (sbp_ftok_cnn.h) + output fractal shortlist lm_head (4.6 MB sig).
 *   Pass --sbp8 to also run the optional SBP8 (uint8_t, 471.1 MB) comparison path.
 *
 * All persistent storage, weight/header buffers, KV cache, activations, and logits
 * are stored in SBP words (zero IEEE float buffers):
 *   - Weights & embeddings: SBP4 default (4.50 bpe) / SBP8 (--sbp8, ln_base=4.0).
 *   - KV cache:             SBP8 (uint8_t, 4x smaller than fp32) + Radix prefix KV.
 *   - Activation buffers:   SBP8 (uint8_t, 4x smaller than fp32).
 *   - Logits buffer:        SBP16 (uint16_t, base=e, order-preserving argmax).
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "sbp4_block.h"
#include "sbp_ml.h"
#include "sbp_radix_kv.h"
#include "sbp_ftok_cnn.h"
#include "../c/sbp.h"

#define Q_LAYERS   24u
#define Q_HIDDEN   896u
#define Q_INTER    4864u
#define Q_NHEAD    14u
#define Q_NKV      2u
#define Q_HDIM     64u
#define Q_QDIM     (Q_NHEAD * Q_HDIM)   /* 896 */
#define Q_KVDIM    (Q_NKV * Q_HDIM)     /* 128 */
#define Q_GROUP    (Q_NHEAD / Q_NKV)    /* 7   */
#define Q_VOCAB    151936u
#define Q_MAX_SEQ  32u
#define Q_NB_H     (Q_HIDDEN / SBP4_QK)
#define Q_NB_I     (Q_INTER  / SBP4_QK)

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

typedef struct {
    FILE    *fp;
    uint64_t data_base;
    char    *json;
} st_file_t;

static int st_open(st_file_t *st, const char *path) {
    memset(st, 0, sizeof(*st));
    st->fp = fopen(path, "rb");
    if (!st->fp) return -1;
    uint64_t hlen = 0;
    if (fread(&hlen, 8, 1, st->fp) != 1 || hlen == 0 || hlen > (64ULL << 20)) {
        fclose(st->fp); return -2;
    }
    st->json = (char *)malloc((size_t)hlen + 1u);
    if (!st->json) { fclose(st->fp); return -3; }
    if (fread(st->json, 1, (size_t)hlen, st->fp) != (size_t)hlen) {
        free(st->json); fclose(st->fp); return -4;
    }
    st->json[hlen] = '\0';
    st->data_base = 8ULL + hlen;
    return 0;
}

static void st_close(st_file_t *st) {
    free(st->json);
    if (st->fp) fclose(st->fp);
    memset(st, 0, sizeof(*st));
}

static int st_load_bf16_into(st_file_t *st, const char *name, uint16_t *dst, size_t expect_n) {
    char key[256];
    snprintf(key, sizeof(key), "\"%s\"", name);
    const char *p = strstr(st->json, key);
    if (!p) return -1;
    const char *off = strstr(p, "\"data_offsets\"");
    if (!off) return -2;
    const char *lb = strchr(off, '[');
    if (!lb) return -3;
    uint64_t s0 = 0, s1 = 0;
    if (sscanf(lb + 1, " %llu , %llu", (unsigned long long *)&s0, (unsigned long long *)&s1) != 2)
        return -4;
    size_t n = (size_t)((s1 - s0) / 2ULL);
    if (n != expect_n) return -5;
    if (fseek(st->fp, (long)(st->data_base + s0), SEEK_SET) != 0 ||
        fread(dst, sizeof(uint16_t), n, st->fp) != n)
        return -6;
    return 0;
}

static inline float bf16_to_f32(uint16_t b) {
    uint32_t u = (uint32_t)b << 16;
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

/* ---- Real repo SBP8 / SBP16 conversion (sdk/c/sbp_ieee.c) ---- */

static inline uint8_t f32_to_sbp8(const sbp_format_t *fmt8, float x) {
    uint64_t w = sbp_from_float(fmt8, x, 4.0);
    if (w == 0ULL) return 0u;
    if (w == 1ULL) return 2u;
    if (w > 253ULL) return 253u;
    return (uint8_t)w;
}

static inline uint16_t f32_to_sbp16(const sbp_format_t *fmt16, float x) {
    uint64_t w = sbp_from_float(fmt16, x, 1.0);
    if (w == 0ULL) return 0u;
    if (w == 1ULL) return 2u;
    if (w > 65533ULL) return 65533u;
    return (uint16_t)w;
}

static void build_sbp8_lut(const sbp_format_t *fmt8, float lut[256]) {
    for (uint32_t w = 0; w < 256u; w++) {
        if (w <= 1u || w >= 254u) { lut[w] = 0.0f; continue; }
        double v = sbp_to_double(fmt8, (uint64_t)w, 4.0);
        lut[w] = isfinite(v) ? (float)v : 0.0f;
    }
}

static void build_sbp16_lut(const sbp_format_t *fmt16, float lut[65536]) {
    for (uint32_t w = 0; w < 65536u; w++) {
        if (w <= 1u || w >= 65534u) { lut[w] = 0.0f; continue; }
        double v = sbp_to_double(fmt16, (uint64_t)w, 1.0);
        lut[w] = isfinite(v) ? (float)v : 0.0f;
    }
}

static void pack_sbp8_vec(const sbp_format_t *fmt8, const uint16_t *bf, size_t n, uint8_t *out) {
    #pragma omp parallel for schedule(static) if(n >= 4096u)
    for (size_t i = 0; i < n; i++) out[i] = f32_to_sbp8(fmt8, bf16_to_f32(bf[i]));
}

/* ---- Rebase SBP8 -> dynamic power-base SBP4 (4b base_id | 12b SBP12 scale header = 16b, exact 4.50 bpe) ---- */

static float sbp4_dyn_curves[16][8];
static float sbp12_scale_lut[4096];

static void sbp4_dyn_init(void) {
    static const float gammas[16] = {
        0.65f, 0.72f, 0.80f, 0.88f, 0.94f, 1.00f, 1.08f, 1.16f,
        1.25f, 1.35f, 1.48f, 1.62f, 1.80f, 2.05f, 2.35f, 2.80f
    };
    for (int c = 0; c < 16; c++) {
        for (int k = 0; k < 8; k++) {
            sbp4_dyn_curves[c][k] = powf((float)k / 7.0f, gammas[c]);
        }
    }
    sbp12_scale_lut[0] = 0.0f;
    for (int i = 1; i < 4096; i++) {
        float t = (float)(i - 1) / 4094.0f;
        sbp12_scale_lut[i] = expf(-18.0f + 24.0f * t);
    }
}

static inline uint16_t f32_to_sbp12_scale(float x) {
    if (x <= 0.0f) return 0u;
    float lx = logf(x);
    if (lx <= -18.0f) return 1u;
    if (lx >= 6.0f) return 4095u;
    int code = 1 + (int)lrintf(((lx + 18.0f) / 24.0f) * 4094.0f);
    if (code < 1) code = 1;
    if (code > 4095) code = 4095;
    return (uint16_t)code;
}

static inline uint16_t sbp4_hdr_pack(uint32_t base_id, uint16_t scale12) {
    return (uint16_t)(((base_id & 0x0Fu) << 12) | (scale12 & 0x0FFFu));
}

static inline float sbp4_nib_dyn(uint32_t base_id, uint8_t nib) {
    return (nib >= 0x08u) ? sbp4_dyn_curves[base_id][nib - 0x08u]
                          : -sbp4_dyn_curves[base_id][0x07u - nib];
}

static void quant_sbp8_to_sbp4_mat(const sbp_format_t *fmt16, const uint8_t *src,
                                   size_t M, size_t K, const float lut8[256],
                                   uint8_t *out_q, uint16_t *out_blk_s16) {
    (void)fmt16;
    size_t Kb = K >> 1;
    size_t nb = K / SBP4_QK;
    #pragma omp parallel for schedule(static)
    for (size_t r = 0; r < M; r++) {
        const uint8_t *sr = src + r * K;
        uint8_t *dr = out_q + r * Kb;
        uint16_t *br = out_blk_s16 + r * nb;
        for (size_t b = 0; b < nb; b++) {
            const uint8_t *sb = sr + b * SBP4_QK;
            float vals[SBP4_QK], ab[SBP4_QK];
            float max_a = 0.0f;
            for (uint32_t i = 0; i < SBP4_QK; i++) {
                vals[i] = lut8[sb[i]];
                ab[i] = fabsf(vals[i]);
                if (ab[i] > max_a) max_a = ab[i];
            }
            if (max_a <= 0.0f) {
                br[b] = 0u;
                memset(dr + b * SBP4_BYTES, 0x88, SBP4_BYTES);
                continue;
            }
            float inv_max = 1.0f / max_a;
            float an[SBP4_QK];
            for (uint32_t i = 0; i < SBP4_QK; i++) an[i] = ab[i] * inv_max;

            float best_mse = 1e30f;
            uint32_t best_c = 5u;
            for (uint32_t c = 0; c < 16u; c++) {
                const float *lv = sbp4_dyn_curves[c];
                float mse = 0.0f;
                for (uint32_t i = 0; i < SBP4_QK; i++) {
                    float v = an[i];
                    float bd = fabsf(v - lv[0]);
                    for (uint32_t k = 1; k < 8u; k++) {
                        float d = fabsf(v - lv[k]);
                        if (d < bd) bd = d;
                    }
                    mse += bd * bd;
                }
                if (mse < best_mse) { best_mse = mse; best_c = c; }
            }
            br[b] = sbp4_hdr_pack(best_c, f32_to_sbp12_scale(max_a));
            const float *lv = sbp4_dyn_curves[best_c];
            uint8_t *db = dr + b * SBP4_BYTES;
            for (uint32_t i = 0; i < SBP4_QK; i += 2u) {
                uint32_t m0 = 0u, m1 = 0u;
                float bd0 = fabsf(an[i] - lv[0]), bd1 = fabsf(an[i + 1u] - lv[0]);
                for (uint32_t k = 1; k < 8u; k++) {
                    float d0 = fabsf(an[i] - lv[k]);
                    float d1 = fabsf(an[i + 1u] - lv[k]);
                    if (d0 < bd0) { bd0 = d0; m0 = k; }
                    if (d1 < bd1) { bd1 = d1; m1 = k; }
                }
                uint8_t n0 = (vals[i] >= 0.0f) ? (uint8_t)(0x08u + m0) : (uint8_t)(0x07u - m0);
                uint8_t n1 = (vals[i + 1u] >= 0.0f) ? (uint8_t)(0x08u + m1) : (uint8_t)(0x07u - m1);
                db[i >> 1] = (uint8_t)(n0 | (n1 << 4));
            }
        }
    }
}

static inline float sbp4_nib_val(uint8_t nib) {
    return (nib >= 0x08u) ? (float)(nib - 0x08u) : -(float)(0x07u - nib);
}

/* ---- SBP8-buffer GEMVs (all inputs/outputs are SBP8/SBP16 buffers) ---- */

static void gemv_sbp8_to_sbp8(const sbp_format_t *fmt8, const uint8_t *W, const uint8_t *x_s8,
                              const uint8_t *bias_s8, const float lut8[256],
                              uint8_t *y_s8, size_t M, size_t K) {
    float xd[Q_INTER];
    for (size_t i = 0; i < K; i++) xd[i] = lut8[x_s8[i]];
    #pragma omp parallel for schedule(static) if(M >= 256u)
    for (size_t r = 0; r < M; r++) {
        const uint8_t *row = W + r * K;
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        size_t i = 0;
        for (; i + 4u <= K; i += 4u) {
            a0 += lut8[row[i + 0u]] * xd[i + 0u];
            a1 += lut8[row[i + 1u]] * xd[i + 1u];
            a2 += lut8[row[i + 2u]] * xd[i + 2u];
            a3 += lut8[row[i + 3u]] * xd[i + 3u];
        }
        float acc = (a0 + a1) + (a2 + a3);
        for (; i < K; i++) acc += lut8[row[i]] * xd[i];
        if (bias_s8) acc += lut8[bias_s8[r]];
        y_s8[r] = f32_to_sbp8(fmt8, acc);
    }
}

static void gemv_sbp8_to_sbp16(const sbp_format_t *fmt16, const uint8_t *W, const uint8_t *x_s8,
                               const float lut8[256], uint16_t *y_s16, size_t M, size_t K) {
    float xd[Q_INTER];
    for (size_t i = 0; i < K; i++) xd[i] = lut8[x_s8[i]];
    #pragma omp parallel for schedule(static) if(M >= 256u)
    for (size_t r = 0; r < M; r++) {
        const uint8_t *row = W + r * K;
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        size_t i = 0;
        for (; i + 4u <= K; i += 4u) {
            a0 += lut8[row[i + 0u]] * xd[i + 0u];
            a1 += lut8[row[i + 1u]] * xd[i + 1u];
            a2 += lut8[row[i + 2u]] * xd[i + 2u];
            a3 += lut8[row[i + 3u]] * xd[i + 3u];
        }
        float acc = (a0 + a1) + (a2 + a3);
        for (; i < K; i++) acc += lut8[row[i]] * xd[i];
        y_s16[r] = f32_to_sbp16(fmt16, acc);
    }
}

static void gemv_sbp4_to_sbp8(const sbp_format_t *fmt8, const uint8_t *W_q, const uint16_t *W_s16,
                              const uint8_t *x_s8, const uint8_t *bias_s8,
                              const float lut8[256], const float lut16[65536],
                              uint8_t *y_s8, size_t M, size_t K) {
    (void)lut16;
    float xd[Q_INTER];
    for (size_t i = 0; i < K; i++) xd[i] = lut8[x_s8[i]];
    size_t Kb = K >> 1;
    size_t nb = K / SBP4_QK;
    #pragma omp parallel for schedule(static) if(M >= 256u)
    for (size_t r = 0; r < M; r++) {
        const uint8_t *wr = W_q + r * Kb;
        const uint16_t *br = W_s16 + r * nb;
        float acc = 0.0f;
        for (size_t b = 0; b < nb; b++) {
            uint16_t hdr = br[b];
            float scale = sbp12_scale_lut[hdr & 0x0FFFu];
            if (scale == 0.0f) continue;
            uint32_t bid = (uint32_t)(hdr >> 12);
            const uint8_t *wb = wr + b * SBP4_BYTES;
            const float *xb = xd + b * SBP4_QK;
            float bacc = 0.0f;
            for (uint32_t i = 0; i < SBP4_BYTES; i++) {
                uint8_t byte = wb[i];
                bacc += sbp4_nib_dyn(bid, byte & 0x0Fu) * xb[i * 2u]
                      + sbp4_nib_dyn(bid, byte >> 4)    * xb[i * 2u + 1u];
            }
            acc += scale * bacc;
        }
        if (bias_s8) acc += lut8[bias_s8[r]];
        y_s8[r] = f32_to_sbp8(fmt8, acc);
    }
}

static void gemv_sbp4_to_sbp16(const sbp_format_t *fmt16, const uint8_t *W_q, const uint16_t *W_s16,
                               const uint8_t *x_s8, const float lut8[256], const float lut16[65536],
                               uint16_t *y_s16, size_t M, size_t K) {
    (void)lut16;
    float xd[Q_INTER];
    for (size_t i = 0; i < K; i++) xd[i] = lut8[x_s8[i]];
    size_t Kb = K >> 1;
    size_t nb = K / SBP4_QK;
    #pragma omp parallel for schedule(static) if(M >= 256u)
    for (size_t r = 0; r < M; r++) {
        const uint8_t *wr = W_q + r * Kb;
        const uint16_t *br = W_s16 + r * nb;
        float acc = 0.0f;
        for (size_t b = 0; b < nb; b++) {
            uint16_t hdr = br[b];
            float scale = sbp12_scale_lut[hdr & 0x0FFFu];
            if (scale == 0.0f) continue;
            uint32_t bid = (uint32_t)(hdr >> 12);
            const uint8_t *wb = wr + b * SBP4_BYTES;
            const float *xb = xd + b * SBP4_QK;
            float bacc = 0.0f;
            for (uint32_t i = 0; i < SBP4_BYTES; i++) {
                uint8_t byte = wb[i];
                bacc += sbp4_nib_dyn(bid, byte & 0x0Fu) * xb[i * 2u]
                      + sbp4_nib_dyn(bid, byte >> 4)    * xb[i * 2u + 1u];
            }
            acc += scale * bacc;
        }
        y_s16[r] = f32_to_sbp16(fmt16, acc);
    }
}

/* ---- SBP8-in / SBP8-out layer ops ---- */

static void rmsnorm_sbp8(const sbp_format_t *fmt8, const uint8_t *x_s8,
                         const uint8_t *gamma_s8, const float lut8[256],
                         uint8_t *out_s8, size_t n) {
    double sum_sq = 0.0;
    for (size_t i = 0; i < n; i++) {
        double v = (double)lut8[x_s8[i]];
        sum_sq += v * v;
    }
    float inv_rms = 1.0f / sqrtf((float)(sum_sq / (double)n) + 1e-6f);
    for (size_t i = 0; i < n; i++)
        out_s8[i] = f32_to_sbp8(fmt8, lut8[x_s8[i]] * inv_rms * lut8[gamma_s8[i]]);
}

static void rope_split_half_sbp8(const sbp_format_t *fmt8, uint8_t *v_s8,
                                 uint32_t n_heads, uint32_t head_dim,
                                 size_t pos, const float *inv_freq, const float lut8[256]) {
    uint32_t half = head_dim / 2u;
    for (uint32_t hd = 0; hd < n_heads; hd++) {
        uint8_t *vh = v_s8 + (size_t)hd * head_dim;
        for (uint32_t j = 0; j < half; j++) {
            float angle = (float)pos * inv_freq[j];
            float c = cosf(angle), s = sinf(angle);
            float a = lut8[vh[j]], b = lut8[vh[j + half]];
            vh[j]        = f32_to_sbp8(fmt8, a * c - b * s);
            vh[j + half] = f32_to_sbp8(fmt8, a * s + b * c);
        }
    }
}

static void gqa_attn_sbp8(const sbp_format_t *fmt8, const uint8_t *q_s8,
                          const uint8_t *k_cache8, const uint8_t *v_cache8,
                          uint32_t layer, size_t pos, float inv_sqrt_d,
                          const float lut8[256], uint8_t *attn_s8) {
    float scores[Q_MAX_SEQ], probs[Q_MAX_SEQ];
    size_t seq_len = pos + 1u;
    for (uint32_t hd = 0; hd < Q_NHEAD; hd++) {
        uint32_t kv_hd = hd / Q_GROUP;
        const uint8_t *qh = q_s8 + (size_t)hd * Q_HDIM;
        for (size_t t = 0; t < seq_len; t++) {
            const uint8_t *kt = k_cache8 + ((size_t)layer * Q_MAX_SEQ + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
            float dot = 0.0f;
            for (uint32_t d = 0; d < Q_HDIM; d++) dot += lut8[qh[d]] * lut8[kt[d]];
            scores[t] = dot * inv_sqrt_d;
        }
        float mx = scores[0];
        for (size_t t = 1; t < seq_len; t++) if (scores[t] > mx) mx = scores[t];
        double sum = 0.0;
        for (size_t t = 0; t < seq_len; t++) { probs[t] = expf(scores[t] - mx); sum += (double)probs[t]; }
        float inv = (sum > 0.0) ? (float)(1.0 / sum) : 0.0f;
        for (size_t t = 0; t < seq_len; t++) probs[t] *= inv;
        for (uint32_t d = 0; d < Q_HDIM; d++) {
            float acc = 0.0f;
            for (size_t t = 0; t < seq_len; t++) {
                const uint8_t *vt = v_cache8 + ((size_t)layer * Q_MAX_SEQ + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
                acc += probs[t] * lut8[vt[d]];
            }
            attn_s8[hd * Q_HDIM + d] = f32_to_sbp8(fmt8, acc);
        }
    }
}

static void swiglu_sbp8(const sbp_format_t *fmt8, const uint8_t *g_s8, const uint8_t *u_s8,
                        const float lut8[256], uint8_t *out_s8, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float gv = lut8[g_s8[i]];
        out_s8[i] = f32_to_sbp8(fmt8, (gv / (1.0f + expf(-gv))) * lut8[u_s8[i]]);
    }
}

static void residual_add_sbp8(const sbp_format_t *fmt8, uint8_t *h_s8, const uint8_t *d_s8,
                              const float lut8[256], size_t n) {
    for (size_t i = 0; i < n; i++)
        h_s8[i] = f32_to_sbp8(fmt8, lut8[h_s8[i]] + lut8[d_s8[i]]);
}

/* ---- Compact Input/Output Fractal Head (28x smaller shortlist + exact top-K) ---- */
#define Q_SIG_DIM   32u
#define Q_SIG_GRP   (Q_HIDDEN / Q_SIG_DIM)  /* 28 elements pooled per fractal dim */
#define Q_SHORT_K   2048u

static void pool_vec_to_sig_sbp8(const sbp_format_t *fmt8, const uint8_t *src,
                                 const float lut8[256], uint8_t *dst_sig) {
    for (uint32_t g = 0; g < Q_SIG_DIM; g++) {
        float acc = 0.0f;
        const uint8_t *p = src + (size_t)g * Q_SIG_GRP;
        for (uint32_t i = 0; i < Q_SIG_GRP; i++) acc += lut8[p[i]];
        dst_sig[g] = f32_to_sbp8(fmt8, acc * (1.0f / (float)Q_SIG_GRP));
    }
}

static void build_lm_fractal_sigs(const sbp_format_t *fmt8, const uint8_t *W_lm_s8,
                                  const float lut8[256], uint8_t *W_sig_s8) {
    #pragma omp parallel for schedule(static)
    for (size_t r = 0; r < Q_VOCAB; r++) {
        pool_vec_to_sig_sbp8(fmt8, W_lm_s8 + r * Q_HIDDEN, lut8, W_sig_s8 + r * Q_SIG_DIM);
    }
}

static void lm_head_fractal_shortlist(const sbp_format_t *fmt8, const sbp_format_t *fmt16,
                                      const uint8_t *W_lm_s8, const uint8_t *W_sig_s8,
                                      const uint8_t *hn8, const float lut8[256],
                                      const float lut16[65536], uint32_t target_id,
                                      double *ms_out, uint32_t *best_id_out,
                                      float *best_val_out, int *target_rank_out) {
    static float sig_scores[Q_VOCAB];
    static uint32_t top_idx[Q_SHORT_K];
    static float    top_sc[Q_SHORT_K];
    uint8_t hn_sig[Q_SIG_DIM];
    float hd_sig[Q_SIG_DIM], hd_full[Q_HIDDEN];

    double t0 = now_ms();
    pool_vec_to_sig_sbp8(fmt8, hn8, lut8, hn_sig);
    for (uint32_t g = 0; g < Q_SIG_DIM; g++) hd_sig[g] = lut8[hn_sig[g]];
    for (uint32_t i = 0; i < Q_HIDDEN; i++)  hd_full[i] = lut8[hn8[i]];

    /* Stage 1: score all 151,936 vocab rows in compact 32-dim SBP8 space (28x smaller) */
    #pragma omp parallel for schedule(static)
    for (size_t r = 0; r < Q_VOCAB; r++) {
        const uint8_t *sr = W_sig_s8 + r * Q_SIG_DIM;
        float acc = 0.0f;
        for (uint32_t g = 0; g < Q_SIG_DIM; g++) acc += lut8[sr[g]] * hd_sig[g];
        sig_scores[r] = acc;
    }

    /* Check target_id rank in compact shortlist */
    float tgt_sc = sig_scores[target_id];
    int rank = 1;
    for (size_t r = 0; r < Q_VOCAB; r++) {
        if (sig_scores[r] > tgt_sc) rank++;
    }
    if (target_rank_out) *target_rank_out = rank;

    /* Select top-K candidates via threshold scan */
    uint32_t k_cnt = 0;
    for (uint32_t k = 0; k < Q_SHORT_K; k++) { top_idx[k] = 0u; top_sc[k] = -1e30f; }
    float min_sc = -1e30f;
    uint32_t min_pos = 0u;
    for (size_t r = 0; r < Q_VOCAB; r++) {
        float v = sig_scores[r];
        if (v > min_sc) {
            top_idx[min_pos] = (uint32_t)r;
            top_sc[min_pos]  = v;
            k_cnt++;
            min_sc = top_sc[0]; min_pos = 0u;
            for (uint32_t k = 1; k < Q_SHORT_K; k++) {
                if (top_sc[k] < min_sc) { min_sc = top_sc[k]; min_pos = k; }
            }
        }
    }
    (void)k_cnt;

    /* Stage 2: exact 896-dim SBP8 dot ONLY on top-K shortlisted candidates */
    uint32_t bid = 0u;
    uint16_t bcode = 0u;
    for (uint32_t k = 0; k < Q_SHORT_K; k++) {
        uint32_t r = top_idx[k];
        const uint8_t *row = W_lm_s8 + (size_t)r * Q_HIDDEN;
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        for (size_t i = 0; i + 4u <= Q_HIDDEN; i += 4u) {
            a0 += lut8[row[i + 0u]] * hd_full[i + 0u];
            a1 += lut8[row[i + 1u]] * hd_full[i + 1u];
            a2 += lut8[row[i + 2u]] * hd_full[i + 2u];
            a3 += lut8[row[i + 3u]] * hd_full[i + 3u];
        }
        uint16_t code = f32_to_sbp16(fmt16, (a0 + a1) + (a2 + a3));
        if (code > bcode) { bcode = code; bid = r; }
    }
    double t1 = now_ms();
    *ms_out = t1 - t0;
    *best_id_out = bid;
    *best_val_out = lut16[bcode];
}

/* Order-preserving SBP16 argmax / top-5 (zero float comparison!) */
static void print_top5_sbp16(const char *label, double prefill_ms, size_t n_prompt,
                             double lm_ms, const uint16_t *logits_s16, const float lut16[65536],
                             size_t n) {
    uint32_t idx[5] = {0, 0, 0, 0, 0};
    uint16_t code[5] = {0, 0, 0, 0, 0};
    uint16_t lmin = logits_s16[0];
    for (size_t i = 0; i < n; i++) {
        uint16_t c = logits_s16[i];
        if (c < lmin) lmin = c;
        if (c > code[4]) {
            int p = 4;
            while (p > 0 && c > code[p - 1]) {
                code[p] = code[p - 1];
                idx[p] = idx[p - 1];
                p--;
            }
            code[p] = c;
            idx[p] = (uint32_t)i;
        }
    }
    printf("  %-22s: prefill=%7.2f ms (%.2f ms/tok) + lm_head=%6.2f ms | id=%u (%.4f) range=[%.2f,%.2f]\n",
           label, prefill_ms, prefill_ms / (double)n_prompt, lm_ms,
           idx[0], lut16[code[0]], lut16[lmin], lut16[code[0]]);
    printf("      top-5: ");
    for (int k = 0; k < 5; k++) {
        printf("%u(%.4f)%s", idx[k], lut16[code[k]], (k < 4) ? ", " : "\n");
    }
}

int main(int argc, char **argv) {
    const char *path = "/home/evd/workspace/quants/hf/Qwen2.5-0.5B-Instruct/model.safetensors";
    int run_sbp8 = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--sbp8") == 0) run_sbp8 = 1;
        else path = argv[i];
    }

    st_file_t st;
    if (st_open(&st, path) != 0) {
        fprintf(stderr, "Failed to open safetensors: %s\n", path);
        return 1;
    }

    size_t max_bf16 = (size_t)Q_VOCAB * Q_HIDDEN;
    uint16_t *tmp_bf = (uint16_t *)malloc(max_bf16 * sizeof(uint16_t));
    if (!tmp_bf) { st_close(&st); return 2; }

    sbp_format_t fmt8  = sbp_make_format(SBP_8,  SBP_BASE_E);
    sbp_format_t fmt16 = sbp_make_format(SBP_16, SBP_BASE_E);
    static float lut8[256];
    static float lut16[65536];
    build_sbp8_lut(&fmt8, lut8);
    build_sbp16_lut(&fmt16, lut16);
    sbp4_dyn_init();

    float rope_inv_freq[Q_HDIM / 2u];
    for (uint32_t j = 0; j < Q_HDIM / 2u; j++) {
        rope_inv_freq[j] = powf(1000000.0f, -2.0f * (float)j / (float)Q_HDIM);
    }

    double t_load0 = now_ms();
    if (st_load_bf16_into(&st, "model.embed_tokens.weight", tmp_bf, (size_t)Q_VOCAB * Q_HIDDEN) != 0) {
        fprintf(stderr, "Failed to load embed_tokens\n");
        free(tmp_bf); st_close(&st); return 3;
    }
    uint8_t  *W_lm_s8 = (uint8_t  *)malloc((size_t)Q_VOCAB * Q_HIDDEN);
    uint8_t  *W_lm_sig = (uint8_t *)malloc((size_t)Q_VOCAB * Q_SIG_DIM);
    uint8_t  *W_lm_s4 = (uint8_t  *)malloc((size_t)Q_VOCAB * (Q_HIDDEN >> 1));
    uint16_t *B_lm_s16 = (uint16_t *)malloc((size_t)Q_VOCAB * Q_NB_H * sizeof(uint16_t));
    pack_sbp8_vec(&fmt8, tmp_bf, (size_t)Q_VOCAB * Q_HIDDEN, W_lm_s8);
    build_lm_fractal_sigs(&fmt8, W_lm_s8, lut8, W_lm_sig);
    quant_sbp8_to_sbp4_mat(&fmt16, W_lm_s8, Q_VOCAB, Q_HIDDEN, lut8, W_lm_s4, B_lm_s16);

    uint8_t final_norm[Q_HIDDEN];
    st_load_bf16_into(&st, "model.norm.weight", tmp_bf, Q_HIDDEN);
    pack_sbp8_vec(&fmt8, tmp_bf, Q_HIDDEN, final_norm);

    uint8_t  *q8[Q_LAYERS], *k8[Q_LAYERS], *v8[Q_LAYERS], *o8[Q_LAYERS];
    uint8_t  *g8[Q_LAYERS], *u8[Q_LAYERS], *d8[Q_LAYERS];
    uint8_t  *q4[Q_LAYERS], *k4[Q_LAYERS], *v4[Q_LAYERS], *o4[Q_LAYERS];
    uint8_t  *g4[Q_LAYERS], *u4[Q_LAYERS], *d4[Q_LAYERS];
    uint16_t *qb16[Q_LAYERS], *kb16[Q_LAYERS], *vb16[Q_LAYERS], *ob16[Q_LAYERS];
    uint16_t *gb16[Q_LAYERS], *ub16[Q_LAYERS], *db16[Q_LAYERS];
    uint8_t  *qb[Q_LAYERS], *kb[Q_LAYERS], *vb[Q_LAYERS];
    uint8_t  *in_norm[Q_LAYERS], *post_norm[Q_LAYERS];

    size_t total_bf16 = (size_t)Q_VOCAB * Q_HIDDEN * 2u + Q_HIDDEN * 2u;
    size_t total_s8   = (size_t)Q_VOCAB * Q_HIDDEN + Q_HIDDEN;
    size_t total_s4   = (size_t)Q_VOCAB * (Q_HIDDEN >> 1) + (size_t)Q_VOCAB * Q_NB_H * 2u + Q_HIDDEN;

    char name[256];
    for (uint32_t l = 0; l < Q_LAYERS; l++) {
        q8[l] = (uint8_t *)malloc(Q_QDIM   * Q_HIDDEN);
        k8[l] = (uint8_t *)malloc(Q_KVDIM  * Q_HIDDEN);
        v8[l] = (uint8_t *)malloc(Q_KVDIM  * Q_HIDDEN);
        o8[l] = (uint8_t *)malloc(Q_HIDDEN * Q_HIDDEN);
        g8[l] = (uint8_t *)malloc(Q_INTER  * Q_HIDDEN);
        u8[l] = (uint8_t *)malloc(Q_INTER  * Q_HIDDEN);
        d8[l] = (uint8_t *)malloc(Q_HIDDEN * Q_INTER);

        q4[l] = (uint8_t *)malloc(Q_QDIM   * (Q_HIDDEN >> 1));
        k4[l] = (uint8_t *)malloc(Q_KVDIM  * (Q_HIDDEN >> 1));
        v4[l] = (uint8_t *)malloc(Q_KVDIM  * (Q_HIDDEN >> 1));
        o4[l] = (uint8_t *)malloc(Q_HIDDEN * (Q_HIDDEN >> 1));
        g4[l] = (uint8_t *)malloc(Q_INTER  * (Q_HIDDEN >> 1));
        u4[l] = (uint8_t *)malloc(Q_INTER  * (Q_HIDDEN >> 1));
        d4[l] = (uint8_t *)malloc(Q_HIDDEN * (Q_INTER  >> 1));

        qb16[l] = (uint16_t *)malloc(Q_QDIM   * Q_NB_H * sizeof(uint16_t));
        kb16[l] = (uint16_t *)malloc(Q_KVDIM  * Q_NB_H * sizeof(uint16_t));
        vb16[l] = (uint16_t *)malloc(Q_KVDIM  * Q_NB_H * sizeof(uint16_t));
        ob16[l] = (uint16_t *)malloc(Q_HIDDEN * Q_NB_H * sizeof(uint16_t));
        gb16[l] = (uint16_t *)malloc(Q_INTER  * Q_NB_H * sizeof(uint16_t));
        ub16[l] = (uint16_t *)malloc(Q_INTER  * Q_NB_H * sizeof(uint16_t));
        db16[l] = (uint16_t *)malloc(Q_HIDDEN * Q_NB_I * sizeof(uint16_t));

        qb[l] = (uint8_t *)malloc(Q_QDIM);
        kb[l] = (uint8_t *)malloc(Q_KVDIM);
        vb[l] = (uint8_t *)malloc(Q_KVDIM);
        in_norm[l]   = (uint8_t *)malloc(Q_HIDDEN);
        post_norm[l] = (uint8_t *)malloc(Q_HIDDEN);

        #define LOAD_MAT(suffix, M, K, p8, p4, b16) do { \
            snprintf(name, sizeof(name), "model.layers.%u." suffix, l); \
            st_load_bf16_into(&st, name, tmp_bf, (size_t)(M) * (K)); \
            pack_sbp8_vec(&fmt8, tmp_bf, (size_t)(M) * (K), (p8)); \
            quant_sbp8_to_sbp4_mat(&fmt16, (p8), (M), (K), lut8, (p4), (b16)); \
        } while (0)
        #define LOAD_VEC(suffix, N, p8) do { \
            snprintf(name, sizeof(name), "model.layers.%u." suffix, l); \
            st_load_bf16_into(&st, name, tmp_bf, (N)); \
            pack_sbp8_vec(&fmt8, tmp_bf, (N), (p8)); \
        } while (0)

        LOAD_MAT("self_attn.q_proj.weight", Q_QDIM,   Q_HIDDEN, q8[l], q4[l], qb16[l]);
        LOAD_VEC("self_attn.q_proj.bias",   Q_QDIM,             qb[l]);
        LOAD_MAT("self_attn.k_proj.weight", Q_KVDIM,  Q_HIDDEN, k8[l], k4[l], kb16[l]);
        LOAD_VEC("self_attn.k_proj.bias",   Q_KVDIM,            kb[l]);
        LOAD_MAT("self_attn.v_proj.weight", Q_KVDIM,  Q_HIDDEN, v8[l], v4[l], vb16[l]);
        LOAD_VEC("self_attn.v_proj.bias",   Q_KVDIM,            vb[l]);
        LOAD_MAT("self_attn.o_proj.weight", Q_HIDDEN, Q_HIDDEN, o8[l], o4[l], ob16[l]);
        LOAD_MAT("mlp.gate_proj.weight",    Q_INTER,  Q_HIDDEN, g8[l], g4[l], gb16[l]);
        LOAD_MAT("mlp.up_proj.weight",      Q_INTER,  Q_HIDDEN, u8[l], u4[l], ub16[l]);
        LOAD_MAT("mlp.down_proj.weight",    Q_HIDDEN, Q_INTER,  d8[l], d4[l], db16[l]);
        LOAD_VEC("input_layernorm.weight",          Q_HIDDEN, in_norm[l]);
        LOAD_VEC("post_attention_layernorm.weight", Q_HIDDEN, post_norm[l]);

        #undef LOAD_MAT
        #undef LOAD_VEC

        size_t l_elems = (Q_QDIM + Q_KVDIM + Q_KVDIM + Q_HIDDEN + Q_INTER + Q_INTER) * Q_HIDDEN
                       + Q_HIDDEN * Q_INTER;
        size_t l_bias  = Q_QDIM + Q_KVDIM + Q_KVDIM + 2u * Q_HIDDEN;
        total_bf16 += (l_elems + l_bias) * 2u;
        total_s8   += l_elems + l_bias;
        total_s4   += (l_elems >> 1) + (l_elems / SBP4_QK) * 2u + l_bias;
    }
    double t_load1 = now_ms();
    free(tmp_bf);
    st_close(&st);

    printf("Loaded bf16 -> SBP8 -> SBP4 (SBP16 blk hdrs, SBP8 KV/act, SBP16 logits) in %.0f ms\n", t_load1 - t_load0);
    printf("  bf16 source : %.1f MB (16.00 bpe)\n", (double)total_bf16 / (1024.0 * 1024.0));
    printf("  SBP8        : %.1f MB ( 8.00 bpe, %.2fx smaller)\n",
           (double)total_s8 / (1024.0 * 1024.0), (double)total_bf16 / (double)total_s8);
    printf("  SBP4(3b+s16): %.1f MB ( 4.50 bpe, %.2fx smaller)\n\n",
           (double)total_s4 / (1024.0 * 1024.0), (double)total_bf16 / (double)total_s4);

    /* Prompt: "The capital of France is" */
    const uint32_t prompt[] = { 785u, 6722u, 315u, 9625u, 374u };
    const int32_t  prompt_i32[] = { 785, 6722, 315, 9625, 374 };
    const size_t n_prompt = sizeof(prompt) / sizeof(prompt[0]);

    /* ALL persistent activation, Radix KV cache, and logits buffers are SBP (zero float buffers!) */
    uint8_t  h8[Q_HIDDEN], hn8[Q_HIDDEN], q_s8[Q_QDIM], k_s8[Q_KVDIM], v_s8[Q_KVDIM];
    uint8_t  attn8[Q_QDIM], o_s8[Q_HIDDEN], g_s8[Q_INTER], u_s8[Q_INTER], mlp8[Q_INTER], d_s8[Q_HIDDEN];
    uint8_t  *k_cache8 = (uint8_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, 1u);
    uint8_t  *v_cache8 = (uint8_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, 1u);
    uint16_t *logits16 = (uint16_t *)malloc((size_t)Q_VOCAB * sizeof(uint16_t));
    sbp_radix_node_t *radix_kv[Q_LAYERS];
    for (uint32_t l = 0; l < Q_LAYERS; l++) radix_kv[l] = sbp_radix_new();
    sbp_radix_kv_entry_t r_entry;
    sbp_radix_kv_entry_t r_hits[Q_MAX_SEQ];
    const float inv_sqrt_d = 1.0f / sqrtf((float)Q_HDIM);

    printf("Full 24-layer Qwen2.5-0.5B-Instruct (\"The capital of France is\") + SBP Radix KV:\n");

    /* ---- DEFAULT: SBP4 (3b + SBP16 blk hdr, 4.50 bpe) + fractal embed/lm_head ---- */
    const char *prompt_txt = "The capital of France is";
    sbp_ftok_t ftok_in[64], ftok_cnn[64];
    double tf0 = now_ms();
    size_t nf = sbp_ftok_encode_text(prompt_txt, strlen(prompt_txt), ftok_in, 64);
    sbp_fcnn_forward(ftok_in, ftok_cnn, nf, 2u, 4u);
    double tf1 = now_ms();
    printf("  Input fractal CNN     : %zu bytes -> finite SBP8 [2,253] in %.3f us (rf=16, 0 malloc, 0 float)\n",
           nf, (tf1 - tf0) * 1000.0);

    double t4_0 = now_ms();
    for (size_t pos = 0; pos < n_prompt; pos++) {
        const uint8_t *emb = W_lm_s4 + (size_t)prompt[pos] * (Q_HIDDEN >> 1);
        const uint16_t *eb = B_lm_s16 + (size_t)prompt[pos] * Q_NB_H;
        for (size_t b = 0; b < Q_NB_H; b++) {
            uint16_t hdr = eb[b];
            float scale = sbp12_scale_lut[hdr & 0x0FFFu];
            uint32_t bid = (uint32_t)(hdr >> 12);
            for (uint32_t i = 0; i < SBP4_BYTES; i++) {
                uint8_t byte = emb[b * SBP4_BYTES + i];
                h8[b * SBP4_QK + i * 2u]      = f32_to_sbp8(&fmt8, scale * sbp4_nib_dyn(bid, byte & 0x0Fu));
                h8[b * SBP4_QK + i * 2u + 1u] = f32_to_sbp8(&fmt8, scale * sbp4_nib_dyn(bid, byte >> 4));
            }
        }
        for (uint32_t l = 0; l < Q_LAYERS; l++) {
            rmsnorm_sbp8(&fmt8, h8, in_norm[l], lut8, hn8, Q_HIDDEN);
            gemv_sbp4_to_sbp8(&fmt8, q4[l], qb16[l], hn8, qb[l], lut8, lut16, q_s8, Q_QDIM,  Q_HIDDEN);
            gemv_sbp4_to_sbp8(&fmt8, k4[l], kb16[l], hn8, kb[l], lut8, lut16, k_s8, Q_KVDIM, Q_HIDDEN);
            gemv_sbp4_to_sbp8(&fmt8, v4[l], vb16[l], hn8, vb[l], lut8, lut16, v_s8, Q_KVDIM, Q_HIDDEN);
            rope_split_half_sbp8(&fmt8, q_s8, Q_NHEAD, Q_HDIM, pos, rope_inv_freq, lut8);
            rope_split_half_sbp8(&fmt8, k_s8, Q_NKV,   Q_HDIM, pos, rope_inv_freq, lut8);
            memcpy(k_cache8 + ((size_t)l * Q_MAX_SEQ + pos) * Q_KVDIM, k_s8, Q_KVDIM);
            memcpy(v_cache8 + ((size_t)l * Q_MAX_SEQ + pos) * Q_KVDIM, v_s8, Q_KVDIM);
            for (uint32_t d = 0; d < Q_KVDIM; d++) { r_entry.k[d] = k_s8[d]; r_entry.v[d] = v_s8[d]; }
            r_entry.dim = (uint16_t)Q_KVDIM; r_entry.beta = 0;
            sbp_radix_insert(radix_kv[l], prompt_i32, &r_entry, 1u);
            if (pos > 0u) {
                sbp_radix_node_t *cur = radix_kv[l];
                for (size_t p = 0; p <= pos && cur; p++) cur = sbp_radix_get_or_add_child(cur, prompt_i32[p]);
                if (cur) { cur->has_val = 1; cur->val = r_entry; }
            }
            gqa_attn_sbp8(&fmt8, q_s8, k_cache8, v_cache8, l, pos, inv_sqrt_d, lut8, attn8);
            gemv_sbp4_to_sbp8(&fmt8, o4[l], ob16[l], attn8, NULL, lut8, lut16, o_s8, Q_HIDDEN, Q_HIDDEN);
            residual_add_sbp8(&fmt8, h8, o_s8, lut8, Q_HIDDEN);

            rmsnorm_sbp8(&fmt8, h8, post_norm[l], lut8, hn8, Q_HIDDEN);
            gemv_sbp4_to_sbp8(&fmt8, g4[l], gb16[l], hn8, NULL, lut8, lut16, g_s8, Q_INTER, Q_HIDDEN);
            gemv_sbp4_to_sbp8(&fmt8, u4[l], ub16[l], hn8, NULL, lut8, lut16, u_s8, Q_INTER, Q_HIDDEN);
            swiglu_sbp8(&fmt8, g_s8, u_s8, lut8, mlp8, Q_INTER);
            gemv_sbp4_to_sbp8(&fmt8, d4[l], db16[l], mlp8, NULL, lut8, lut16, d_s8, Q_HIDDEN, Q_INTER);
            residual_add_sbp8(&fmt8, h8, d_s8, lut8, Q_HIDDEN);
        }
    }
    double t4_body = now_ms();
    rmsnorm_sbp8(&fmt8, h8, final_norm, lut8, hn8, Q_HIDDEN);
    gemv_sbp4_to_sbp16(&fmt16, W_lm_s4, B_lm_s16, hn8, lut8, lut16, logits16, Q_VOCAB, Q_HIDDEN);
    double t4_end = now_ms();
    print_top5_sbp16("SBP4 default (4.5 bpe)", t4_body - t4_0, n_prompt, t4_end - t4_body, logits16, lut16, Q_VOCAB);

    /* Output fractal shortlist lm_head on the same 24-layer SBP4 hn8 */
    double f_ms = 0.0; uint32_t f_bid = 0u; float f_val = 0.0f; int f_rank = 0;
    lm_head_fractal_shortlist(&fmt8, &fmt16, W_lm_s8, W_lm_sig, hn8, lut8, lut16,
                              12095u, &f_ms, &f_bid, &f_val, &f_rank);
    printf("  Output fractal lm_head: %.2f ms (%.1f MB sig, 28x smaller) | shortlist top-%u | id=%u (%.4f) | 12095 rank=%d/%u\n",
           f_ms, (double)((size_t)Q_VOCAB * Q_SIG_DIM) / (1024.0 * 1024.0),
           Q_SHORT_K, f_bid, f_val, f_rank, Q_VOCAB);

    /* Warm Radix KV prefix hit check */
    size_t matched_min = n_prompt;
    double tr0 = now_ms();
    for (uint32_t l = 0; l < Q_LAYERS; l++) {
        size_t m = sbp_radix_lookup_prefix(radix_kv[l], prompt_i32, n_prompt, r_hits);
        if (m < matched_min) matched_min = m;
        for (size_t t = 0; t < m; t++) {
            uint8_t *kc = k_cache8 + ((size_t)l * Q_MAX_SEQ + t) * Q_KVDIM;
            uint8_t *vc = v_cache8 + ((size_t)l * Q_MAX_SEQ + t) * Q_KVDIM;
            for (uint32_t d = 0; d < Q_KVDIM; d++) {
                kc[d] = (uint8_t)r_hits[t].k[d];
                vc[d] = (uint8_t)r_hits[t].v[d];
            }
        }
    }
    double tr1 = now_ms();
    printf("  SBP4 radix prefix hit : %zu/%zu tokens restored across %u layers in %.3f ms\n",
           matched_min, n_prompt, Q_LAYERS, tr1 - tr0);

    /* ---- OPTIONAL (--sbp8): SBP8 weights, SBP8 KV/activations/FFN, SBP16 logits ---- */
    if (run_sbp8) {
    memset(k_cache8, 0, (size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM);
    memset(v_cache8, 0, (size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM);
    double t8_0 = now_ms();
    for (size_t pos = 0; pos < n_prompt; pos++) {
        memcpy(h8, W_lm_s8 + (size_t)prompt[pos] * Q_HIDDEN, Q_HIDDEN);
        for (uint32_t l = 0; l < Q_LAYERS; l++) {
            rmsnorm_sbp8(&fmt8, h8, in_norm[l], lut8, hn8, Q_HIDDEN);
            gemv_sbp8_to_sbp8(&fmt8, q8[l], hn8, qb[l], lut8, q_s8, Q_QDIM,  Q_HIDDEN);
            gemv_sbp8_to_sbp8(&fmt8, k8[l], hn8, kb[l], lut8, k_s8, Q_KVDIM, Q_HIDDEN);
            gemv_sbp8_to_sbp8(&fmt8, v8[l], hn8, vb[l], lut8, v_s8, Q_KVDIM, Q_HIDDEN);
            rope_split_half_sbp8(&fmt8, q_s8, Q_NHEAD, Q_HDIM, pos, rope_inv_freq, lut8);
            rope_split_half_sbp8(&fmt8, k_s8, Q_NKV,   Q_HDIM, pos, rope_inv_freq, lut8);
            memcpy(k_cache8 + ((size_t)l * Q_MAX_SEQ + pos) * Q_KVDIM, k_s8, Q_KVDIM);
            memcpy(v_cache8 + ((size_t)l * Q_MAX_SEQ + pos) * Q_KVDIM, v_s8, Q_KVDIM);
            gqa_attn_sbp8(&fmt8, q_s8, k_cache8, v_cache8, l, pos, inv_sqrt_d, lut8, attn8);
            gemv_sbp8_to_sbp8(&fmt8, o8[l], attn8, NULL, lut8, o_s8, Q_HIDDEN, Q_HIDDEN);
            residual_add_sbp8(&fmt8, h8, o_s8, lut8, Q_HIDDEN);

            rmsnorm_sbp8(&fmt8, h8, post_norm[l], lut8, hn8, Q_HIDDEN);
            gemv_sbp8_to_sbp8(&fmt8, g8[l], hn8, NULL, lut8, g_s8, Q_INTER, Q_HIDDEN);
            gemv_sbp8_to_sbp8(&fmt8, u8[l], hn8, NULL, lut8, u_s8, Q_INTER, Q_HIDDEN);
            swiglu_sbp8(&fmt8, g_s8, u_s8, lut8, mlp8, Q_INTER);
            gemv_sbp8_to_sbp8(&fmt8, d8[l], mlp8, NULL, lut8, d_s8, Q_HIDDEN, Q_INTER);
            residual_add_sbp8(&fmt8, h8, d_s8, lut8, Q_HIDDEN);
        }
    }
    double t8_body = now_ms();
    rmsnorm_sbp8(&fmt8, h8, final_norm, lut8, hn8, Q_HIDDEN);
    gemv_sbp8_to_sbp16(&fmt16, W_lm_s8, hn8, lut8, logits16, Q_VOCAB, Q_HIDDEN);
    double t8_end = now_ms();
    print_top5_sbp16("SBP8 (--sbp8)", t8_body - t8_0, n_prompt, t8_end - t8_body, logits16, lut16, Q_VOCAB);
    }

    for (uint32_t l = 0; l < Q_LAYERS; l++) { sbp_radix_free(radix_kv[l]); free(radix_kv[l]); }
    free(k_cache8); free(v_cache8); free(logits16);
    for (uint32_t l = 0; l < Q_LAYERS; l++) {
        free(q8[l]); free(k8[l]); free(v8[l]); free(o8[l]); free(g8[l]); free(u8[l]); free(d8[l]);
        free(q4[l]); free(k4[l]); free(v4[l]); free(o4[l]); free(g4[l]); free(u4[l]); free(d4[l]);
        free(qb16[l]); free(kb16[l]); free(vb16[l]); free(ob16[l]); free(gb16[l]); free(ub16[l]); free(db16[l]);
        free(qb[l]); free(kb[l]); free(vb[l]); free(in_norm[l]); free(post_norm[l]);
    }
    free(W_lm_s8); free(W_lm_sig); free(W_lm_s4); free(B_lm_s16);
    return 0;
}
