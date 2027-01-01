/*
 * sbp_llm_runner.c — Clean GGUF Transformer Inference & Evaluation Runner
 *
 * Uses ONLY sdk/ml/sbp_ml.h for 100% of model computation:
 *   - Weights       : Geometric 4-bit SBP4  (sbp4_blk32_t, 4.50 bpe)
 *   - Activations &
 *     Accumulation  : Geometric 8-bit SBP8  (sbp8_blk32_t + P00F halve-and-square)
 *   - KV Cache      : Dynamic-Scale Polar8  (polar8_blk32_t, 1.03 B/elem)
 *   - Non-Linears   : Polar16               (RoPE, RMSNorm, Softmax, SwiGLU)
 *
 * Outer metric reporting (perplexity / KLD vs llama.cpp) lives strictly at
 * the final logit readout boundary in examples/ — ZERO floats inside sdk/ml/.
 */
#define _POSIX_C_SOURCE 199309L
#include "sbp_ml.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(_OPENMP)
#include <omp.h>
#endif

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

/* ========================================================================= */
/* Minimal GGUF v3 Reader (F32=0, F16=1, Q4_0=2, Q8_0=8)                     */
/* ========================================================================= */

typedef struct {
    char     name[128];
    uint32_t n_dims;
    uint64_t dims[4];
    uint32_t type;
    uint64_t offset;
} gguf_tensor_t;

typedef struct {
    FILE          *fp;
    uint64_t       n_tensors;
    uint64_t       data_offset;
    gguf_tensor_t *tensors;
    int32_t        n_layers;
    int32_t        d_model;
    int32_t        d_ff;
    int32_t        n_heads;
    int32_t        n_kv_heads;
    int32_t        vocab_size;
    float          rope_freq_base;
} gguf_file_t;

static void gguf_read_str(FILE *fp, char *buf, size_t cap) {
    uint64_t len = 0;
    if (fread(&len, 8, 1, fp) != 1) len = 0;
    size_t keep = (len < cap - 1u) ? (size_t)len : (cap - 1u);
    if (keep > 0) { if (fread(buf, 1, keep, fp) != keep) {} }
    buf[keep] = '\0';
    if (len > keep) fseek(fp, (long)(len - keep), SEEK_CUR);
}

static void gguf_skip_val(FILE *fp, uint32_t vt) {
    switch (vt) {
        case 0: case 1: case 7: fseek(fp, 1, SEEK_CUR); break;
        case 2: case 3:         fseek(fp, 2, SEEK_CUR); break;
        case 4: case 5: case 6: fseek(fp, 4, SEEK_CUR); break;
        case 10: case 11: case 12: fseek(fp, 8, SEEK_CUR); break;
        case 8: { uint64_t n = 0; if (fread(&n, 8, 1, fp) == 1) fseek(fp, (long)n, SEEK_CUR); break; }
        case 9: {
            uint32_t et = 0; uint64_t ln = 0;
            if (fread(&et, 4, 1, fp) != 1 || fread(&ln, 8, 1, fp) != 1) break;
            if (et == 8) { for (uint64_t i = 0; i < ln; ++i) gguf_skip_val(fp, 8); }
            else {
                size_t es = (et <= 1 || et == 7) ? 1u : (et <= 3) ? 2u : (et <= 6) ? 4u : 8u;
                fseek(fp, (long)(ln * es), SEEK_CUR);
            }
            break;
        }
        default: break;
    }
}

static int gguf_open(gguf_file_t *g, const char *path) {
    memset(g, 0, sizeof(*g));
    g->rope_freq_base = 1000000.0f;
    g->fp = fopen(path, "rb");
    if (!g->fp) { fprintf(stderr, "Cannot open %s\n", path); return -1; }
    char magic[4]; uint32_t ver = 0; uint64_t nt = 0, nkv = 0;
    if (fread(magic, 1, 4, g->fp) != 4 || memcmp(magic, "GGUF", 4) != 0) return -1;
    if (fread(&ver, 4, 1, g->fp) != 1 || fread(&nt, 8, 1, g->fp) != 1 || fread(&nkv, 8, 1, g->fp) != 1) return -1;
    g->n_tensors = nt;
    for (uint64_t i = 0; i < nkv; ++i) {
        char key[128]; uint32_t vt = 0;
        gguf_read_str(g->fp, key, sizeof(key));
        if (fread(&vt, 4, 1, g->fp) != 1) return -1;
        if (strstr(key, ".block_count") && vt == 4) { uint32_t v = 0; if (fread(&v, 4, 1, g->fp) == 1) g->n_layers = (int32_t)v; }
        else if (strstr(key, ".embedding_length") && vt == 4) { uint32_t v = 0; if (fread(&v, 4, 1, g->fp) == 1) g->d_model = (int32_t)v; }
        else if (strstr(key, ".feed_forward_length") && vt == 4) { uint32_t v = 0; if (fread(&v, 4, 1, g->fp) == 1) g->d_ff = (int32_t)v; }
        else if (strstr(key, ".attention.head_count_kv") && vt == 4) { uint32_t v = 0; if (fread(&v, 4, 1, g->fp) == 1) g->n_kv_heads = (int32_t)v; }
        else if (strstr(key, ".attention.head_count") && !strstr(key, "_kv") && vt == 4) { uint32_t v = 0; if (fread(&v, 4, 1, g->fp) == 1) g->n_heads = (int32_t)v; }
        else if (strstr(key, ".rope.freq_base") && vt == 6) { float v = 0; if (fread(&v, 4, 1, g->fp) == 1) g->rope_freq_base = v; }
        else gguf_skip_val(g->fp, vt);
    }
    g->tensors = (gguf_tensor_t *)calloc((size_t)nt, sizeof(gguf_tensor_t));
    for (uint64_t i = 0; i < nt; ++i) {
        gguf_read_str(g->fp, g->tensors[i].name, sizeof(g->tensors[i].name));
        if (fread(&g->tensors[i].n_dims, 4, 1, g->fp) != 1) return -1;
        for (uint32_t d = 0; d < g->tensors[i].n_dims && d < 4; ++d) {
            if (fread(&g->tensors[i].dims[d], 8, 1, g->fp) != 1) return -1;
        }
        if (fread(&g->tensors[i].type, 4, 1, g->fp) != 1 || fread(&g->tensors[i].offset, 8, 1, g->fp) != 1) return -1;
        if (strcmp(g->tensors[i].name, "token_embd.weight") == 0) {
            g->vocab_size = (int32_t)g->tensors[i].dims[1];
        }
    }
    long cur = ftell(g->fp);
    g->data_offset = (uint64_t)((cur + 31L) & ~31L);
    return 0;
}

static const gguf_tensor_t *gguf_find(const gguf_file_t *g, const char *name) {
    for (uint64_t i = 0; i < g->n_tensors; ++i) {
        if (strcmp(g->tensors[i].name, name) == 0) return &g->tensors[i];
    }
    return NULL;
}

static float fp16_to_f32(uint16_t h) {
    uint32_t s = ((uint32_t)h >> 15) & 1u;
    uint32_t e = ((uint32_t)h >> 10) & 31u;
    uint32_t f = (uint32_t)h & 1023u;
    uint32_t u = (e == 0) ? (s << 31) : (e == 31) ? ((s << 31) | (255u << 23) | (f << 13))
                                                  : ((s << 31) | ((e + 112u) << 23) | (f << 13));
    float out; memcpy(&out, &u, 4); return out;
}

/* Dequantize any GGUF tensor (F32/F16/Q4_0/Q8_0) to raw uint32_t IEEE-754 bits,
   then ingest strictly via sdk/ml/sbp_ml_f32bits_to_sbp4_blk / sbp8_blk! */
static uint32_t *gguf_read_as_f32bits(const gguf_file_t *g, const gguf_tensor_t *t, size_t *out_n) {
    size_t n = 1u;
    for (uint32_t d = 0; d < t->n_dims; ++d) n *= (size_t)t->dims[d];
    *out_n = n;
    uint32_t *bits = (uint32_t *)malloc(n * sizeof(uint32_t));
    fseek(g->fp, (long)(g->data_offset + t->offset), SEEK_SET);
    if (t->type == 0u) {
        if (fread(bits, 4, n, g->fp) != n) {}
    } else if (t->type == 1u) {
        uint16_t *h = (uint16_t *)malloc(n * 2u);
        if (fread(h, 2, n, g->fp) != n) {}
        for (size_t i = 0; i < n; ++i) { float v = fp16_to_f32(h[i]); memcpy(&bits[i], &v, 4); }
        free(h);
    } else if (t->type == 2u) { /* Q4_0: 18 B / 32 elems (f16 d + 16 B nibbles) */
        size_t nb = n / 32u;
        uint8_t *raw = (uint8_t *)malloc(nb * 18u);
        if (fread(raw, 18u, nb, g->fp) != nb) {}
        #pragma omp parallel for schedule(static)
        for (size_t b = 0; b < nb; ++b) {
            uint16_t dh; memcpy(&dh, raw + b * 18u, 2);
            float d = fp16_to_f32(dh);
            const uint8_t *qs = raw + b * 18u + 2u;
            for (size_t i = 0; i < 16u; ++i) {
                float v0 = ((float)((int)(qs[i] & 0x0Fu) - 8)) * d;
                float v1 = ((float)((int)((qs[i] >> 4) & 0x0Fu) - 8)) * d;
                memcpy(&bits[b * 32u + i],       &v0, 4);
                memcpy(&bits[b * 32u + i + 16u], &v1, 4);
            }
        }
        free(raw);
    } else if (t->type == 8u) { /* Q8_0: 34 B / 32 elems (f16 d + 32 int8) */
        size_t nb = n / 32u;
        uint8_t *raw = (uint8_t *)malloc(nb * 34u);
        if (fread(raw, 34u, nb, g->fp) != nb) {}
        #pragma omp parallel for schedule(static)
        for (size_t b = 0; b < nb; ++b) {
            uint16_t dh; memcpy(&dh, raw + b * 34u, 2);
            float d = fp16_to_f32(dh);
            const int8_t *qs = (const int8_t *)(raw + b * 34u + 2u);
            for (size_t i = 0; i < 32u; ++i) {
                float v = (float)qs[i] * d;
                memcpy(&bits[b * 32u + i], &v, 4);
            }
        }
        free(raw);
    } else {
        memset(bits, 0, n * 4u);
    }
    return bits;
}

static sbp4_blk32_t *load_sbp4_matrix(const gguf_file_t *g, const char *name) {
    const gguf_tensor_t *t = gguf_find(g, name);
    if (!t) { fprintf(stderr, "Missing tensor %s\n", name); exit(1); }
    size_t n = 0;
    uint32_t *bits = gguf_read_as_f32bits(g, t, &n);
    size_t nb = n / 32u;
    sbp4_blk32_t *out = (sbp4_blk32_t *)malloc(nb * sizeof(sbp4_blk32_t));
    sbp_ml_f32bits_to_sbp4_blk(bits, out, nb);
    free(bits);
    return out;
}

static sbp8_blk32_t *load_sbp8_vec_opt(const gguf_file_t *g, const char *name) {
    const gguf_tensor_t *t = gguf_find(g, name);
    if (!t) return NULL;
    size_t n = 0;
    uint32_t *bits = gguf_read_as_f32bits(g, t, &n);
    size_t nb = n / 32u;
    sbp8_blk32_t *out = (sbp8_blk32_t *)malloc(nb * sizeof(sbp8_blk32_t));
    sbp_ml_f32bits_to_sbp8_blk(bits, out, nb);
    free(bits);
    return out;
}

static sbp_polar16_t *load_polar16_norm(const gguf_file_t *g, const char *name) {
    sbp8_blk32_t *s8 = load_sbp8_vec_opt(g, name);
    if (!s8) { fprintf(stderr, "Missing norm %s\n", name); exit(1); }
    const gguf_tensor_t *t = gguf_find(g, name);
    size_t n = (size_t)t->dims[0];
    sbp_polar16_t *p16 = (sbp_polar16_t *)malloc(n * sizeof(sbp_polar16_t));
    for (size_t b = 0; b < n / 32u; ++b) sbp_ml_s8_to_p16_n(s8[b].ws, p16 + b * 32u, 32u);
    free(s8);
    return p16;
}

/* ========================================================================= */
/* SBP Transformer Model & Forward Pass (100% sdk/ml/sbp_ml.h)               */
/* ========================================================================= */

typedef struct {
    sbp_polar16_t *attn_norm, *ffn_norm;
    sbp4_blk32_t  *wq, *wk, *wv, *wo, *wgate, *wup, *wdown;
    sbp8_blk32_t  *bq, *bk, *bv;
} sbp_layer_t;

typedef struct {
    int32_t       n_layers, d_model, d_ff, n_heads, n_kv_heads, head_dim, vocab;
    size_t        d_blks, ff_blks, kv_blks, h_blks;
    sbp4_blk32_t *tok_emb;
    sbp_polar16_t *out_norm;
    sbp_layer_t  *layers;
    /* Dynamic-Scale Polar8 KV Cache: [n_layers][max_seq][n_kv_heads * h_blks] */
    polar8_blk32_t *k_cache, *v_cache;
    int32_t        *rope_table; /* [max_seq * head_dim] phase angles in [0..255] */
    size_t          max_seq;
} sbp_llm_t;

static void build_rope_table(sbp_llm_t *m, float freq_base) {
    m->rope_table = (int32_t *)malloc(m->max_seq * (size_t)m->head_dim * sizeof(int32_t));
    for (size_t pos = 0; pos < m->max_seq; ++pos) {
        for (int32_t i = 0; i < m->head_dim; ++i) {
            double theta = (double)pos / pow((double)freq_base, (double)(2 * (i / 2)) / (double)m->head_dim);
            int32_t turn = (int32_t)llround(theta * (256.0 / (2.0 * 3.14159265358979323846))) & 255;
            m->rope_table[pos * (size_t)m->head_dim + (size_t)i] = turn;
        }
    }
}

static void sbp_llm_load(sbp_llm_t *m, const char *gguf_path, size_t max_seq) {
    gguf_file_t g;
    if (gguf_open(&g, gguf_path) != 0) exit(1);
    m->n_layers   = g.n_layers;
    m->d_model    = g.d_model;
    m->d_ff       = g.d_ff;
    m->n_heads    = g.n_heads;
    m->n_kv_heads = g.n_kv_heads;
    m->head_dim   = g.d_model / g.n_heads;
    m->vocab      = g.vocab_size;
    m->d_blks     = (size_t)m->d_model / 32u;
    m->ff_blks    = (size_t)m->d_ff / 32u;
    m->h_blks     = (size_t)m->head_dim / 32u;
    m->kv_blks    = (size_t)m->n_kv_heads * m->h_blks;
    m->max_seq    = max_seq;

    double t0 = now_ms();
    m->tok_emb  = load_sbp4_matrix(&g, "token_embd.weight");
    m->out_norm = load_polar16_norm(&g, "output_norm.weight");
    m->layers   = (sbp_layer_t *)calloc((size_t)m->n_layers, sizeof(sbp_layer_t));

    for (int32_t l = 0; l < m->n_layers; ++l) {
        char nm[128];
        snprintf(nm, sizeof(nm), "blk.%d.attn_norm.weight", l); m->layers[l].attn_norm = load_polar16_norm(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.ffn_norm.weight",  l); m->layers[l].ffn_norm  = load_polar16_norm(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.attn_q.weight",    l); m->layers[l].wq        = load_sbp4_matrix(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.attn_k.weight",    l); m->layers[l].wk        = load_sbp4_matrix(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.attn_v.weight",    l); m->layers[l].wv        = load_sbp4_matrix(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.attn_output.weight",l);m->layers[l].wo        = load_sbp4_matrix(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.ffn_gate.weight",  l); m->layers[l].wgate     = load_sbp4_matrix(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.ffn_up.weight",    l); m->layers[l].wup       = load_sbp4_matrix(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.ffn_down.weight",  l); m->layers[l].wdown     = load_sbp4_matrix(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.attn_q.bias",      l); m->layers[l].bq        = load_sbp8_vec_opt(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.attn_k.bias",      l); m->layers[l].bk        = load_sbp8_vec_opt(&g, nm);
        snprintf(nm, sizeof(nm), "blk.%d.attn_v.bias",      l); m->layers[l].bv        = load_sbp8_vec_opt(&g, nm);
    }

    size_t kv_tot = (size_t)m->n_layers * max_seq * m->kv_blks;
    m->k_cache = (polar8_blk32_t *)calloc(kv_tot, sizeof(polar8_blk32_t));
    m->v_cache = (polar8_blk32_t *)calloc(kv_tot, sizeof(polar8_blk32_t));
    build_rope_table(m, g.rope_freq_base);

    double dt = now_ms() - t0;
    size_t kv_bytes_p8  = kv_tot * sizeof(polar8_blk32_t) * 2u;
    size_t kv_bytes_f16 = (size_t)m->n_layers * max_seq * (size_t)(m->n_kv_heads * m->head_dim) * 4u;
    printf("Loaded GGUF -> SBP4/SBP8/Polar8-KV/Polar16 in %.1f ms [%s, OMP=%d]\n",
           dt, sbp_ml_isa_name(),
#if defined(_OPENMP)
           omp_get_max_threads()
#else
           1
#endif
    );
    printf("  Arch: %dL, d=%d, ff=%d, Q=%d/KV=%d (hd=%d), vocab=%d\n",
           m->n_layers, m->d_model, m->d_ff, m->n_heads, m->n_kv_heads, m->head_dim, m->vocab);
    printf("  KV Cache (T=%zu): Polar8=%.2f KB vs FP16=%.2f KB (%.2fx smaller)\n",
           max_seq, (double)kv_bytes_p8 / 1024.0, (double)kv_bytes_f16 / 1024.0,
           (double)kv_bytes_f16 / (double)kv_bytes_p8);

    free(g.tensors);
    fclose(g.fp);
}

static void sbp_llm_step(sbp_llm_t *m, int32_t tok, size_t pos, sbp8_blk32_t *logits_out,
                         int compute_logits, int32_t hs_k,
                         double *t_gemv, double *t_attn, double *t_nonlin) {
    sbp8_blk32_t *x    = (sbp8_blk32_t *)malloc(m->d_blks  * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *xn   = (sbp8_blk32_t *)malloc(m->d_blks  * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *q    = (sbp8_blk32_t *)malloc(m->d_blks  * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *k    = (sbp8_blk32_t *)malloc(m->kv_blks * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *v    = (sbp8_blk32_t *)malloc(m->kv_blks * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *ao   = (sbp8_blk32_t *)malloc(m->d_blks  * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *proj = (sbp8_blk32_t *)malloc(m->d_blks  * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *fg   = (sbp8_blk32_t *)malloc(m->ff_blks * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *fu   = (sbp8_blk32_t *)malloc(m->ff_blks * sizeof(sbp8_blk32_t));
    sbp8_blk32_t *fa   = (sbp8_blk32_t *)malloc(m->ff_blks * sizeof(sbp8_blk32_t));
    sbp_polar16_t *pg  = (sbp_polar16_t *)malloc((size_t)m->d_ff * sizeof(sbp_polar16_t));
    sbp_polar16_t *pu  = (sbp_polar16_t *)malloc((size_t)m->d_ff * sizeof(sbp_polar16_t));
    sbp_polar16_t *po  = (sbp_polar16_t *)malloc((size_t)m->d_ff * sizeof(sbp_polar16_t));

    if (tok < 0 || tok >= m->vocab) tok = 0;
    sbp_ml_s4_blk_to_s8_blk(m->tok_emb + (size_t)tok * m->d_blks, x, m->d_blks);
    const int32_t *rope = m->rope_table + pos * (size_t)m->head_dim;

    for (int32_t l = 0; l < m->n_layers; ++l) {
        sbp_layer_t *L = &m->layers[l];
        size_t l_off = (size_t)l * m->max_seq * m->kv_blks;
        polar8_blk32_t *kc = m->k_cache + l_off;
        polar8_blk32_t *vc = m->v_cache + l_off;

        double t0 = now_ms();
        sbp_ml_rmsnorm_s8(x, L->attn_norm, xn, 1u, m->d_blks, hs_k);
        *t_nonlin += now_ms() - t0;

        t0 = now_ms();
        sbp_ml_gemv(L->wq, xn, q, (size_t)m->d_model, m->d_blks, hs_k);
        sbp_ml_gemv(L->wk, xn, k, (size_t)(m->n_kv_heads * m->head_dim), m->d_blks, hs_k);
        sbp_ml_gemv(L->wv, xn, v, (size_t)(m->n_kv_heads * m->head_dim), m->d_blks, hs_k);
        if (L->bq) sbp_ml_vec_add_s8(q, L->bq, q, m->d_blks, hs_k);
        if (L->bk) sbp_ml_vec_add_s8(k, L->bk, k, m->kv_blks, hs_k);
        if (L->bv) sbp_ml_vec_add_s8(v, L->bv, v, m->kv_blks, hs_k);
        *t_gemv += now_ms() - t0;

        t0 = now_ms();
        sbp_ml_kv_cache_append(k, v, rope, kc + pos * m->kv_blks, vc + pos * m->kv_blks,
                               (size_t)m->n_kv_heads, m->h_blks);
        sbp_ml_gqa_attn(q, rope, kc, vc, ao, (size_t)m->n_heads, (size_t)m->n_kv_heads,
                        m->h_blks, pos + 1u, pos, 0, 1, hs_k);
        *t_attn += now_ms() - t0;

        t0 = now_ms();
        sbp_ml_gemv(L->wo, ao, proj, (size_t)m->d_model, m->d_blks, hs_k);
        sbp_ml_vec_add_s8(x, proj, x, m->d_blks, hs_k);
        *t_gemv += now_ms() - t0;

        t0 = now_ms();
        sbp_ml_rmsnorm_s8(x, L->ffn_norm, xn, 1u, m->d_blks, hs_k);
        *t_nonlin += now_ms() - t0;

        t0 = now_ms();
        sbp_ml_gemv(L->wgate, xn, fg, (size_t)m->d_ff, m->d_blks, hs_k);
        sbp_ml_gemv(L->wup,   xn, fu, (size_t)m->d_ff, m->d_blks, hs_k);
        *t_gemv += now_ms() - t0;

        t0 = now_ms();
        for (size_t b = 0; b < m->ff_blks; ++b) {
            sbp_ml_s8_to_p16_n(fg[b].ws, pg + b * 32u, 32u);
            sbp_ml_s8_to_p16_n(fu[b].ws, pu + b * 32u, 32u);
        }
        sbp_ml_swiglu_p16(pg, pu, po, (size_t)m->d_ff);
        for (size_t b = 0; b < m->ff_blks; ++b) {
            sbp_ml_p16_to_s8_n(po + b * 32u, fa[b].ws, 32u);
            fa[b].beta = (int8_t)((fg[b].beta + fu[b].beta) / 2);
        }
        *t_nonlin += now_ms() - t0;

        t0 = now_ms();
        sbp_ml_gemv(L->wdown, fa, proj, (size_t)m->d_model, m->ff_blks, hs_k);
        sbp_ml_vec_add_s8(x, proj, x, m->d_blks, hs_k);
        *t_gemv += now_ms() - t0;
    }

    double t0 = now_ms();
    sbp_ml_rmsnorm_s8(x, m->out_norm, xn, 1u, m->d_blks, hs_k);
    *t_nonlin += now_ms() - t0;

    if (compute_logits && logits_out) {
        t0 = now_ms();
        sbp_ml_gemv(m->tok_emb, xn, logits_out, (size_t)m->vocab, m->d_blks, hs_k);
        *t_gemv += now_ms() - t0;
    }

    free(x); free(xn); free(q); free(k); free(v); free(ao); free(proj);
    free(fg); free(fu); free(fa); free(pg); free(pu); free(po);
}

/* Convert final SBP8 logit word + block beta to double ONLY for outer PPL/top-k readout */
static double s8_logit_to_double(uint8_t w, int8_t beta) {
    if (w == 0u || w == 255u) return 0.0;
    if (w == 254u) return 1e6;
    if (w == 1u)   return -1e6;
    int32_t neg = (w < 128u);
    int32_t mag = neg ? (255 - (int32_t)w) : (int32_t)w;
    double log2_v = ((double)(mag - 192) + (double)beta * 32.0) / 32.0;
    if (log2_v > 12.0) log2_v = 12.0;
    if (log2_v < -12.0) log2_v = -12.0;
    double val = exp2(log2_v);
    return neg ? -val : val;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <model.gguf> [--tokens <n>] [--token-ids <file>] [--no-lmhead] [--hs-k <k>]\n", argv[0]);
        return 1;
    }
    const char *model_path = argv[1];
    const char *tok_file   = NULL;
    size_t n_tokens = 16u;
    int with_lmhead = 1;
    int32_t hs_k = 1;
    for (int i = 2; i < argc; ++i) {
        if (strcmp(argv[i], "--tokens") == 0 && i + 1 < argc) n_tokens = (size_t)atoi(argv[++i]);
        else if (strcmp(argv[i], "--token-ids") == 0 && i + 1 < argc) tok_file = argv[++i];
        else if (strcmp(argv[i], "--no-lmhead") == 0) with_lmhead = 0;
        else if (strcmp(argv[i], "--hs-k") == 0 && i + 1 < argc) hs_k = atoi(argv[++i]);
    }

    int32_t *prompt_ids = NULL;
    size_t n_prompt = 0;
    if (tok_file) {
        FILE *tf = fopen(tok_file, "r");
        if (!tf) { fprintf(stderr, "Cannot open %s\n", tok_file); return 1; }
        prompt_ids = (int32_t *)malloc(4096u * sizeof(int32_t));
        int32_t tid = 0;
        while (n_prompt < 4096u && fscanf(tf, "%d", &tid) == 1) prompt_ids[n_prompt++] = tid;
        fclose(tf);
        if (n_prompt < n_tokens + 1u && n_prompt >= 2u) n_tokens = n_prompt - 1u;
    }

    sbp_llm_t m;
    sbp_llm_load(&m, model_path, n_tokens + 4u);

    size_t v_blks = ((size_t)m.vocab + 31u) >> 5;
    sbp8_blk32_t *logits = (sbp8_blk32_t *)calloc(v_blks, sizeof(sbp8_blk32_t));
    double *lbuf = (double *)malloc((size_t)m.vocab * sizeof(double));

    int32_t tok = (prompt_ids && n_prompt > 0) ? prompt_ids[0] : 785;
    double t_gemv = 0.0, t_attn = 0.0, t_nonlin = 0.0;
    double sum_nll = 0.0;
    size_t nll_cnt = 0, top1_hits = 0, nan_count = 0, finite_count = 0;
    double t_start = now_ms();

    for (size_t pos = 0; pos < n_tokens; ++pos) {
        if (prompt_ids && pos < n_prompt) tok = prompt_ids[pos];
        sbp_llm_step(&m, tok, pos, logits, with_lmhead, hs_k, &t_gemv, &t_attn, &t_nonlin);
        if (with_lmhead) {
            int32_t best_id = 0;
            double best_val = -1e30;
            for (int32_t v = 0; v < m.vocab; ++v) {
                uint8_t w = logits[v >> 5].ws[v & 31];
                if (w == 255u) nan_count++;
                else finite_count++;
                double lv = s8_logit_to_double(w, logits[v >> 5].beta);
                lbuf[v] = lv;
                if (lv > best_val) { best_val = lv; best_id = v; }
            }
            if (prompt_ids && pos + 1u < n_prompt) {
                int32_t tgt = prompt_ids[pos + 1u];
                if (tgt >= 0 && tgt < m.vocab) {
                    double lse = 0.0;
                    for (int32_t v = 0; v < m.vocab; ++v) lse += exp(lbuf[v] - best_val);
                    double log_p = (lbuf[tgt] - best_val) - log(lse);
                    sum_nll -= log_p;
                    nll_cnt++;
                    if (best_id == tgt) top1_hits++;
                }
            } else {
                tok = best_id;
            }
        } else {
            tok = (tok + 137) % m.vocab;
        }
    }
    double total_ms = now_ms() - t_start;
    printf("MLPerf-Style Eval (%zu tokens, hs_k=%d, lm_head=%d):\n", n_tokens, hs_k, with_lmhead);
    printf("  Total: %.1f ms | %.2f ms/tok | %.2f tok/s\n",
           total_ms, total_ms / (double)n_tokens, 1000.0 * (double)n_tokens / total_ms);
    printf("  Breakdown: GEMV(SBP4xSBP8)=%.1f ms | Attn(Polar8-KV+Polar16)=%.1f ms | Nonlin(Polar16)=%.1f ms\n",
           t_gemv, t_attn, t_nonlin);
    if (with_lmhead) {
        printf("  Logit Health: finite=%zu, NaN=%zu (zero-NaN=%s)\n",
               finite_count, nan_count, (nan_count == 0 ? "PASS" : "FAIL"));
        if (nll_cnt > 0) {
            double avg_nll = sum_nll / (double)nll_cnt;
            printf("  WikiText-2 Eval (%zu preds): avg_NLL=%.4f | PPL=%.2f | top1=%zu/%zu\n",
                   nll_cnt, avg_nll, exp(avg_nll), top1_hits, nll_cnt);
        }
    }
    free(prompt_ids);
    free(lbuf);
    free(logits);
    return (nan_count == 0) ? 0 : 1;
}
