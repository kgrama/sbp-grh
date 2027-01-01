/*
 * bench_sbp_ml.c — AVX2 + OpenMP Throughput Benchmark for sdk/ml/
 * Pure integer timing (clock_gettime), ZERO libm.
 */
#define _POSIX_C_SOURCE 199309L
#include "sbp_ml.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(_OPENMP)
#include <omp.h>
#endif

static uint32_t now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint32_t)((ts.tv_sec & 0xFFFFu) * 1000000u + (uint32_t)(ts.tv_nsec / 1000));
}

int main(void) {
    int n_threads = 1;
#if defined(_OPENMP)
    n_threads = omp_get_max_threads();
#endif
    printf("=== sdk/ml Benchmark [%s, OpenMP threads=%d] ===\n", sbp_ml_isa_name(), n_threads);

    /* 1. GEMV: 1024 x 1024 (K_blks = 32), 200 iters */
    const size_t M = 1024u, K_blks = 32u;
    sbp4_blk32_t *W = (sbp4_blk32_t *)calloc(M * K_blks, sizeof(sbp4_blk32_t));
    sbp8_blk32_t *X = (sbp8_blk32_t *)calloc(K_blks, sizeof(sbp8_blk32_t));
    sbp8_blk32_t *Y = (sbp8_blk32_t *)calloc(M >> 5, sizeof(sbp8_blk32_t));
    for (size_t i = 0; i < M * K_blks; ++i) {
        W[i].hdr = sbpml_hdr_pack(0, 0);
        memset(W[i].qs, 0xCA, 16u);
    }
    for (size_t i = 0; i < K_blks; ++i) memset(X[i].ws, 196u, 32u);

    uint32_t t0 = now_us();
    for (int it = 0; it < 200; ++it) sbp_ml_gemv(W, X, Y, M, K_blks, 1);
    uint32_t dt_gemv = now_us() - t0;
    printf("  GEMV 1024x1024 (SBP4xSBP8->SBP8, 200 iters): %u us (%u us/iter)\n", dt_gemv, dt_gemv / 200u);

    /* 2. Polar16 SwiGLU: 65536 elems, 500 iters */
    const size_t N = 65536u;
    sbp_polar16_t *p1 = (sbp_polar16_t *)malloc(N * sizeof(sbp_polar16_t));
    sbp_polar16_t *p2 = (sbp_polar16_t *)malloc(N * sizeof(sbp_polar16_t));
    sbp_polar16_t *po = (sbp_polar16_t *)malloc(N * sizeof(sbp_polar16_t));
    for (size_t i = 0; i < N; ++i) {
        p1[i] = sbpml_p16_pack(100 + (int32_t)(i & 127u), (i & 1u) ? 128 : 0);
        p2[i] = sbpml_p16_pack(110 + (int32_t)(i & 63u), 0);
    }
    t0 = now_us();
    for (int it = 0; it < 500; ++it) sbp_ml_swiglu_p16(p1, p2, po, N);
    uint32_t dt_swiglu = now_us() - t0;
    printf("  SwiGLU Polar16 (65536 elems, 500 iters):      %u us (%u us/iter)\n", dt_swiglu, dt_swiglu / 500u);

    /* 3. GQA Attention with Polar8 KV cache: 14 Q heads, 2 KV heads, head_dim=64, seq=128, 50 iters */
    const size_t nq = 14u, nkv = 2u, hblks = 2u, seq = 128u;
    sbp8_blk32_t *q = (sbp8_blk32_t *)calloc(nq * hblks, sizeof(sbp8_blk32_t));
    sbp8_blk32_t *ao = (sbp8_blk32_t *)calloc(nq * hblks, sizeof(sbp8_blk32_t));
    polar8_blk32_t *kc = (polar8_blk32_t *)calloc(seq * nkv * hblks, sizeof(polar8_blk32_t));
    polar8_blk32_t *vc = (polar8_blk32_t *)calloc(seq * nkv * hblks, sizeof(polar8_blk32_t));
    int32_t rope[64];
    for (size_t i = 0; i < 64u; ++i) rope[i] = (int32_t)(i * 3u);
    for (size_t i = 0; i < nq * hblks; ++i) memset(q[i].ws, 195u, 32u);
    for (size_t i = 0; i < seq * nkv * hblks; ++i) {
        memset(kc[i].ks, sbpml_p8_pack(9, 2), 32u);
        memset(vc[i].ks, sbpml_p8_pack(8, 0), 32u);
    }
    t0 = now_us();
    for (int it = 0; it < 50; ++it)
        sbp_ml_gqa_attn(q, rope, kc, vc, ao, nq, nkv, hblks, seq, seq - 1u, 0, 1, 1);
    uint32_t dt_attn = now_us() - t0;
    printf("  GQA Attn Polar8-KV (14/2h, d=64, T=128, 50x): %u us (%u us/iter)\n", dt_attn, dt_attn / 50u);

    /* 4. AdamW geometric SBP8 step: 4096 blocks (131K weights), 200 iters */
    const size_t NB = 4096u;
    sbp8_blk32_t *tw = (sbp8_blk32_t *)calloc(NB, sizeof(sbp8_blk32_t));
    sbp8_blk32_t *tm = (sbp8_blk32_t *)calloc(NB, sizeof(sbp8_blk32_t));
    sbp8_blk32_t *tv = (sbp8_blk32_t *)calloc(NB, sizeof(sbp8_blk32_t));
    sbp8_blk32_t *tg = (sbp8_blk32_t *)calloc(NB, sizeof(sbp8_blk32_t));
    for (size_t i = 0; i < NB; ++i) {
        memset(tw[i].ws, 200u, 32u);
        memset(tg[i].ws, 185u, 32u);
    }
    t0 = now_us();
    for (int it = 0; it < 200; ++it) sbp_ml_adamw_step(tw, tm, tv, tg, NB, 4, 2, 1);
    uint32_t dt_adam = now_us() - t0;
    printf("  AdamW SBP8 (131K weights, 200 iters):         %u us (%u us/iter)\n", dt_adam, dt_adam / 200u);

    free(W); free(X); free(Y); free(p1); free(p2); free(po);
    free(q); free(ao); free(kc); free(vc);
    free(tw); free(tm); free(tv); free(tg);
    return 0;
}
