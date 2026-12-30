/*
 * test_sbp4_tiled.c — Verification & AoS-vs-SoA benchmark for sdk/ml/sbp4_tiled.h
 * Compile & run:
 *   gcc -std=gnu11 -O2 -march=native -Wall -Wextra -Werror -o /tmp/test_sbp4_tiled sdk/ml/test_sbp4_tiled.c && /tmp/test_sbp4_tiled
 */
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include "sbp4_tiled.h"

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

int main(void) {
    enum { NB = 256, N = NB * SBP4_QK };
    static sbp4_blk32_t A_aos[NB], B_aos[NB], A_rt[NB];
    static int16_t ah[NB], bh[NB], oh[NB];
    static uint8_t aq[NB * SBP4_BYTES], bq[NB * SBP4_BYTES], oq[NB * SBP4_BYTES];
    sbp4_soa_t A_soa = { ah, aq, NB }, B_soa = { bh, bq, NB }, O_soa = { oh, oq, NB };

    for (size_t b = 0; b < NB; ++b) {
        A_aos[b].s = (int16_t)((b % 7) - 3);
        B_aos[b].s = (int16_t)((b % 5) - 2);
        for (uint32_t i = 0; i < SBP4_QK; ++i) {
            sbp4_set(&A_aos[b], i, (uint8_t)((b * 3 + i) & 0x0Fu));
            sbp4_set(&B_aos[b], i, (uint8_t)((b * 5 + i * 7) & 0x0Fu));
        }
    }

    /* 1. Lossless AoS <-> SoA round-trip */
    sbp4_aos_to_soa(A_aos, &A_soa, NB);
    sbp4_aos_to_soa(B_aos, &B_soa, NB);
    sbp4_soa_to_aos(&A_soa, A_rt);
    assert(memcmp(A_aos, A_rt, sizeof(A_aos)) == 0);
    printf("PASS [1/4] AoS <-> SoA lossless round-trip (0-LSB diff)\n");

    /* 2. Exact parity: SBP4 AoS vs SoA tiled vs base sbp4_dot_blocks */
    sbp4_dot_res_t r_base = sbp4_dot_blocks(A_aos, B_aos, NB);
    sbp4_dot_res_t r_aos  = sbp4_dot_aos_tiled(A_aos, B_aos, NB);
    sbp4_dot_res_t r_soa  = sbp4_dot_soa_tiled(&A_soa, &B_soa);
    assert(r_base.delta_sum == r_aos.delta_sum && r_aos.delta_sum == r_soa.delta_sum);
    assert(r_base.scale_sum == r_aos.scale_sum && r_aos.scale_sum == r_soa.scale_sum);
    printf("PASS [2/4] SBP4 AoS vs SoA tiled parity: 0-LSB exact (delta=%d, scale=%d)\n",
           r_soa.delta_sum, r_soa.scale_sum);

    /* 3. Exact parity: Polar4 (2:2) AoS vs SoA tiled + 4x90 turn identity */
    sbp4_dot_res_t p_aos = polar4_dot_aos_tiled(A_aos, B_aos, NB);
    sbp4_dot_res_t p_soa = polar4_dot_soa_tiled(&A_soa, &B_soa);
    assert(p_aos.delta_sum == p_soa.delta_sum && p_aos.scale_sum == p_soa.scale_sum);
    static uint8_t tq[NB * SBP4_BYTES];
    memcpy(tq, A_soa.qs, sizeof(tq));
    sbp4_soa_t T_soa = { ah, tq, NB };
    for (int t = 0; t < 4; ++t) {
        polar4_turn_soa_tiled(&T_soa, 1u, &O_soa);
        memcpy(T_soa.qs, O_soa.qs, sizeof(tq));
    }
    assert(memcmp(T_soa.qs, A_soa.qs, sizeof(tq)) == 0);
    printf("PASS [3/4] Polar4 (2:2) AoS vs SoA parity & 4x90 turn: 0-LSB exact (delta=%d)\n",
           p_soa.delta_sum);

    /* 4. Throughput benchmark (8,192 elems, 4,000 runs) */
    volatile int32_t sink = 0;
    double t0 = now_ms();
    for (int it = 0; it < 4000; ++it) sink += sbp4_dot_aos_tiled(A_aos, B_aos, NB).delta_sum;
    double t_saos = (now_ms() - t0) / 4000.0;

    t0 = now_ms();
    for (int it = 0; it < 4000; ++it) sink += sbp4_dot_soa_tiled(&A_soa, &B_soa).delta_sum;
    double t_ssoa = (now_ms() - t0) / 4000.0;

    t0 = now_ms();
    for (int it = 0; it < 4000; ++it) sink += polar4_dot_aos_tiled(A_aos, B_aos, NB).delta_sum;
    double t_paos = (now_ms() - t0) / 4000.0;

    t0 = now_ms();
    for (int it = 0; it < 4000; ++it) sink += polar4_dot_soa_tiled(&A_soa, &B_soa).delta_sum;
    double t_psoa = (now_ms() - t0) / 4000.0;

    t0 = now_ms();
    for (int it = 0; it < 4000; ++it) polar4_turn_soa_tiled(&A_soa, (uint8_t)it, &O_soa);
    double t_pturn = (now_ms() - t0) / 4000.0;

    printf("PASS [4/4] Throughput (8,192 elems, 4.50 bpe, 1-thread AVX2):\n");
    printf("  SBP4   AoS tiled : %.4f ms  (%.1f GOPS)\n", t_saos, 2.0 * N / (t_saos * 1e6));
    printf("  SBP4   SoA tiled : %.4f ms  (%.1f GOPS)\n", t_ssoa, 2.0 * N / (t_ssoa * 1e6));
    printf("  Polar4 AoS tiled : %.4f ms  (%.1f GOPS)\n", t_paos, 2.0 * N / (t_paos * 1e6));
    printf("  Polar4 SoA tiled : %.4f ms  (%.1f GOPS)\n", t_psoa, 2.0 * N / (t_psoa * 1e6));
    printf("  Polar4 SoA turn  : %.4f ms  (%.1f GE/s)\n", t_pturn, (double)N / (t_pturn * 1e6));
    /* 5. Exact parity: sbp4_gemv_soa_tiled, polar4_gemv_soa_tiled, polar4_gemm_soa_4x4 */
    enum { GM = 5, GN = 5, GNB = 17 }; /* non-multiples of 4 + odd block count for tail coverage */
    static int16_t wh[GM][GNB], gbh[GN][GNB];
    static uint8_t wq[GM][GNB * SBP4_BYTES], gbq[GN][GNB * SBP4_BYTES];
    sbp4_soa_t W_rows[GM], B_rows[GN];
    for (size_t r = 0; r < GM; ++r) {
        W_rows[r].hdrs = wh[r]; W_rows[r].qs = wq[r]; W_rows[r].n_blocks = GNB;
        for (size_t b = 0; b < GNB; ++b) {
            wh[r][b] = (int16_t)((r + b) % 5 - 2);
            for (size_t i = 0; i < SBP4_BYTES; ++i)
                wq[r][b * SBP4_BYTES + i] = (uint8_t)((r * 13 + b * 7 + i * 3) & 0xFFu);
        }
    }
    for (size_t c = 0; c < GN; ++c) {
        B_rows[c].hdrs = gbh[c]; B_rows[c].qs = gbq[c]; B_rows[c].n_blocks = GNB;
        for (size_t b = 0; b < GNB; ++b) {
            gbh[c][b] = (int16_t)((c * 3 + b) % 7 - 3);
            for (size_t i = 0; i < SBP4_BYTES; ++i)
                gbq[c][b * SBP4_BYTES + i] = (uint8_t)((c * 17 + b * 5 + i * 11) & 0xFFu);
        }
    }
    sbp4_dot_res_t y_s[GM], y_p[GM], Y_p[GM * GN];
    sbp4_gemv_soa_tiled(W_rows, GM, &B_rows[0], y_s);
    polar4_gemv_soa_tiled(W_rows, GM, &B_rows[0], y_p);
    polar4_gemm_soa_4x4(W_rows, GM, B_rows, GN, Y_p);
    for (size_t r = 0; r < GM; ++r) {
        sbp4_dot_res_t rs = sbp4_dot_soa_tiled(&W_rows[r], &B_rows[0]);
        sbp4_dot_res_t rp = polar4_dot_soa_tiled(&W_rows[r], &B_rows[0]);
        assert(y_s[r].delta_sum == rs.delta_sum && y_s[r].scale_sum == rs.scale_sum);
        assert(y_p[r].delta_sum == rp.delta_sum && y_p[r].scale_sum == rp.scale_sum);
        for (size_t c = 0; c < GN; ++c) {
            sbp4_dot_res_t rm = polar4_dot_soa_tiled(&W_rows[r], &B_rows[c]);
            assert(Y_p[r * GN + c].delta_sum == rm.delta_sum && Y_p[r * GN + c].scale_sum == rm.scale_sum);
        }
    }
    printf("PASS [5/5] sbp4_gemv_soa_tiled, polar4_gemv_soa_tiled, polar4_gemm_soa_4x4: 0-LSB exact\n");

    (void)sink;
    return 0;
}
