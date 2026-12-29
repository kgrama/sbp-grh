/*
 * test_sbp4_block.c — Verification & throughput suite for sdk/ml/sbp4_block.h
 * Compile & run:
 *   gcc -std=c11 -O2 -march=native -Wall -Wextra -Werror -o /tmp/test_sbp4_block sdk/ml/test_sbp4_block.c && /tmp/test_sbp4_block
 */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "sbp4_block.h"

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

int main(void) {
    /* 1. Exact 4.5 bpe block size */
    assert(sizeof(sbp4_blk32_t) == 18u);
    printf("PASS [1/4] sizeof(sbp4_blk32_t) == 18 bytes (4.5 bpe: 1.89x smaller than Q8_0, 3.56x vs FP16)\n");

    /* 2. Exact AVX2 vs scalar parity across mixed-sign SBP4 nibbles */
    enum { NB = 256 };
    static sbp4_blk32_t A[NB], B[NB];
    for (size_t b = 0; b < NB; ++b) {
        A[b].s = (int16_t)((b % 7) - 3);
        B[b].s = (int16_t)((b % 5) - 2);
        for (uint32_t i = 0; i < SBP4_QK; ++i) {
            sbp4_set(&A[b], i, (uint8_t)((b * 3 + i) & 0x0Fu));
            sbp4_set(&B[b], i, (uint8_t)((b * 5 + i * 7) & 0x0Fu));
        }
    }
    int32_t ref_d = 0, ref_s = 0;
    for (size_t b = 0; b < NB; ++b) {
        for (uint32_t i = 0; i < SBP4_QK; ++i) {
            uint8_t wa = sbp4_get(&A[b], i), wb = sbp4_get(&B[b], i);
            uint8_t sa = (uint8_t)(wa < SBP4_MSB), sb = (uint8_t)(wb < SBP4_MSB);
            int32_t da = (int32_t)(sa ? (SBP4_MASK - wa) : wa) - (int32_t)SBP4_ONE;
            int32_t db = (int32_t)(sb ? (SBP4_MASK - wb) : wb) - (int32_t)SBP4_ONE;
            ref_d += (sa ^ sb) ? -(da + db) : (da + db);
        }
        ref_s += (int32_t)A[b].s + (int32_t)B[b].s;
    }
    sbp4_dot_res_t got = sbp4_dot_blocks(A, B, NB);
    assert(got.delta_sum == ref_d && got.scale_sum == ref_s);
    printf("PASS [2/4] SBP4 AVX2 vs scalar: 0-LSB bit-exact (delta=%d, scale=%d)\n", got.delta_sum, got.scale_sum);

    /* 3. Polar4 (2:2) exact 4x90 identity */
    sbp4_blk32_t p0, pt, po;
    p0.s = 3;
    for (uint32_t i = 0; i < SBP4_QK; ++i) sbp4_set(&p0, i, polar4_pack((uint8_t)(i & 3u), (uint8_t)((i * 3u) & 3u)));
    memcpy(&pt, &p0, sizeof(p0));
    for (int t = 0; t < 4; ++t) { polar4_turn_block(&pt, 1u, &po); memcpy(&pt, &po, sizeof(p0)); }
    assert(memcmp(&pt, &p0, sizeof(p0)) == 0);
    printf("PASS [3/4] Polar4 (2:2) 4x90 deg turn: exact 0-LSB identity\n");

    /* 4. Throughput benchmark (256 blocks = 8,192 elements per dot, 2000 runs) */
    volatile int32_t sink = 0;
    double t0 = now_ms();
    for (int it = 0; it < 2000; ++it) {
        sbp4_dot_res_t r = sbp4_dot_blocks(A, B, NB);
        sink += r.delta_sum;
    }
    double ms = (now_ms() - t0) / 2000.0;
    double elems = (double)NB * (double)SBP4_QK;
    printf("PASS [4/4] SBP4 AVX2 dot (8,192 elems, 4.5 bpe): %.4f ms  (%.1f GE/s = %.1f GOPS)\n",
           ms, elems / (ms * 1e6), 2.0 * elems / (ms * 1e6));
    (void)sink;
    return 0;
}
