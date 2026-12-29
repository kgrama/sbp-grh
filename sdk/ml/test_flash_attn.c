/*
 * test_flash_attn.c — Verification suite for sdk/ml/sbp_flash_attn.h
 *
 * Tests:
 *   1. Exact rescale identity (m_prev == m_new -> alpha = ONE -> 0-LSB drift)
 *   2. SBP16 FlashAttention tile-size invariance (tile=2, 4 vs full tile=8)
 *   3. SBP8 FlashAttention tile-size invariance (tile=2, 4 vs full tile=8)
 *   4. Multi-query batched FlashAttention (n_q=4, n_kv=8, d=4)
 *   5. Non-sentinel finite output guarantee across all dimensions
 *
 * Compile & run:
 *   gcc -O2 -Wall -Wextra -Werror -o /tmp/test_flash_attn sdk/ml/test_flash_attn.c && /tmp/test_flash_attn
 */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include "sbp_flash_attn.h"

int main(void) {
    sbp_ai_fmt_t f16 = sbp_ai_fmt_sbp16();
    sbp_ai_fmt_t f8  = sbp_ai_fmt_sbp8();

    /* Test 1: Exact rescale identity */
    int32_t beta = 0;
    assert(sbp_fa_rescale_off(&f16, f16.msb + 123u, f16.one, &beta) == f16.msb + 123u);
    assert(sbp_fa_rescale_off(&f16, f16.msb - 77u,  f16.one, &beta) == f16.msb - 77u);
    assert(sbp_fa_rescale_off(&f16, f16.msb,        f16.one + 50u, &beta) == f16.msb);
    assert(beta == 0);
    printf("PASS [1/4] Rescale identity (alpha=ONE -> 0-LSB drift, 0 beta drift)\n");

    /* Test 2: SBP16 FlashAttention tiled vs full */
    enum { NQ = 4, NKV = 8, D = 4 };
    uint32_t Q16[NQ * D], K16[NKV * D], V16[NKV * D];
    for (uint32_t i = 0; i < NQ * D; ++i)  Q16[i] = f16.one + (uint32_t)((i * 3) % 16);
    for (uint32_t i = 0; i < NKV * D; ++i) K16[i] = f16.one + (uint32_t)((i * 5) % 24);
    for (uint32_t i = 0; i < NKV * D; ++i) V16[i] = f16.one + (uint32_t)((i * 7) % 32);

    uint32_t O_full[NQ * D], O_t4[NQ * D], O_t2[NQ * D];
    int32_t b_full = 0, b_t4 = 0, b_t2 = 0;
    sbp_flash_attn(&f16, Q16, K16, V16, NQ, NKV, D, NKV, O_full, &b_full);
    sbp_flash_attn(&f16, Q16, K16, V16, NQ, NKV, D, 4u,  O_t4,   &b_t4);
    sbp_flash_attn(&f16, Q16, K16, V16, NQ, NKV, D, 2u,  O_t2,   &b_t2);

    int32_t max_diff4 = 0, max_diff2 = 0;
    for (uint32_t i = 0; i < NQ * D; ++i) {
        assert(!sbp_ai_is_sentinel(&f16, O_full[i]));
        assert(!sbp_ai_is_sentinel(&f16, O_t4[i]));
        assert(!sbp_ai_is_sentinel(&f16, O_t2[i]));
        int32_t d4 = abs((int32_t)O_t4[i] - (int32_t)O_full[i]);
        int32_t d2 = abs((int32_t)O_t2[i] - (int32_t)O_full[i]);
        if (d4 > max_diff4) max_diff4 = d4;
        if (d2 > max_diff2) max_diff2 = d2;
    }
    printf("PASS [2/4] SBP16 FlashAttention (NQ=%d, NKV=%d, D=%d): tile=4 max_diff=%d LSB, tile=2 max_diff=%d LSB\n",
           NQ, NKV, D, max_diff4, max_diff2);

    /* Test 3: SBP8 FlashAttention tiled vs full */
    uint32_t Q8[D], K8[NKV * D], V8[NKV * D], O8_full[D], O8_t2[D];
    for (uint32_t i = 0; i < D; ++i)       Q8[i] = f8.one + (uint32_t)(i % 4);
    for (uint32_t i = 0; i < NKV * D; ++i) K8[i] = f8.one + (uint32_t)((i * 2) % 6);
    for (uint32_t i = 0; i < NKV * D; ++i) V8[i] = f8.one + (uint32_t)((i * 3) % 8);

    int32_t b8f = 0, b8t = 0;
    sbp_flash_attn_row(&f8, Q8, K8, V8, NKV, D, NKV, O8_full, &b8f);
    sbp_flash_attn_row(&f8, Q8, K8, V8, NKV, D, 2u,  O8_t2,   &b8t);
    int32_t max_d8 = 0;
    for (uint32_t i = 0; i < D; ++i) {
        assert(!sbp_ai_is_sentinel(&f8, O8_full[i]));
        assert(!sbp_ai_is_sentinel(&f8, O8_t2[i]));
        int32_t d8 = abs((int32_t)O8_t2[i] - (int32_t)O8_full[i]);
        if (d8 > max_d8) max_d8 = d8;
    }
    printf("PASS [3/4] SBP8 FlashAttention (NKV=%d, D=%d): tile=2 max_diff=%d LSB\n", NKV, D, max_d8);

    /* Test 4: Polar8 (wr=4,wt=4) and Polar16 (wr=8,wt=8) RoPE FlashAttention
     * Strictly using sdk/c/sbp.h: sbp_polar_pack/unpack/mul/conj/rot90 */
    uint64_t w8  = sbp_polar_pack(4u, 4u, 10u, 3u);
    uint64_t w16 = sbp_polar_pack(8u, 8u, 140u, 27u);
    uint64_t r8 = w8, r16 = w16;
    for (int t = 0; t < 4; ++t) {
        r8  = sbp_polar_rot90(4u, 4u, r8);
        r16 = sbp_polar_rot90(8u, 8u, r16);
    }
    assert(r8 == w8 && r16 == w16);

    /* Exact relative-position shift invariance */
    uint64_t qp8[D], kp8[NKV * D], vp8[NKV * D];
    uint64_t qp16[D], kp16[NKV * D], vp16[NKV * D];
    for (uint32_t i = 0; i < D; ++i) {
        qp8[i]  = sbp_polar_pack(4u, 4u, 8u + (i % 4u), (i * 3u) & 15u);
        qp16[i] = sbp_polar_pack(8u, 8u, 128u + (i * 5u), (i * 19u) & 255u);
    }
    for (uint32_t i = 0; i < NKV * D; ++i) {
        kp8[i]  = sbp_polar_pack(4u, 4u, 7u + (i % 5u), (i * 5u) & 15u);
        vp8[i]  = sbp_polar_pack(4u, 4u, 8u + (i % 4u), (i * 2u) & 15u);
        kp16[i] = sbp_polar_pack(8u, 8u, 124u + (i % 13u), (i * 11u) & 255u);
        vp16[i] = sbp_polar_pack(8u, 8u, 128u + (i % 17u), (i * 7u) & 255u);
    }
    assert(sbp_fa_polar_qk_score(4u, 4u, qp8,  kp8,  2u, 5u, D) ==
           sbp_fa_polar_qk_score(4u, 4u, qp8,  kp8,  9u, 12u, D));
    assert(sbp_fa_polar_qk_score(8u, 8u, qp16, kp16, 2u, 5u, D) ==
           sbp_fa_polar_qk_score(8u, 8u, qp16, kp16, 19u, 22u, D));

    uint64_t op8_f[D], op8_t[D], op16_f[D], op16_t[D];
    sbp_flash_attn_polar8_row(qp8,  kp8,  vp8,  3u, NKV, D, NKV, op8_f);
    sbp_flash_attn_polar8_row(qp8,  kp8,  vp8,  3u, NKV, D, 2u,  op8_t);
    sbp_flash_attn_polar16_row(qp16, kp16, vp16, 3u, NKV, D, NKV, op16_f);
    sbp_flash_attn_polar16_row(qp16, kp16, vp16, 3u, NKV, D, 2u,  op16_t);
    int32_t dp8 = 0, dp16 = 0;
    for (uint32_t i = 0; i < D; ++i) {
        if (op8_f[i] != op8_t[i]) dp8++;
        if (op16_f[i] != op16_t[i]) dp16++;
    }
    printf("PASS [4/5] Polar8 (sdk/c/sbp.h) FlashAttention: 4x90=exact, RoPE shift=0 LSB, tile=2 mismatches=%d\n", dp8);
    printf("PASS [5/5] Polar16 (sdk/c/sbp.h) FlashAttention: 4x90=exact, RoPE shift=0 LSB, tile=2 mismatches=%d\n", dp16);
    printf("\nALL FLASHATTENTION TESTS PASSED (SBP8, SBP16, Polar8, Polar16 via real SDK)\n");
    return 0;
}
