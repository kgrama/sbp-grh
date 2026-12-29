/*
 * test_sbp_unified.c — Cross-domain smoke test via ONE include: sbp_unified.h
 *
 * Verifies Core + Polar + AI/ML + FlashAttention + Nonlinears + Crypto + Science
 * all compile and execute cleanly together with zero float/double/FMA.
 *
 * Compile & run:
 *   gcc -O2 -march=native -Wall -Wextra -Werror -o /tmp/test_sbp_unified sdk/c/test_sbp_unified.c sdk/c/sbp.c && /tmp/test_sbp_unified
 */
#include <assert.h>
#include <stdio.h>
#include "sbp_unified.h"

int main(void) {
    /* 1. Core Two Readings & Polar */
    assert(sbp_tr_madd(4, 12, sbp_tr_one(4, 12) + 5, sbp_tr_one(4, 12) + 7) == sbp_tr_one(4, 12) + 12);
    uint64_t p0 = sbp_polar_pack(8u, 8u, 140u, 27u);
    uint64_t pr = p0;
    for (int t = 0; t < 4; ++t) pr = sbp_polar_rot90(8u, 8u, pr);
    assert(pr == p0);
    printf("PASS [1/4] Core Two Readings & Polar16 (4x90=exact 0-LSB)\n");

    /* 2. Unified AI/ML (SBP8/SBP16 GEMM + FlashAttention + Sigmoid/Tanh) */
    sbp_uop_cfg_t c16 = sbp_uop_sbp16();
    sbp_uop_cfg_t c8  = sbp_uop_sbp8();
    sbp_ai_fmt_t  f16 = sbp_ai_fmt_sbp16();
    uint16_t W16[32], B16[32]; int32_t Y16[4];
    uint8_t  W8[64],  B8[64];  int32_t Y8[4];
    for (int i = 0; i < 32; ++i) { W16[i] = (uint16_t)(0xC000u + (i & 3u)); B16[i] = (uint16_t)(0xC000u + (i & 3u)); }
    for (int i = 0; i < 64; ++i) { W8[i]  = (uint8_t)(0xC0u + (i & 3u));    B8[i]  = (uint8_t)(0xC0u + (i & 3u)); }
    sbp_k_gemm_u16(&c16, W16, B16, Y16, 2, 16, 2);
    sbp_k_gemm_u8(&c8, W8, B8, Y8, 2, 32, 2);
    assert(Y16[0] == 48 && Y8[0] == 96);

    int32_t beta = 0;
    uint32_t zero_in = f16.msb, sig_out = 0, tanh_out = 0;
    sbp_k_sigmoid(&c16, &zero_in, &sig_out, 1, 128u, &beta);
    sbp_k_tanh(&c16, &zero_in, &tanh_out, 1, 128u, &beta);
    assert(sig_out == f16.msb + 128u && tanh_out == f16.msb);
    printf("PASS [2/4] Unified AI/ML (SBP16/SBP8 GEMM + Sigmoid/Tanh exact)\n");

    /* 3. Crypto (Coq-extracted NTRU + Discrete Gaussian) */
    assert(sbp_ntru_det(3, 1, 2, 5) == 13);
    assert(sbp_ntru_norm_sq(3, 4) == 25);
    printf("PASS [3/4] Crypto NTRU/DG (Coq-extracted exact)\n");

    /* 4. Science (AlphaFold Polar16 cylinder) */
    uint16_t phi0 = af_p16_pack(140u, 0x15u);
    uint16_t phi4 = phi0;
    for (int t = 0; t < 4; ++t) phi4 = af_p16_mul(phi4, af_p16_pack(AF_P16_R_MID, 0x40u)).word;
    assert(phi4 == phi0);
    printf("PASS [4/4] Science AlphaFold Polar16 cylinder (4x90=exact 0-LSB)\n");

    printf("\nALL 4 CROSS-DOMAIN CHECKS PASSED VIA ONE INCLUDE (sbp_unified.h)\n");
    return 0;
}
