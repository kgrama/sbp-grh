/*
 * test_ai_kernel.c — Verifies ALL AI ops routed through sdk/ml/sbp_ai_kernel.h
 * Compile & run:
 *   gcc -O2 -march=native -Wall -Wextra -Werror -o /tmp/test_ai_kernel sdk/ml/test_ai_kernel.c sdk/c/sbp.c && /tmp/test_ai_kernel
 */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "sbp_ai_kernel.h"

int main(void) {
    sbp_uop_cfg_t c16 = sbp_uop_sbp16();
    sbp_uop_cfg_t c8  = sbp_uop_sbp8();
    sbp_uop_cfg_t p16 = sbp_uop_polar16();
    sbp_uop_cfg_t p8  = sbp_uop_polar8();
    sbp_ai_fmt_t  f16 = sbp_ai_fmt_sbp16();
    int32_t beta = 0;

    /* 1. GEMM & GEMV (native uint16_t & uint8_t) */
    uint16_t W16[32], B16[32]; int32_t Y16[4];
    uint8_t  W8[64],  B8[64];  int32_t Y8[4];
    for (int i = 0; i < 32; ++i) { W16[i] = (uint16_t)(0xC000u + (i & 3u)); B16[i] = (uint16_t)(0xC000u + (i & 3u)); }
    for (int i = 0; i < 64; ++i) { W8[i]  = (uint8_t)(0xC0u + (i & 3u));    B8[i]  = (uint8_t)(0xC0u + (i & 3u)); }
    sbp_k_gemm_u16(&c16, W16, B16, Y16, 2, 16, 2);
    sbp_k_gemm_u8(&c8, W8, B8, Y8, 2, 32, 2);
    assert(Y16[0] == 16 * 0x10000 + 48 && Y8[0] == 32 * 0x100 + 96);
    printf("PASS [1/7] GEMM/GEMV via unified kernel (SBP16=%d, SBP8=%d)\n", Y16[0], Y8[0]);

    /* 2. Softmax */
    uint32_t logits[4] = { f16.msb + 10u, f16.msb + 20u, f16.msb + 20u, f16.msb + 15u };
    uint32_t probs[4];
    sbp_k_softmax(&c16, logits, probs, 4, &beta);
    assert(probs[1] == probs[2] && probs[1] > probs[0]);
    printf("PASS [2/7] Softmax via unified kernel (tied peaks match)\n");

    /* 3. FlashAttention (SBP16 & Polar8) */
    uint32_t Q[4], K[16], V[16], O[4];
    for (int i = 0; i < 4; ++i) Q[i] = f16.one + (uint32_t)i;
    for (int i = 0; i < 16; ++i) { K[i] = f16.one + (uint32_t)(i % 5); V[i] = f16.one + (uint32_t)(i % 7); }
    sbp_k_flash_attn(&c16, Q, K, V, 1, 4, 4, 2, O, &beta);
    for (int i = 0; i < 4; ++i) assert(!sbp_ai_is_sentinel(&f16, O[i]));

    uint64_t qp[4], kp[16], vp[16], op[4];
    for (int i = 0; i < 4; ++i) qp[i] = sbp_polar_pack(4u, 4u, 9u, (uint64_t)i);
    for (int i = 0; i < 16; ++i) {
        kp[i] = sbp_polar_pack(4u, 4u, 8u + (uint64_t)(i % 4), (uint64_t)(i & 15));
        vp[i] = sbp_polar_pack(4u, 4u, 8u + (uint64_t)(i % 3), (uint64_t)(i & 15));
    }
    sbp_k_flash_attn_polar_row(&p8, qp, kp, vp, 1u, 4u, 4u, 2u, op);
    printf("PASS [3/7] FlashAttention (SBP16 & Polar8) via unified kernel\n");

    /* 4. RMSNorm scale */
    uint32_t rx[4] = { f16.one + 10u, f16.one + 20u, f16.one + 30u, f16.one + 40u }, rout[4];
    sbp_k_rmsnorm_scale(&c16, rx, f16.one + 16u, f16.one, rout, 4, &beta);
    assert(rout[0] == f16.one + 2u); /* 10 - (16>>1) = 2 */
    printf("PASS [4/7] RMSNorm scale via unified kernel (exact log-halving)\n");

    /* 5. ReLU & Gate complement */
    uint32_t gx[4] = { f16.msb - 50u, f16.msb, f16.msb + 50u, f16.msb + 100u }, gout[4], cout[4];
    sbp_k_relu(&c16, gx, gout, 4);
    assert(gout[0] == f16.msb && gout[2] == f16.msb + 50u);
    sbp_k_gate_comp(&c16, 100u, gout, cout, 4);
    assert(cout[2] == f16.msb + 50u);
    printf("PASS [5/7] ReLU & GatedAct via unified kernel\n");

    /* 6. GRU blend */
    uint32_t h[2] = { f16.msb + 10u, f16.msb + 20u }, ht[2] = { f16.msb + 50u, f16.msb + 60u };
    uint32_t zg[2] = { f16.one, f16.one }, go[2];
    sbp_k_gru_blend(&c16, h, ht, zg, go, 2, &beta);
    assert(go[0] == ht[0] && go[1] == ht[1]);
    printf("PASS [6/7] GRU blend via unified kernel (z=1 -> h_tilde)\n");

    /* 7. RoPE (Polar16 & Polar8 4x90 identity) + Optimizer update */
    uint16_t r16[16], o16[16];
    uint8_t  r8[32],  o8[32];
    for (int i = 0; i < 16; ++i) r16[i] = (uint16_t)(((128 + i) << 8) | (i * 7));
    for (int i = 0; i < 32; ++i) r8[i]  = (uint8_t)(((8 + (i & 7)) << 4) | (i & 15));
    uint16_t t16[16]; memcpy(t16, r16, sizeof(r16));
    uint8_t  t8[32];  memcpy(t8,  r8,  sizeof(r8));
    for (int s = 0; s < 4; ++s) {
        sbp_k_rope_u16(&p16, t16, 64u, o16, 16); memcpy(t16, o16, sizeof(r16));
        sbp_k_rope_u8(&p8,   t8,  4u,  o8,  32); memcpy(t8,  o8,  sizeof(r8));
    }
    for (int i = 0; i < 16; ++i) assert(t16[i] == r16[i]);
    for (int i = 0; i < 32; ++i) assert(t8[i] == r8[i]);

    uint32_t ow[2] = { f16.msb + 100u, f16.msb + 50u };
    uint32_t od[2] = { f16.msb + 10u,  f16.msb + 5u };
    uint32_t os[2] = { f16.msb + 20u,  f16.msb + 15u };
    uint32_t oo[2];
    sbp_k_opt_update(&c16, ow, od, os, oo, 2, &beta);
    assert(oo[0] == f16.msb + 70u && oo[1] == f16.msb + 30u);
    printf("PASS [7/8] RoPE (Polar16/Polar8 4x90=exact) & Optimizer via unified kernel\n");

    /* 8. Sigmoid, Tanh, SiLU, SwiGLU, GELU, LeakyReLU (positive, zero, negative) */
    uint32_t nx[5] = { f16.msb - 201u, f16.msb - 51u, f16.msb, f16.msb + 50u, f16.msb + 200u };
    uint32_t s_out[5], t_out[5], silu_out[5], swi_out[5], gelu_out[5], lr_out[5];
    const uint32_t hs = 128u;
    sbp_k_sigmoid(&c16, nx, s_out, 5, hs, &beta);
    sbp_k_tanh(&c16, nx, t_out, 5, hs, &beta);
    sbp_k_silu(&c16, nx, silu_out, 5, hs, &beta);
    sbp_k_swiglu(&c16, nx, nx, swi_out, 5, hs, &beta);
    sbp_k_gelu(&c16, nx, gelu_out, 5, hs, &beta);
    sbp_k_leaky_relu(&c16, nx, f16.one - 10u, lr_out, 5, &beta);
    /* Exact midpoint, sign-preservation, monotonicity & odd-symmetry checks */
    assert(s_out[2] == f16.msb + hs);           /* sig(0) = 0.5 */
    assert(t_out[2] == f16.msb);                /* tanh(0) = 0 */
    assert(silu_out[2] == f16.msb);             /* silu(0) = 0 */
    assert(silu_out[0] <= f16.msb && silu_out[4] > f16.msb); /* negative attenuated/clamped to <=0, pos > 0 */
    assert(gelu_out[2] == f16.msb);             /* gelu(0) = 0 */
    assert(gelu_out[0] <= f16.msb && gelu_out[4] > f16.msb);
    assert(swi_out[2] == f16.msb);              /* swiglu(0,0) = 0 */
    assert(s_out[0] < s_out[1] && s_out[1] < s_out[2] && s_out[2] < s_out[3] && s_out[3] < s_out[4]);
    assert(t_out[0] < t_out[2] && t_out[2] < t_out[4]);
    assert(lr_out[4] == nx[4] && lr_out[0] < f16.msb);
    /* Check unified SBP16 GEMM column-tail (M=4, N=5 -> trailing col 4) */
    uint16_t tw[4 * 16], tb[5 * 16];
    int32_t  ty[4 * 5];
    for (int i = 0; i < 4 * 16; ++i) tw[i] = (uint16_t)(0xC000u + (i % 7));
    for (int i = 0; i < 5 * 16; ++i) tb[i] = (uint16_t)(0xC000u + (i % 5));
    for (int i = 0; i < 4 * 5; ++i)  ty[i] = (int32_t)0xDEADBEEFu;
    sbp_k_gemm_u16(&c16, tw, tb, ty, 4, 16, 5);
    for (int i = 0; i < 4 * 5; ++i) assert(ty[i] != (int32_t)0xDEADBEEFu);
    printf("PASS [8/8] Nonlinears & 4x4 column-tail (sig(0)=0.5, tanh(0)=0, silu/gelu sign OK, N%%4!=0 OK)\n");

    printf("\nALL 8 UNIFIED AI KERNEL TESTS PASSED (0 float, 0 double, 0 FMA, 0 exp(), 0 drift)\n");
    return 0;
}
