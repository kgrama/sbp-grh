/*
 * bench_polar8_master.c — AI Architecture Suite via SBP-ML SDK (pure uint32_t)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdint.h>
#include <stdio.h>
#include <time.h>
#include "../sdk/ml/sbp_ml.h"

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(void) {
    printf("=== SBP-ML Master Suite (Polar8 4:4/7:1, SBP8, Polar16 8:8, SBP16 — pure uint32_t) ===\n\n");

    /* 1. SSM / Mamba 10,000 steps */
    {
        int32_t b4 = 0, b16 = 0;
        uint8_t h4 = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, 0u);
        uint8_t A4 = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, 1u);
        uint8_t B4 = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, 0u);
        uint16_t h16 = sbp_ml_p16_88_pack(SBP_ML_P16_88_R_MID, 0u);
        uint16_t A16 = sbp_ml_p16_88_pack(SBP_ML_P16_88_R_MID, 1u);
        uint16_t B16 = sbp_ml_p16_88_pack(SBP_ML_P16_88_R_MID, 0u);
        double t0 = now_ns();
        for (uint32_t t = 0u; t < 10000u; t++) h4 = sbp_ml_ssm_step_p8_44(h4, A4, B4, B4, &b4);
        double ns4 = (now_ns() - t0) / 10000.0;
        t0 = now_ns();
        for (uint32_t t = 0u; t < 10000u; t++) h16 = sbp_ml_ssm_step_p16_88(h16, A16, B16, B16, &b16);
        double ns16 = (now_ns() - t0) / 10000.0;
        printf("[1. SSM 10,000 steps]\n");
        printf("  Polar8(4:4)  : %.2f ns/step | rho=%u beta=%d\n", ns4, sbp_ml_p8_44_rho(h4), b4);
        printf("  Polar16(8:8) : %.2f ns/step | rho=%u beta=%d\n\n", ns16, sbp_ml_p16_88_rho(h16), b16);
    }

    /* 2. AdamW 500 steps (pure uint32_t) */
    {
        sbp_ml_adamw_state_p8_44_t st44 = { sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 0u), 0, 0, 0 };
        sbp_ml_adamw_state_p8_71_t st71 = { sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 56u), 0, 0, 0 };
        sbp_ml_adamw_state_p16_88_t stp16 = { sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(120u, 0u), 0, 0, 0 };
        sbp_ml_adamw_state_sbp16_t sts16 = { (uint16_t)SBP_ML_SBP16_ONE, (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)(SBP_ML_SBP16_MSB + 10u), 0, 0, 0 };
        for (uint32_t t = 0u; t < 500u; t++) {
            sbp_ml_adamw_step_p8_44(&st44, sbp_ml_p8_44_pack(7u, 0u),
                                    sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(7u, 0u),
                                    sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(6u, 0u),
                                    sbp_ml_p8_44_pack(6u, 0u), sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(4u, 0u));
            sbp_ml_adamw_step_p8_71(&st71, sbp_ml_p8_71_pack(0u, 60u),
                                    sbp_ml_p8_71_pack(0u, 63u), sbp_ml_p8_71_pack(0u, 56u),
                                    sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 50u),
                                    sbp_ml_p8_71_pack(0u, 56u), sbp_ml_p8_71_pack(0u, 63u), sbp_ml_p8_71_pack(0u, 40u));
            sbp_ml_adamw_step_p16_88(&stp16, sbp_ml_p16_88_pack(120u, 0u),
                                     sbp_ml_p16_88_pack(127u, 0u), sbp_ml_p16_88_pack(112u, 0u),
                                     sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(100u, 0u),
                                     sbp_ml_p16_88_pack(112u, 0u), sbp_ml_p16_88_pack(127u, 0u), sbp_ml_p16_88_pack(80u, 0u));
            sbp_ml_adamw_step_sbp16(&sts16, (uint16_t)(SBP_ML_SBP16_ONE - 64u),
                                    (uint16_t)(SBP_ML_SBP16_ONE - 16u), (uint16_t)(SBP_ML_SBP16_ONE - 256u),
                                    (uint16_t)(SBP_ML_SBP16_ONE - 4u), (uint16_t)(SBP_ML_SBP16_ONE - 512u),
                                    (uint16_t)(SBP_ML_SBP16_ONE - 256u), (uint16_t)(SBP_ML_SBP16_ONE - 8u), (uint16_t)(SBP_ML_SBP16_ONE - 1024u));
        }
        printf("[2. AdamW 500 steps]\n");
        printf("  Polar8(4:4)  : w=0x%02X beta_w=%d beta_m=%d beta_v=%d\n", st44.w, st44.beta_w, st44.beta_m, st44.beta_v);
        printf("  Polar8(7:1)  : w=0x%02X beta_w=%d beta_m=%d beta_v=%d\n", st71.w, st71.beta_w, st71.beta_m, st71.beta_v);
        printf("  Polar16(8:8) : w=0x%04X beta_w=%d beta_m=%d beta_v=%d\n", stp16.w, stp16.beta_w, stp16.beta_m, stp16.beta_v);
        printf("  SBP16        : w=0x%04X beta_w=%d beta_m=%d beta_v=%d\n\n", sts16.w, sts16.beta_w, sts16.beta_m, sts16.beta_v);
    }

    /* 3. Conv2D 3x3 on 64x64 */
    {
        static uint8_t img[64 * 64], kern[9], out8[64 * 64];
        static uint16_t out16[64 * 64];
        for (uint32_t i = 0u; i < 64u * 64u; i++) img[i] = sbp_ml_p8_71_pack(i & 1u, 64u + (i & 3u));
        for (uint32_t i = 0u; i < 9u; i++) kern[i] = sbp_ml_p8_71_pack(0u, 64u + (i & 1u));
        int32_t b8 = 0, bm = 0;
        double t0 = now_ns(); sbp_ml_conv2d_3x3_p8_71(img, kern, out8, 64u, 64u, &b8); double t8 = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_conv2d_3x3_p8_71_to_sbp16(img, kern, out16, 64u, 64u, &bm); double tm = (now_ns() - t0) / 1e6;
        printf("[3. Conv2D 3x3 (64x64)]\n");
        printf("  Polar8(7:1)     : %.3f ms | beta=%d\n", t8, b8);
        printf("  Mixed P8->SBP16 : %.3f ms | beta=%d\n", tm, bm);
    }
    return 0;
}
