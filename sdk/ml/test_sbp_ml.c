/*
 * test_sbp_ml.c — Comprehensive Verification Suite for Clean Rocq-Verified sdk/ml/
 *
 * Verifies:
 *   1. Live Rocq 9.1.1 OCaml Oracle bit-exact parity (sbpml_verify_coq_oracle() == 0)
 *   2. Exhaustive SBP4 <-> SBP8 <-> Polar16 <-> Polar8 converters & sentinel safety
 *   3. Pure-integer F32/BF16/F16 raw-bit ingest (zero float/double types)
 *   4. Linear GEMV/GEMM/Backward/VecAdd with dynamic N06 rebase (zero silent clamping)
 *   5. ALL Polar16 nonlinears (RoPE, Softmax, RMSNorm, LayerNorm, tanh, softcap,
 *      sigmoid, SiLU, SwiGLU, GELU, GeGLU, ReLU, backward) + odd symmetry
 *   6. Attention with dynamic-scale Polar8 KV cache (GQA, causal, SWA)
 *   7. Conv2D, GRU, Polar16 SSM (100-step zero-drift unit decay), MoE, PLE
 *   8. Unified geometric SBP8 training (SGD/Momentum/AdamW) -> dynamic SBP8->SBP4 sync
 *      -> SBP4 inference convergence
 *   9. Deterministic 32-bit FNV-1a checksum across all outputs to assert
 *      100% BIT-EXACT parity between -mavx2 -fopenmp and -mno-avx2 -fopenmp!
 *
 * ZERO float, ZERO double, ZERO <math.h>, ZERO int64_t/uint64_t/__int128.
 */
#include "sbp_ml.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t g_hash = 2166136261u;

static void hash_bytes(const void *p, size_t n) {
    const uint8_t *b = (const uint8_t *)p;
    for (size_t i = 0; i < n; ++i) {
        g_hash ^= (uint32_t)b[i];
        g_hash *= 16777619u;
    }
}

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); \
        return 1; \
    } \
} while (0)

static int test_coq_oracle(void) {
    int rc = sbpml_verify_coq_oracle();
    CHECK(rc == 0, "Rocq 9.1.1 OCaml golden oracle parity");
    return 0;
}

static int test_converters_and_sentinels(void) {
    /* Exhaustive SBP4 -> SBP8 */
    sbp4_blk32_t b4;
    b4.hdr = sbpml_hdr_pack(0, 0);
    for (size_t i = 0; i < 16; ++i) {
        uint8_t lo = (uint8_t)(i & 15u);
        uint8_t hi = (uint8_t)((15u - i) & 15u);
        b4.qs[i] = (uint8_t)(lo | (uint8_t)(hi << 4));
    }
    sbp8_blk32_t b8;
    sbp_ml_s4_blk_to_s8_blk(&b4, &b8, 1u);
    for (size_t i = 0; i < 16; ++i) {
        CHECK(b8.ws[2u * i]      == sbpml_s4_to_s8((uint8_t)(i & 15u)),        "s4->s8 lo parity");
        CHECK(b8.ws[2u * i + 1u] == sbpml_s4_to_s8((uint8_t)((15u - i) & 15u)), "s4->s8 hi parity");
    }
    hash_bytes(&b8, sizeof(b8));

    /* Exhaustive SBP8 <-> Polar16 roundtrip */
    uint8_t s8_all[256], s8_rt[256];
    sbp_polar16_t p16_all[256];
    for (size_t i = 0; i < 256; ++i) s8_all[i] = (uint8_t)i;
    sbp_ml_s8_to_p16_n(s8_all, p16_all, 256u);
    sbp_ml_p16_to_s8_n(p16_all, s8_rt, 256u);
    for (size_t i = 0; i < 256; ++i) {
        CHECK(p16_all[i] == sbpml_s8_to_p16((uint8_t)i), "AVX2/scalar s8->p16 parity");
        CHECK(s8_rt[i]   == sbpml_p16_to_s8(p16_all[i]), "AVX2/scalar p16->s8 parity");
        if (i >= 2u && i <= 253u) CHECK(s8_rt[i] == (uint8_t)i, "s8<->p16 exact roundtrip");
    }
    CHECK(p16_all[0] == 0u && p16_all[1] == (1u << 8) && p16_all[254] == (254u << 8) && p16_all[255] == (255u << 8),
          "s8->p16 sentinels");
    hash_bytes(p16_all, sizeof(p16_all));

    /* Exhaustive Polar8 <-> Polar16 roundtrip (zero beta + non-zero beta) */
    polar8_blk32_t p8_blks[6];
    sbp_polar16_t p16_from_p8[192];
    polar8_blk32_t p8_rt[6];
    size_t idx = 0;
    for (int32_t r = 2; r <= 13; ++r) {
        for (int32_t t = 0; t < 16; ++t) {
            p8_blks[idx >> 5].ks[idx & 31u] = sbpml_p8_pack(r, t);
            p8_blks[idx >> 5].beta = 0;
            idx++;
        }
    }
    sbp_ml_p8_blk_to_p16(p8_blks, p16_from_p8, 6u);
    sbp_ml_p16_to_p8_blk(p16_from_p8, p8_rt, 6u);
    for (size_t b = 0; b < 6u; ++b) {
        CHECK(p8_rt[b].beta == 0, "p8 zero-beta preserved");
        for (size_t j = 0; j < 32u; ++j) {
            CHECK(p8_rt[b].ks[j] == p8_blks[b].ks[j], "p8<->p16 exact roundtrip");
        }
    }
    hash_bytes(p16_from_p8, sizeof(p16_from_p8));

    /* Pure-integer IEEE-754 bit-pattern ingest (zero float types) */
    uint32_t f32_bits[32];
    for (size_t i = 0; i < 32; ++i) f32_bits[i] = 0x3F800000u; /* +1.0 */
    f32_bits[0] = 0x00000000u; /* 0.0 */
    f32_bits[1] = 0x3F800000u; /* +1.0 */
    f32_bits[2] = 0xBF800000u; /* -1.0 */
    f32_bits[3] = 0x7F800000u; /* +INF */
    f32_bits[4] = 0xFF800000u; /* -INF */
    f32_bits[5] = 0x7FC00000u; /* NaN */
    sbp8_blk32_t fb8;
    sbp_ml_f32bits_to_sbp8_blk(f32_bits, &fb8, 1u);
    CHECK(fb8.ws[0] == 0u,   "f32bits 0.0 -> 0");
    CHECK(fb8.ws[1] == 192u, "f32bits +1.0 -> ONE (0xC0)");
    CHECK(fb8.ws[2] == 63u,  "f32bits -1.0 -> -ONE (0x3F)");
    CHECK(fb8.ws[3] == 254u, "f32bits +INF -> 254");
    CHECK(fb8.ws[4] == 1u,   "f32bits -INF -> 1");
    CHECK(fb8.ws[5] == 255u, "f32bits NaN -> 255");

    uint16_t bf16_bits[32], f16_bits[32];
    for (size_t i = 0; i < 32; ++i) { bf16_bits[i] = 0x3F80u; f16_bits[i] = 0x3C00u; }
    sbp8_blk32_t bf8, fh8;
    sbp_ml_bf16bits_to_sbp8_blk(bf16_bits, &bf8, 1u);
    sbp_ml_f16bits_to_sbp8_blk(f16_bits, &fh8, 1u);
    CHECK(bf8.ws[0] == 192u && fh8.ws[0] == 192u, "bf16/f16 +1.0 -> 0xC0");
    hash_bytes(&fb8, sizeof(fb8));
    return 0;
}

static int test_linear_and_dynamic_rebase(void) {
    /* GEMV & GEMM: M=36 (tests full block + partial tail), K_blks=2 (64 elems), B=3 */
    const size_t M = 36u, K_blks = 2u, B = 3u;
    const size_t M_blks = (M + 31u) >> 5;
    sbp4_blk32_t W[36 * 2];
    sbp8_blk32_t X[3 * 2], Y[3 * 2];

    for (size_t m = 0; m < M; ++m) {
        for (size_t kb = 0; kb < K_blks; ++kb) {
            W[m * K_blks + kb].hdr = sbpml_hdr_pack(0, (int32_t)((m + kb) & 3u) * 32);
            for (size_t i = 0; i < 16; ++i) {
                uint8_t lo = (uint8_t)(8u + ((m + kb + i) % 6u));     /* [8..13] pos */
                uint8_t hi = (uint8_t)(2u + ((m + kb + i + 1u) % 6u));/* [2..7]  neg */
                W[m * K_blks + kb].qs[i] = (uint8_t)(lo | (uint8_t)(hi << 4));
            }
        }
    }
    for (size_t b = 0; b < B; ++b) {
        for (size_t kb = 0; kb < K_blks; ++kb) {
            X[b * K_blks + kb].beta = (int8_t)(b);
            for (size_t i = 0; i < 32; ++i) {
                X[b * K_blks + kb].ws[i] = (uint8_t)(160u + ((b * 13u + kb * 7u + i * 3u) % 70u));
            }
        }
    }
    sbp_ml_gemm(W, X, Y, B, M, K_blks, 1);
    for (size_t b = 0; b < B * M_blks; ++b) {
        for (size_t i = 0; i < 32; ++i) {
            CHECK(Y[b].ws[i] != 255u, "GEMM output has no NaN");
        }
    }
    hash_bytes(Y, sizeof(Y));

    /* Dynamic N06 rebase stress test: large positive weights (0xD) x large activations (0xFC) */
    sbp4_blk32_t W_big[1];
    sbp8_blk32_t X_big[1], Y_big[1];
    W_big[0].hdr = sbpml_hdr_pack(0, 0);
    memset(W_big[0].qs, 0xDD, 16u); /* all 0xD = largest positive SBP4 */
    X_big[0].beta = 0;
    memset(X_big[0].ws, 0xFC, 32u); /* near-top positive SBP8 */
    sbp_ml_gemv(W_big, X_big, Y_big, 1u, 1u, 1);
    CHECK(Y_big[0].beta > 0, "Dynamic N06 rebase incremented beta on overflow (zero silent clamp)");
    CHECK(Y_big[0].ws[0] >= 128u && Y_big[0].ws[0] <= 253u, "Rebased output stays finite in [128..253]");
    hash_bytes(Y_big, sizeof(Y_big));

    /* VecAdd & Backward */
    sbp8_blk32_t sum_blk[2];
    sbp_ml_vec_add_s8(&X[0], &X[2], sum_blk, 2u, 1);
    hash_bytes(sum_blk, sizeof(sum_blk));

    sbp8_blk32_t W_m[4 * 2], dY[1], dX[2], dW[4 * 2];
    for (size_t i = 0; i < 8; ++i) {
        W_m[i].beta = 0;
        for (size_t j = 0; j < 32; ++j) W_m[i].ws[j] = (uint8_t)(180u + ((i + j) % 30u));
    }
    dY[0].beta = 0;
    for (size_t j = 0; j < 32; ++j) dY[0].ws[j] = (j < 4u) ? (uint8_t)(190u + j) : 0u;
    sbp_ml_linear_backward(W_m, &X[0], dY, dX, dW, 4u, 2u, 1);
    hash_bytes(dX, sizeof(dX));
    hash_bytes(dW, sizeof(dW));
    return 0;
}

static int test_polar16_nonlinears(void) {
    const size_t N = 260u; /* non-multiple of 8 to test AVX2 main + scalar tail */
    sbp_polar16_t in[260], up[260], out[260], dx[260];
    for (size_t i = 0; i < N; ++i) {
        int32_t r = (int32_t)(i % 256u);
        int32_t t = (i & 1u) ? SBPML_P16_HT : 0;
        in[i] = sbpml_p16_pack(r, t);
        up[i] = sbpml_p16_pack(2 + (int32_t)((i * 7u) % 250u), (int32_t)((i * 19u) & 255u));
    }

    /* Tanh + exact odd symmetry + parity */
    sbp_ml_tanh_p16(in, out, N);
    for (size_t i = 0; i < N; ++i) {
        CHECK(out[i] == sbpml_p16_tanh(in[i]), "AVX2/scalar tanh parity");
        if (!sbpml_p16_is_sentinel(in[i])) {
            CHECK(sbpml_p16_rho(out[i]) <= SBPML_P16_HR, "tanh bounded on unit disk");
            CHECK(sbpml_p16_tanh(sbpml_p16_neg(in[i])) == sbpml_p16_neg(out[i]), "tanh exact odd symmetry");
        }
    }
    hash_bytes(out, sizeof(out));

    /* Softcap */
    sbp_ml_softcap_p16(in, out, N, 160);
    for (size_t i = 0; i < N; ++i) CHECK(out[i] == sbpml_p16_softcap(in[i], 160), "softcap parity");
    hash_bytes(out, sizeof(out));

    /* Sigmoid */
    sbp_ml_sigmoid_p16(in, out, N);
    for (size_t i = 0; i < N; ++i) {
        CHECK(out[i] == sbpml_p16_sigmoid(in[i]), "sigmoid parity");
        if (!sbpml_p16_is_sentinel(in[i])) {
            CHECK(sbpml_p16_theta(out[i]) == 0 && sbpml_p16_rho(out[i]) <= SBPML_P16_HR, "sigmoid pos ray");
        }
    }
    hash_bytes(out, sizeof(out));

    /* SiLU, SwiGLU, GELU, GeGLU, ReLU */
    sbp_ml_silu_p16(in, out, N);
    for (size_t i = 0; i < N; ++i) CHECK(out[i] == (uint16_t)sbpml_p16_silu(in[i]).w, "silu parity");
    hash_bytes(out, sizeof(out));

    sbp_ml_swiglu_p16(in, up, out, N);
    for (size_t i = 0; i < N; ++i) CHECK(out[i] == (uint16_t)sbpml_p16_swiglu(in[i], up[i]).w, "swiglu parity");
    hash_bytes(out, sizeof(out));

    sbp_ml_gelu_p16(in, out, N);
    for (size_t i = 0; i < N; ++i) CHECK(out[i] == (uint16_t)sbpml_p16_gelu(in[i]).w, "gelu parity");
    hash_bytes(out, sizeof(out));

    sbp_ml_geglu_p16(in, up, out, N);
    for (size_t i = 0; i < N; ++i) CHECK(out[i] == (uint16_t)sbpml_p16_geglu(in[i], up[i]).w, "geglu parity");
    hash_bytes(out, sizeof(out));

    sbp_ml_relu_p16(in, out, N);
    for (size_t i = 0; i < N; ++i) CHECK(out[i] == sbpml_p16_relu(in[i]), "relu parity");
    hash_bytes(out, sizeof(out));

    /* Backward activations */
    for (int32_t kind = 0; kind <= 4; ++kind) {
        sbp_ml_act_backward_p16(in, up, dx, N, kind);
        hash_bytes(dx, sizeof(dx));
    }

    /* RoPE: 4x90 identity & rho preservation */
    sbp_polar16_t rp[32], rp_orig[32];
    int32_t dth[16];
    for (size_t i = 0; i < 32; ++i) rp[i] = rp_orig[i] = sbpml_p16_pack(100 + (int32_t)i, (int32_t)(i * 7u));
    for (size_t i = 0; i < 16; ++i) dth[i] = SBPML_P16_QT;
    for (int turn = 0; turn < 4; ++turn) sbp_ml_rope_p16(rp, dth, 2u, 16u);
    for (size_t i = 0; i < 32; ++i) CHECK(rp[i] == rp_orig[i], "RoPE 4x90 exact identity");

    /* Softmax + RMSNorm + LayerNorm */
    sbp_polar16_t sm_in[2 * 12], sm_out[2 * 12];
    for (size_t i = 0; i < 24; ++i) sm_in[i] = sbpml_p16_pack(100 + (int32_t)((i * 9u) % 60u), 0);
    sbp_ml_softmax_p16(sm_in, sm_out, 2u, 12u, 1);
    for (size_t i = 0; i < 24; ++i) CHECK(!sbpml_p16_is_sentinel(sm_out[i]), "softmax finite");
    hash_bytes(sm_out, sizeof(sm_out));

    sbp8_blk32_t nx[2 * 2], ny[2 * 2];
    sbp_polar16_t gamma[64], bias[64];
    for (size_t i = 0; i < 4; ++i) {
        nx[i].beta = 0;
        for (size_t j = 0; j < 32; ++j) nx[i].ws[j] = (uint8_t)(160u + ((i * 17u + j * 3u) % 60u));
    }
    for (size_t i = 0; i < 64; ++i) {
        gamma[i] = sbpml_p16_pack(SBPML_P16_HR, 0);
        bias[i]  = sbpml_p16_pack(120, 0);
    }
    sbp_ml_rmsnorm_s8(nx, gamma, ny, 2u, 2u, 1);
    hash_bytes(ny, sizeof(ny));
    sbp_ml_layernorm_s8(nx, gamma, bias, ny, 2u, 2u, 1);
    hash_bytes(ny, sizeof(ny));
    return 0;
}

static int test_attention_polar8_kv_and_layers(void) {
    /* GQA Attention: 4 Q heads, 2 KV heads, head_blks=1 (head_dim=32), seq_len=6 */
    const size_t n_q = 4u, n_kv = 2u, h_blks = 1u, seq = 6u;
    sbp8_blk32_t q[4], k_step[2], v_step[2], attn_out[4];
    polar8_blk32_t k_cache[6 * 2], v_cache[6 * 2];
    int32_t rope[32];
    for (size_t i = 0; i < 32; ++i) rope[i] = (int32_t)(i * 5u + 3u);

    for (size_t pos = 0; pos < seq; ++pos) {
        for (size_t h = 0; h < n_kv; ++h) {
            k_step[h].beta = 0; v_step[h].beta = 0;
            for (size_t i = 0; i < 32; ++i) {
                k_step[h].ws[i] = (uint8_t)(165u + ((pos * 11u + h * 7u + i * 3u) % 55u));
                v_step[h].ws[i] = (uint8_t)(170u + ((pos * 5u  + h * 13u + i) % 50u));
            }
        }
        sbp_ml_kv_cache_append(k_step, v_step, rope, k_cache + pos * n_kv * h_blks,
                               v_cache + pos * n_kv * h_blks, n_kv, h_blks);
    }
    for (size_t h = 0; h < n_q; ++h) {
        q[h].beta = 0;
        for (size_t i = 0; i < 32; ++i) q[h].ws[i] = (uint8_t)(175u + ((h * 9u + i * 2u) % 45u));
    }
    /* Causal + SWA window=4 at q_pos=5 */
    sbp_ml_gqa_attn(q, rope, k_cache, v_cache, attn_out, n_q, n_kv, h_blks, seq, 5u, 4, 1, 1);
    for (size_t h = 0; h < n_q; ++h) {
        for (size_t i = 0; i < 32; ++i) CHECK(attn_out[h].ws[i] != 255u, "GQA Polar8-KV output finite");
    }
    hash_bytes(attn_out, sizeof(attn_out));

    /* Conv2D: 4x4 input, 1 in_ch_blk, 2x2 kernel, 4 out_ch -> 3x3 output */
    sbp4_blk32_t cw[4 * 2 * 2 * 1];
    sbp8_blk32_t cx[4 * 4 * 1], cy[3 * 3 * 1];
    for (size_t i = 0; i < 16; ++i) {
        cw[i].hdr = sbpml_hdr_pack(0, 0);
        memset(cw[i].qs, 0xCA, 16u);
        cx[i].beta = 0;
        memset(cx[i].ws, (uint8_t)(185u + (i % 15u)), 32u);
    }
    sbp_ml_conv2d(cw, cx, cy, 4u, 1u, 4u, 4u, 2u, 2u, 1);
    hash_bytes(cy, sizeof(cy));

    /* GRU + PLE */
    sbp_polar16_t gate[32];
    for (size_t i = 0; i < 32; ++i) gate[i] = sbpml_p16_pack(120, 0);
    sbp8_blk32_t h_out[1], ple_out[1];
    sbp_ml_gru_step(&q[0], &q[1], gate, h_out, 1u, 1);
    sbp_ml_ple_apply(&q[0], &q[1], gate, ple_out, 1u, 1);
    hash_bytes(h_out, sizeof(h_out));
    hash_bytes(ple_out, sizeof(ple_out));

    /* Polar16 SSM: 100 steps at unit decay (decay_rho = 128) -> exact ZERO radial drift! */
    sbp_polar16_t st[16];
    int32_t om[16], dr[16];
    for (size_t i = 0; i < 16; ++i) {
        st[i] = sbpml_p16_pack(140 + (int32_t)i, (int32_t)(i * 11u));
        om[i] = (int32_t)(7u + i);
        dr[i] = SBPML_P16_HR;
    }
    for (int step = 0; step < 100; ++step) sbp_ml_ssm_step(st, om, dr, 16u);
    for (size_t i = 0; i < 16; ++i) {
        CHECK(sbpml_p16_rho(st[i]) == 140 + (int32_t)i, "Polar16 SSM 100-step zero radial drift");
    }
    hash_bytes(st, sizeof(st));

    /* MoE Top-2 Routing */
    sbp8_blk32_t logits[1];
    logits[0].beta = 0;
    for (size_t i = 0; i < 32; ++i) logits[0].ws[i] = (uint8_t)(140u + i);
    logits[0].ws[3] = 240u;
    logits[0].ws[6] = 230u;
    int32_t eids[2];
    sbp_polar16_t ew[2];
    sbp_ml_moe_route_topk(logits, 8u, 2u, eids, ew, 1);
    CHECK(eids[0] == 3 && eids[1] == 6, "MoE selects exact top-2 experts");
    hash_bytes(ew, sizeof(ew));
    return 0;
}

static int test_unified_training_and_sbp4_sync(void) {
    /* End-to-end geometric SBP8 training (SGD + Momentum + AdamW) -> dynamic SBP8->SBP4 sync -> inference */
    sbp8_blk32_t W_sgd[2], W_mom[2], V_mom[2], W_adam[2], M_adam[2], V_adam[2], G[2], Target[2];
    for (size_t b = 0; b < 2; ++b) {
        W_sgd[b].beta = W_mom[b].beta = V_mom[b].beta = 0;
        W_adam[b].beta = M_adam[b].beta = V_adam[b].beta = G[b].beta = Target[b].beta = 0;
        for (size_t i = 0; i < 32; ++i) {
            W_sgd[b].ws[i]  = (uint8_t)(215u - (i & 7u)); /* start above target */
            W_mom[b].ws[i]  = W_sgd[b].ws[i];
            W_adam[b].ws[i] = W_sgd[b].ws[i];
            V_mom[b].ws[i]  = 0u;
            M_adam[b].ws[i] = 0u;
            V_adam[b].ws[i] = 0u;
            Target[b].ws[i] = (uint8_t)(185u + (i & 3u)); /* target around ONE */
        }
    }
    int32_t init_err = 0;
    for (size_t b = 0; b < 2; ++b)
        for (size_t i = 0; i < 32; ++i) {
            int32_t d = (int32_t)W_sgd[b].ws[i] - (int32_t)Target[b].ws[i];
            init_err += (d < 0) ? -d : d;
        }

    for (int step = 0; step < 16; ++step) {
        /* Compute signed direction gradient in geometric SBP8 */
        for (size_t b = 0; b < 2; ++b) {
            for (size_t i = 0; i < 32; ++i) {
                int32_t diff = (int32_t)W_sgd[b].ws[i] - (int32_t)Target[b].ws[i];
                if (diff == 0) G[b].ws[i] = 0u;
                else if (diff > 0) G[b].ws[i] = (uint8_t)sbpml_clamp(184 + diff, 128, 230);
                else               G[b].ws[i] = (uint8_t)sbpml_s8_neg(sbpml_clamp(184 - diff, 128, 230));
            }
        }
        sbp_ml_sgd_step(W_sgd, G, 2u, 2, 1);
        sbp_ml_sgd_mom_step(W_mom, V_mom, G, 2u, 1, 2, 1);
        sbp_ml_adamw_step(W_adam, M_adam, V_adam, G, 2u, 4, 2, 1);
    }

    int32_t final_err = 0;
    for (size_t b = 0; b < 2; ++b) {
        for (size_t i = 0; i < 32; ++i) {
            CHECK(W_sgd[b].ws[i]  != 255u && W_sgd[b].ws[i]  != 1u && W_sgd[b].ws[i]  != 254u, "SGD finite");
            CHECK(W_mom[b].ws[i]  != 255u && W_mom[b].ws[i]  != 1u && W_mom[b].ws[i]  != 254u, "Momentum finite");
            CHECK(W_adam[b].ws[i] != 255u && W_adam[b].ws[i] != 1u && W_adam[b].ws[i] != 254u, "AdamW finite");
            int32_t d = (int32_t)W_sgd[b].ws[i] - (int32_t)Target[b].ws[i];
            final_err += (d < 0) ? -d : d;
        }
    }
    CHECK(final_err < init_err, "Geometric SBP8 training strictly reduced weight error");

    /* Dynamic SBP8 -> SBP4 sync + inference check */
    sbp4_blk32_t W_infer[2];
    sbp_ml_sync_sbp8_to_sbp4(W_sgd, W_infer, 2u);
    sbp8_blk32_t x_one[2], y_inf[1];
    for (size_t b = 0; b < 2; ++b) {
        x_one[b].beta = 0;
        memset(x_one[b].ws, SBPML_S8_ONE, 32u);
    }
    sbp_ml_gemv(W_infer, x_one, y_inf, 1u, 2u, 1);
    CHECK(y_inf[0].ws[0] >= 128u && y_inf[0].ws[0] <= 253u, "Synced SBP4 inference produces valid positive geometric SBP8");
    hash_bytes(W_sgd, sizeof(W_sgd));
    hash_bytes(W_mom, sizeof(W_mom));
    hash_bytes(W_adam, sizeof(W_adam));
    hash_bytes(W_infer, sizeof(W_infer));
    hash_bytes(y_inf, sizeof(y_inf));
    return 0;
}

int main(void) {
    if (test_coq_oracle() != 0) return 1;
    if (test_converters_and_sentinels() != 0) return 1;
    if (test_linear_and_dynamic_rebase() != 0) return 1;
    if (test_polar16_nonlinears() != 0) return 1;
    if (test_attention_polar8_kv_and_layers() != 0) return 1;
    if (test_unified_training_and_sbp4_sync() != 0) return 1;
    printf("PASS [%s] checksum=0x%08X (all 6 suites + Rocq 9.1.1 oracle bit-exact!)\n",
           sbp_ml_isa_name(), g_hash);
    return 0;
}
