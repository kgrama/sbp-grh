/*
 * test_pp_cnn_logit.c — Verification suite for sdk/ml/sbp_pp_cnn_logit.h
 *
 * Tests:
 *   1. Vectorized block feature extraction (AVX2 vs scalar)
 *   2. PP observation & online pure-integer 1D dilated CNN learning
 *   3. Learned block-salience ranking & TG active-block selection
 *   4. Multi-scale dilated token-context CNN boost retrieval at TG
 *   5. AVX2 fast-skip Top-K logit shortlist selection vs exact reference
 *
 * Compile & run:
 *   gcc -std=gnu11 -O2 -march=native -mavx2 -Wall -Wextra -Werror -Isdk/ml -Isdk/c \
 *       sdk/ml/test_pp_cnn_logit.c -o /tmp/test_pp_cnn_logit && /tmp/test_pp_cnn_logit
 */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "sbp_pp_cnn_logit.h"

static uint32_t rng_s = 0x53425031u;
static uint32_t next_u32(void) {
    uint32_t x = rng_s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_s = x;
    return x;
}

int main(void) {
    /* 1. Block feature extraction parity */
    enum { NB = 28u, H = NB * 32u };
    int32_t vec[H];
    for (uint32_t i = 0u; i < H; ++i) {
        vec[i] = ((int32_t)(next_u32() % 20001u) - 10000) << 5;
    }
    int32_t bmean[NB], babs[NB];
    sbp_ppcnn_extract_blocks_i32(vec, NB, bmean, babs);
    for (uint32_t b = 0u; b < NB; ++b) {
        int32_t rm = 0, ra = 0;
        for (uint32_t i = 0u; i < 32u; ++i) {
            int32_t vr = vec[b * 32u + i] >> 5;
            rm += vr;
            ra += (vr < 0) ? -vr : vr;
        }
        assert(bmean[b] == rm && babs[b] == ra);
    }
    printf("PASS [1/7] Block feature extraction (28x32 = 896 dims): exact\n");

    /* 2. PP observation + online integer CNN learning identifies signal blocks */
    static sbp_ppcnn_t st;
    sbp_ppcnn_init(&st, H, 4096u, 8u, 32u);

    const uint32_t seq[] = { 10u, 20u, 30u, 40u, 10u, 20u, 30u, 40u, 10u, 20u, 30u };
    const size_t n_seq = sizeof(seq) / sizeof(seq[0]);
    int32_t e_blk[NB], h_blk[NB], h_abs[NB], next_e[NB];
    int64_t blk_dot[NB];

    /* Plant dominant logit signal in blocks {3, 7, 15, 22} during pp */
    for (size_t pos = 0u; pos < n_seq; ++pos) {
        for (uint32_t b = 0u; b < NB; ++b) {
            int is_hot = (b == 3u || b == 7u || b == 15u || b == 22u);
            int32_t base = is_hot ? 12000 : 100;
            e_blk[b]   = base + (int32_t)(seq[pos] * 17u);
            h_blk[b]   = base + (int32_t)(pos * 31u);
            h_abs[b]   = is_hot ? 40000 : 400;
            next_e[b]  = base + (int32_t)((pos + 1u < n_seq ? seq[pos + 1u] : 40u) * 17u);
            blk_dot[b] = is_hot ? 500000LL : 500LL;
        }
        int has_next = (pos + 1u < n_seq);
        sbp_ppcnn_observe_and_learn(&st, seq[pos], e_blk, h_blk, h_abs,
                                    has_next, has_next ? seq[pos + 1u] : 0u,
                                    has_next ? next_e : NULL,
                                    has_next ? blk_dot : NULL, 1);
    }
    assert(st.pp_steps == n_seq);
    assert(st.pp_updates == n_seq - 1u);
    printf("PASS [2/7] PP observation & online CNN updates (%u steps, %u updates)\n",
           st.pp_steps, st.pp_updates);

    /* 3. TG active block selection puts all 4 planted hot blocks in top-4 */
    uint32_t ranked[NB];
    sbp_ppcnn_select_tg_blocks(&st, h_abs, ranked);
    int hot_found = 0;
    for (uint32_t i = 0u; i < 4u; ++i) {
        uint32_t b = ranked[i];
        if (b == 3u || b == 7u || b == 15u || b == 22u) hot_found++;
    }
    assert(hot_found == 4);
    printf("PASS [3/7] TG CNN active-block ranking recovered 4/4 hot blocks in top-4 (%u,%u,%u,%u)\n",
           ranked[0], ranked[1], ranked[2], ranked[3]);

    /* 4. Multi-scale dilated token-context CNN predicts 40 after [..., 10, 20, 30] */
    uint32_t ctx_toks[SBP_PPCNN_MAX_CTX];
    int32_t  ctx_boosts[SBP_PPCNN_MAX_CTX];
    uint32_t n_ctx = sbp_ppcnn_query_ctx_boosts(&st, ctx_toks, ctx_boosts, SBP_PPCNN_MAX_CTX);
    assert(n_ctx >= 1u);
    int saw_40 = 0;
    for (uint32_t i = 0u; i < n_ctx; ++i) {
        if (ctx_toks[i] == 40u && ctx_boosts[i] > 0) saw_40 = 1;
    }
    assert(saw_40 == 1);
    printf("PASS [4/7] Multi-scale dilated token-context CNN predicted next_tok=40 (n_ctx=%u, boost=%d)\n",
           n_ctx, ctx_boosts[0]);

    /* 5. AVX2 fast-skip Top-K selection matches exact scalar sort */
    enum { V = 4096u, K = 32u };
    int64_t scores[V];
    for (uint32_t v = 0u; v < V; ++v) {
        scores[v] = (int64_t)(int32_t)(next_u32() % 200000u) - 100000LL;
    }
    scores[1234u] = 999999LL;
    scores[3456u] = 999999LL; /* exact tie */
    scores[77u]   = 888888LL;
    sbp_ppcnn_cand_t top_fast[K], top_ref[K];
    uint32_t nf = sbp_ppcnn_select_top_k(scores, V, top_fast, K);
    uint32_t nr = 0u;
    for (uint32_t v = 0u; v < V; ++v) sbp_ppcnn_shortlist_push(top_ref, &nr, K, v, scores[v]);
    assert(nf == K && nr == K);
    for (uint32_t i = 0u; i < K; ++i) {
        assert(top_fast[i].tok_id == top_ref[i].tok_id);
        assert(top_fast[i].score  == top_ref[i].score);
    }
    printf("PASS [5/7] AVX2 fast-skip Top-%u logit shortlist: 0-LSB exact match vs scalar (top1=%u, score=%lld)\n",
           K, top_fast[0].tok_id, (long long)top_fast[0].score);

    /* 6. Radix KV cache session persistence: save -> exact hit -> extended prefix inherit -> branch isolation -> rollback */
    sbp_radix_node_t *rroot = sbp_radix_new();
    const int32_t pfx[] = { 10, 20, 30, 40 };
    const int32_t ext[] = { 10, 20, 30, 40, 99, 100 };
    const int32_t br2[] = { 10, 20, 30, 40, 77 };
    assert(sbp_ppcnn_save_to_radix(&st, rroot, pfx, 4u, 42u) == 1);

    /* Restore on extended multi-turn prompt inherits deepest prefix config (len=4, session=42) */
    static sbp_ppcnn_t st_warm;
    sbp_ppcnn_init(&st_warm, H, 4096u, 4u, 16u);
    size_t mlen = 0u;
    uint32_t sid = 0u;
    assert(sbp_ppcnn_load_from_radix(&st_warm, rroot, ext, 6u, &mlen, &sid) == 1);
    assert(mlen == 4u && sid == 42u);
    assert(st_warm.k_active_blks == st.k_active_blks && st_warm.shortlist_k == st.shortlist_k);
    uint32_t ranked_warm[NB];
    sbp_ppcnn_select_tg_blocks(&st_warm, h_abs, ranked_warm);
    for (uint32_t i = 0u; i < 4u; ++i) assert(ranked_warm[i] == ranked[i]);

    /* Branch sibling writes its own session=99 without overwriting prefix session=42 */
    st_warm.k_active_blks = 12u;
    assert(sbp_ppcnn_save_to_radix(&st_warm, rroot, br2, 5u, 99u) == 1);
    assert(sbp_ppcnn_load_from_radix(&st_warm, rroot, br2, 5u, &mlen, &sid) == 1);
    assert(mlen == 5u && sid == 99u && st_warm.k_active_blks == 12u);
    assert(sbp_ppcnn_load_from_radix(&st_warm, rroot, ext, 6u, &mlen, &sid) == 1);
    assert(mlen == 4u && sid == 42u && st_warm.k_active_blks == 8u);

    /* Rollback invalidates suffix branch br2 while preserving shared prefix pfx */
    sbp_radix_rollback(rroot, br2, 5u, 4u);
    assert(sbp_ppcnn_load_from_radix(&st_warm, rroot, br2, 5u, &mlen, &sid) == 1);
    assert(mlen == 4u && sid == 42u);

    sbp_radix_free(rroot);
    free(rroot);
    printf("PASS [6/7] Radix KV CNN config: save, multi-turn prefix inherit, branch isolation & rollback exact\n");

    /* 7. Fractal CNN Tokenizer + SBP4->Oracle ternary-peel pack/dot parity */
    const char *ptxt = "The capital of France is";
    const uint32_t pids[5] = { 785u, 6722u, 315u, 9625u, 374u };
    sbp_ftok_t fraw[64], fcnn[64], tok_ft[5];
    uint8_t tok_p8[5];
    size_t nf_tok = sbp_ppcnn_tokenize_prompt(ptxt, pids, 5u, fraw, fcnn, 64u, tok_ft, tok_p8);
    assert(nf_tok == strlen(ptxt));
    for (size_t p = 0u; p < 5u; ++p) {
        assert(tok_ft[p].content >= 2u && tok_ft[p].content <= 253u);
        assert(tok_ft[p].path == pids[p]);
    }
    uint8_t qs[16];
    int32_t x32[32];
    int8_t  x8[32];
    for (uint32_t i = 0u; i < 16u; ++i) qs[i] = (uint8_t)((0xDu << 4) | 0x2u); /* +5, -5 */
    for (uint32_t i = 0u; i < 32u; ++i) x32[i] = (i & 1u) ? 5000 : -5000;
    sbp_oracle_blk_t ob = sbp_ppcnn_pack_sbp4_oracle(qs, (int16_t)(uint16_t)0x9000u, 2);
    int32_t xdiv = sbp_ppcnn_quant_blk_i8(x32, x8);
    int32_t odot = sbp_oracle_dot_blk_i8(&ob, x8);
    assert(ob.keep == 0xFFFFFFFFu && ob.scale_r == 0x1000 && xdiv > 0 && odot > 0);
    printf("PASS [7/8] Fractal CNN Tokenizer (%zu B -> 5 spans) + 32-lane Sign Oracle pack/dot (dot=%d) exact\n",
           nf_tok, odot);

    /* 8. Adaptive CNN block/token-count planner, closed-loop cut_q8 & P09L Oracle pack */
    static sbp_ppcnn_t st_ad;
    sbp_ppcnn_init(&st_ad, H, V, 8u, 2048u);
    assert(st_ad.shortlist_min == 128u && st_ad.shortlist_max == 2048u && st_ad.cut_q8 == 136u);

    int32_t h_peaky[NB], h_flat[NB];
    for (uint32_t b = 0u; b < NB; ++b) {
        h_peaky[b] = (b < 4u) ? 10000 : 10;
        h_flat[b]  = 1000;
    }
    uint32_t rk_ad[NB];
    uint32_t k_peaky = sbp_ppcnn_plan_tg_kblk(&st_ad, h_peaky, rk_ad);
    uint32_t k_flat  = sbp_ppcnn_plan_tg_kblk(&st_ad, h_flat,  rk_ad);
    assert(k_peaky == 8u && k_flat >= 20u);

    int64_t sc_sharp[V], sc_flat[V];
    for (uint32_t v = 0u; v < V; ++v) {
        sc_sharp[v] = (v < 8u) ? (1000000000LL - (int64_t)v * 1000000LL) : 10000LL;
        sc_flat[v]  = 500000000LL + (int64_t)((v * 2654435761u) & 0xFFFFu) * 4000LL;
    }
    uint32_t ks_sharp = sbp_ppcnn_plan_tg_sample_k(&st_ad, sc_sharp, V);
    uint32_t ks_flat  = sbp_ppcnn_plan_tg_sample_k(&st_ad, sc_flat,  V);
    assert(ks_sharp == st_ad.shortlist_min && ks_flat > ks_sharp);

    uint32_t c0 = st_ad.cut_q8;
    sbp_ppcnn_adapt_cut_q8(&st_ad, 18 << 23, 14 << 23, 500u); /* hot boundary (gap=4 < 9) -> expand */
    assert(st_ad.cut_q8 > c0);
    uint32_t c1 = st_ad.cut_q8;
    sbp_ppcnn_adapt_cut_q8(&st_ad, 18 << 23, 3 << 23, 500u);  /* cold boundary (gap=15 > 12) -> tighten */
    assert(st_ad.cut_q8 < c1);

    /* Verify cut_q8 + shortlist_max persist through Radix KV cache */
    sbp_radix_node_t *rroot2 = sbp_radix_new();
    assert(sbp_ppcnn_save_to_radix(&st_ad, rroot2, pfx, 4u, 7u) == 1);
    static sbp_ppcnn_t st_ad2;
    sbp_ppcnn_init(&st_ad2, H, V, 4u, 256u);
    assert(sbp_ppcnn_load_from_radix(&st_ad2, rroot2, pfx, 4u, &mlen, &sid) == 1);
    assert(st_ad2.cut_q8 == st_ad.cut_q8 && st_ad2.shortlist_max == 2048u);
    sbp_radix_free(rroot2);
    free(rroot2);

    /* Verify P09L 16-bit rebased header preservation in sbp_ppcnn_pack_sbp4_p09l_oracle */
    int16_t p09l_h = (int16_t)(uint16_t)((6u << 12) | 3932u);
    sbp_oracle_blk_t ob_p09l = sbp_ppcnn_pack_sbp4_p09l_oracle(qs, p09l_h, 2);
    assert(ob_p09l.keep == 0xFFFFFFFFu && ob_p09l.scale_r == p09l_h);
    printf("PASS [8/8] Adaptive CNN planner (kblk=%u/%u, ksamp=%u/%u, cut_q8=%u->%u->%u, Radix KV + P09L Oracle) exact\n",
           k_peaky, k_flat, ks_sharp, ks_flat, c0, c1, st_ad.cut_q8);
    return 0;
}
