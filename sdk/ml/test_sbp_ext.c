/*
 * test_sbp_ext.c — Tests for all standalone SBP-ML extension headers:
 *   sbp_oracle.h, sbp_diffusion.h, sbp_self_mtp.h,
 *   sbp_radix_kv.h, sbp_altup.h, sbp_moe.h, sbp_attn_ext.h
 */
#include <stdio.h>
#include <stdlib.h>
#include "sbp_oracle.h"
#include "sbp_diffusion.h"
#include "sbp_self_mtp.h"
#include "sbp_radix_kv.h"
#include "sbp_altup.h"
#include "sbp_moe.h"
#include "sbp_attn_ext.h"
#include "sbp_sparse_draft.h"
#include "sbp_guardrail.h"
#include "sbp_fused_act.h"
#include "sbp_mtp_affine.h"

static int g_fail = 0;
#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "FAIL: %s (line %d)\n", (msg), __LINE__); g_fail++; } } while (0)

int main(void) {
    /* 1. Oracle */
    int8_t w[32], x[32];
    for (int i = 0; i < 32; i++) { w[i] = (int8_t)(i < 16 ? 20 : -15); x[i] = (int8_t)(i < 16 ? 10 : -10); }
    sbp_oracle_blk_t blk = sbp_oracle_pack_i8_blk(w, 32, 10);
    CHECK(sbp_oracle_dot_blk_i8(&blk, x) > 0, "oracle ternary-peel dot");
    CHECK(sbp_oracle_role_enabled(SBP_ORACLE_ROLE_HEAD) == 1, "oracle head role enabled");
    uint32_t cands[6] = { 0u, 1u, 4u, 5u, 8u, 12u };
    CHECK(sbp_oracle_dedup_tiles4(cands, 6) == 4u, "oracle tile4 dedup");

    /* 2. Diffusion + lookahead cache */
    sbp_diff_block_state_t st;
    sbp_diff_block_init(&st, 8, 42);
    int32_t pred[4] = { 42, 42, 99, 100 };
    CHECK(sbp_diff_block_step_verify(&st, pred, 4) == 3 && st.n_committed == 3, "diffusion verify");
    sbp_diff_causal_cache_t cc;
    sbp_diff_causal_cache_init(&cc, 4, 8);
    int32_t toks[4] = { 10, 20, 30, 40 };
    uint16_t logits[4 * 8];
    for (int i = 0; i < 32; i++) logits[i] = (uint16_t)(0x8000u + (uint16_t)i);
    sbp_diff_causal_cache_store(&cc, 100, toks, logits, 4);
    uint16_t out[8];
    CHECK(sbp_diff_causal_cache_try_hit(&cc, 100, 10, out) && out[0] == 0x8000u, "cache hit 0");
    CHECK(!sbp_diff_causal_cache_try_hit(&cc, 101, 999, out) && cc.rollbacks == 1, "cache rollback");
    sbp_diff_causal_cache_free(&cc);

    /* 3. Self-MTP */
    sbp_self_mtp_t mtp;
    sbp_self_mtp_init(&mtp);
    for (int s = 0; s < 8; s++) sbp_self_mtp_draft(&mtp, s, 50 + s, 100 + s, 101 + s);
    int32_t target[8] = { 101, 102, 103, 999, 105, 106, 107, 108 };
    CHECK(sbp_self_mtp_verify(&mtp, target) == 3 && mtp.rollback_pos == 54, "self-MTP verify");

    /* 4. Radix KV cache */
    sbp_radix_node_t *root = sbp_radix_new();
    int32_t seq[4] = { 5, 6, 7, 8 };
    sbp_radix_kv_entry_t kvs[4], got[4];
    for (int i = 0; i < 4; i++) { kvs[i].dim = 2; kvs[i].beta = 0; kvs[i].k[0] = (uint16_t)(100 + i); kvs[i].v[0] = (uint16_t)(200 + i); }
    sbp_radix_insert(root, seq, kvs, 4);
    CHECK(sbp_radix_lookup_prefix(root, seq, 4, got) == 4 && got[2].k[0] == 102, "radix prefix hit");
    sbp_radix_rollback(root, seq, 4, 2);
    CHECK(sbp_radix_lookup_prefix(root, seq, 4, got) == 2, "radix rollback");
    sbp_radix_act_dedup_t dd;
    sbp_radix_act_dedup_init(&dd);
    uint16_t act[4] = { 0xC001u, 0xC002u, 0xC003u, 0xC004u };
    int16_t act_beta = 0;
    CHECK(sbp_radix_act_dedup_lookup(&dd, 3u, SBP_ACT_TAG_QKV, 4u, &act_beta) == NULL && dd.misses == 1u, "dedup miss");
    sbp_radix_act_dedup_store(&dd, 3u, SBP_ACT_TAG_QKV, act, 4u, 2);
    const uint16_t *hit = sbp_radix_act_dedup_lookup(&dd, 3u, SBP_ACT_TAG_QKV, 4u, &act_beta);
    CHECK(hit != NULL && hit[2] == 0xC003u && act_beta == 2 && dd.hits == 1u, "dedup hit q/k/v");
    sbp_radix_free(root);
    free(root);

    /* 5. AltUp & PLE */
    int32_t idx = sbp_altup_idx(64, 16, 2, 5, 13);
    CHECK(sbp_altup_inv_s(64, 16, idx) == 2 && sbp_altup_inv_t(64, 16, idx) == 5 && sbp_altup_inv_c(64, idx) == 13, "altup bijection");
    int32_t beta = 0;
    uint16_t h[4] = { (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)SBP_ML_SBP16_MSB };
    uint16_t ple[4] = { (uint16_t)(SBP_ML_SBP16_MSB + 5u), (uint16_t)(SBP_ML_SBP16_MSB + 5u), (uint16_t)(SBP_ML_SBP16_MSB + 5u), (uint16_t)(SBP_ML_SBP16_MSB + 5u) };
    sbp_ple_apply_sbp16(h, ple, (uint16_t)SBP_ML_SBP16_ONE, 4, &beta);
    CHECK(h[0] != 0u, "PLE residual apply");

    /* 6. MoE flat addressing & routing counts */
    int32_t flat = sbp_moe_row_idx(128, 3, 17);
    CHECK(sbp_moe_row_expert(128, flat) == 3 && sbp_moe_row_local(128, flat) == 17, "moe flat bijection");
    CHECK(sbp_moe_group_stays_in_expert(128, 32) == 1, "moe group aligned");
    int32_t ids[6] = { 0, 2, 2, 1, 2, 0 }, counts[4];
    sbp_moe_count_routes(ids, 3, 2, 4, counts);
    CHECK(counts[0] == 2 && counts[1] == 1 && counts[2] == 3 && counts[3] == 0, "moe route counts");

    /* 7. Attention sinks, clamped SwiGLU, partial RoPE, m3 top-K */
    uint16_t sc[4] = { (uint16_t)(SBP_ML_SBP16_MSB + 10u), (uint16_t)(SBP_ML_SBP16_MSB + 20u),
                       (uint16_t)(SBP_ML_SBP16_MSB + 30u), (uint16_t)(SBP_ML_SBP16_MSB + 40u) };
    uint16_t pr[4];
    sbp_softmax_sink_sbp16(sc, (uint16_t)(SBP_ML_SBP16_MSB + 25u), pr, 4u, &beta);
    CHECK(pr[3] >= pr[0], "attention-sink softmax monotonic");
    uint16_t sg = sbp_clamped_swiglu_sbp16((uint16_t)(SBP_ML_SBP16_MSB + 10u), (uint16_t)(SBP_ML_SBP16_MSB + 12u),
                                           (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)(SBP_ML_SBP16_MSB + 100u),
                                           (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)(SBP_ML_SBP16_MSB + 100u), &beta);
    CHECK(sg != 0u, "clamped SwiGLU valid");
    CHECK(sbp_rope_split_half_partner(32, 5) == 21 && sbp_rope_is_tail(32, 32) == 1, "partial RoPE helpers");
    CHECK(sbp_corr_k_for_bpw(3) == 4 && sbp_corr_k_for_bpw(7) == 1 && sbp_corr_slot_idx(4, 5, 2) == 22, "m3 top-K slot");

    /* 8. Unified keep + nextx + draft-pass module & remaining extension headers */
    sbp_sparse_draft_t sd;
    sbp_sparse_draft_init(&sd, 8u, 25u, 10u, 1, 5, 2, 3, 12);
    for (uint32_t i = 0u; i < 8u; i++) sbp_sparse_draft_observe(&sd, i, i * 10u);
    CHECK(sbp_sparse_draft_build_mask(&sd) == 2u && !sbp_sparse_draft_is_live(&sd, 0u) && sbp_sparse_draft_is_live(&sd, 7u), "sparse draft mask");
    CHECK(sbp_sparse_draft_layer_is_approx(&sd, 0) == 1 && sbp_sparse_draft_layer_is_approx(&sd, 1) == 0 && sbp_sparse_draft_layer_is_approx(&sd, 10) == 0, "sparse draft schedule");

    uint16_t h4[4] = { (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)SBP_ML_SBP16_MSB };
    uint16_t nh[4], W4[16];
    for (int i = 0; i < 16; i++) W4[i] = (uint16_t)SBP_ML_SBP16_ONE;
    sbp_sparse_draft_step_sbp16(&sd, 0, h4, W4, h4, nh, 4u, 4u, &beta);
    CHECK(sd.drafted == 1u, "sparse draft coupled nextx step");
    sbp_sparse_draft_free(&sd);

    uint16_t lg[4] = { 100u, 300u, 250u, 50u };
    sbp_argmax_margin_t mg = sbp_guardrail_margin_u16(lg, 4u);
    CHECK(mg.top1_idx == 1 && mg.margin == 50 && sbp_guardrail_accept_margin(&mg, 40) == 1, "guardrail margin");

    uint16_t fo[4];
    sbp_fused_add_rms_silu_sbp16(h4, h4, NULL, fo, 4u, (uint16_t)(SBP_ML_SBP16_MSB + 1u), &beta);
    sbp_fused_glu_sbp16(h4, h4, fo, 4u, &beta);
    CHECK(fo[0] != 0u, "fused norm/silu/glu");

    sbp_mtp_affine_t aff;
    sbp_mtp_affine_init(&aff);
    CHECK(sbp_mtp_affine_apply(&aff, 100) == 100 && sbp_mtp_accept_ratio_i32(7, 9, 95, 100, 10) == 1, "mtp affine + ratio");

    if (g_fail == 0) {
        printf("PASS: test_sbp_ext (all standalone SBP-ML extension headers passed)\n");
        return 0;
    }
    return 1;
}
