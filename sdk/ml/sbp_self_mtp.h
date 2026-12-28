/*
 * sbp_self_mtp.h — Standalone 8-slot Self-MTP draft & verify state machine
 * Extracted from PTLF (logllama/ggml/src/ptlf/ptlf_graph.h tg_lmhead logic)
 * with zero external dependencies, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_SELF_MTP_H
#define SBP_SELF_MTP_H

#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SBP_SELF_MTP_SLOTS 8

typedef struct {
    int32_t active_slot;
    int32_t count;
    int32_t draft_top1[SBP_SELF_MTP_SLOTS];
    int32_t tok_buf[SBP_SELF_MTP_SLOTS];
    int32_t pos_buf[SBP_SELF_MTP_SLOTS];
    int32_t rollback_pos;
} sbp_self_mtp_t;

static inline void sbp_self_mtp_init(sbp_self_mtp_t *m) {
    memset(m, 0, sizeof(*m));
    m->rollback_pos = -1;
}

static inline int32_t sbp_self_mtp_next_count(int32_t is_draft_phase, int32_t slot) {
    return is_draft_phase ? (slot + 1) : 0;
}

static inline int32_t sbp_self_mtp_rollback_pos(int32_t base_pos, int32_t n_acc) {
    return base_pos + n_acc + 1;
}

/* Record one self-MTP draft token prediction for the active slot */
static inline void sbp_self_mtp_draft(sbp_self_mtp_t *m, int32_t slot,
                                      int32_t pos, int32_t fed_tok, int32_t draft_top1) {
    if (slot < 0 || slot >= SBP_SELF_MTP_SLOTS) return;
    m->active_slot      = slot;
    m->pos_buf[slot]    = pos;
    m->tok_buf[slot]    = fed_tok;
    m->draft_top1[slot] = draft_top1;
    m->count            = sbp_self_mtp_next_count(1, slot);
}

/* Verify up to 7 drafted transitions against exact target top-1 predictions.
   Returns accepted prefix length n_acc in [0, 7] and sets m->rollback_pos if n_acc < 7. */
static inline int32_t sbp_self_mtp_verify(sbp_self_mtp_t *m, const int32_t target_top1[SBP_SELF_MTP_SLOTS]) {
    int32_t n_acc = 0;
    for (int32_t s = 0; s < SBP_SELF_MTP_SLOTS - 1; s++) {
        int32_t fed = m->tok_buf[s + 1];
        int32_t drf = m->draft_top1[s];
        int32_t ok  = (fed == drf) ? (fed == target_top1[s]) : (drf == target_top1[s]);
        if (ok) n_acc++;
        else break;
    }
    if (n_acc < SBP_SELF_MTP_SLOTS - 1) {
        m->rollback_pos = sbp_self_mtp_rollback_pos(m->pos_buf[0], n_acc);
    } else {
        m->rollback_pos = -1;
    }
    m->count = sbp_self_mtp_next_count(1, m->active_slot);
    return n_acc;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_SELF_MTP_H */
