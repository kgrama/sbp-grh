/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_INTERNAL_H
#define SBP_INTERNAL_H

#include "sbp.h"

static inline uint64_t sbp_u64_mask_(uint8_t bits) {
    return bits >= 64 ? UINT64_MAX : (((uint64_t)1ULL << bits) - 1ULL);
}

static inline uint64_t sbp_clamp_pos_rail_bounded_(const sbp_format_t *fmt, sbp_i128 target,
                                                   uint64_t below_sent, uint64_t above_sent) {
    if (target < (sbp_i128)fmt->smallest_pos) return below_sent;
    if (target > (sbp_i128)fmt->largest_pos) return above_sent;
    return (uint64_t)target;
}

#endif /* SBP_INTERNAL_H */
