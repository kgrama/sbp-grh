/*
 * sbp_science.h — Direct core sdk/c/sbp.h operations for scientific simulations.
 *
 * ZERO manual Q8/Q10 fixed-point scaling, ZERO fake/no-op calls.
 * Every arithmetic operation delegates straight to unmodified sdk/c/sbp.h:
 *   - sbp_log_offset_add / sbp_log_offset_sub (P00F offset linear domain)
 *   - sbp_unit_mul / sbp_unit_div / sbp_unit_recip (log multiplicative domain)
 *   - sbp_polar_pack / sbp_polar_unpack / sbp_polar_mul (packed polar ring)
 *   - sbp_mirror_add / sbp_mirror_sub / sbp_mirror_reflect (domain-agnostic mirror line)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_SCIENCE_H
#define SBP_SCIENCE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "../c/sbp.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    sbp_format_t fmt;
    uint32_t     ops;
    uint32_t     rebases;
} sbp_sci_ctx_t;

static inline void sbp_sci_init(sbp_sci_ctx_t *ctx, sbp_preset_t preset, sbp_base_t base) {
    ctx->fmt = sbp_make_format(preset, base);
    ctx->ops = 0u;
    ctx->rebases = 0u;
}

/* ---- Linear (P00F offset) domain: direct sdk/c/sbp.h calls ---- */

static inline uint64_t sbp_sci_add(sbp_sci_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_add(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t sbp_sci_sub(sbp_sci_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* ---- Geometric (log unit-offset) domain: direct sdk/c/sbp.h calls ---- */

static inline uint64_t sbp_sci_mul(sbp_sci_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_mul(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t sbp_sci_div(sbp_sci_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_div(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t sbp_sci_recip(sbp_sci_ctx_t *ctx, uint64_t a) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_recip(&ctx->fmt, a);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

/* ---- Domain-agnostic mirror line ops: direct sdk/c/sbp.h calls ---- */

static inline uint64_t sbp_sci_mirror_add(const sbp_sci_ctx_t *ctx, uint64_t M, uint64_t a, uint64_t b) {
    return sbp_mirror_add(&ctx->fmt, M, a, b);
}

static inline uint64_t sbp_sci_mirror_sub(const sbp_sci_ctx_t *ctx, uint64_t M, uint64_t a, uint64_t b) {
    return sbp_mirror_sub(&ctx->fmt, M, a, b);
}

static inline uint64_t sbp_sci_mirror_reflect(const sbp_sci_ctx_t *ctx, uint64_t M, uint64_t a) {
    return sbp_mirror_reflect(&ctx->fmt, M, a);
}

/* ---- Polar (rho, theta) ring ops: direct sdk/c/sbp.h calls ---- */

static inline uint64_t sbp_sci_polar_mul(
    sbp_sci_ctx_t *ctx, uint8_t wr, uint8_t wt, uint64_t a, uint64_t b) {
    ctx->ops++;
    return sbp_polar_mul(wr, wt, a, b);
}

static inline uint64_t sbp_sci_polar_div(
    sbp_sci_ctx_t *ctx, uint8_t wr, uint8_t wt, uint64_t a, uint64_t b) {
    ctx->ops++;
    return sbp_polar_div(wr, wt, a, b);
}

static inline uint64_t sbp_sci_polar_rot90(uint8_t wr, uint8_t wt, uint64_t a) {
    return sbp_polar_rot90(wr, wt, a);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_SCIENCE_H */
