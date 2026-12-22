/*
 * SBP 4/8/16/32-bit Pure-Integer WebAssembly SDK — Internal Helpers & Prototypes
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_WASM_INTERNAL_H
#define SBP_WASM_INTERNAL_H

#include <stdint.h>

#define SBP_EXPORT(name) __attribute__((export_name(name)))

typedef struct {
    uint32_t width;
    uint32_t idx_bits;
    uint32_t lin_bits;
    uint32_t rdx;
    uint32_t mask;
    uint32_t msb;
    uint32_t one;
    uint32_t neg_one;
    uint32_t largest_pos;
    uint32_t pos_inf;
    uint32_t nan;
} sbp_fmt_t;

static inline sbp_fmt_t fmt_of(uint32_t preset) {
    static const uint8_t W[4] = { 4u, 8u, 16u, 32u };
    static const uint8_t I[4] = { 2u, 3u,  5u,  9u };
    static const uint8_t L[4] = { 2u, 5u, 11u, 23u };
    uint32_t idx = preset & 3u;
    uint32_t w = W[idx], ib = I[idx], lb = L[idx];
    uint32_t rdx = 1u << lb;
    uint32_t half = 1u << (ib - 1u);
    uint32_t quarter = 1u << (ib - 2u);
    uint32_t mask = (w >= 32u) ? 0xFFFFFFFFu : ((1u << w) - 1u);
    uint32_t msb = 1u << (w - 1u);
    uint32_t one = (half + quarter) * rdx;
    sbp_fmt_t f;
    f.width = w;
    f.idx_bits = ib;
    f.lin_bits = lb;
    f.rdx = rdx;
    f.mask = mask;
    f.msb = msb;
    f.one = one;
    f.neg_one = mask - one;
    f.largest_pos = mask - 2u;
    f.pos_inf = mask - 1u;
    f.nan = mask;
    return f;
}

static inline uint32_t mask_bits(uint32_t bits) {
    if (bits == 0u) return 0u;
    return bits >= 32u ? 0xFFFFFFFFu : ((1u << bits) - 1u);
}

static inline uint64_t pack_res(uint32_t sf, uint32_t word) {
    return ((uint64_t)sf << 32) | (uint64_t)word;
}

static inline uint32_t abs_i32(int32_t x) {
    return x < 0 ? (uint32_t)(-(x + 1)) + 1u : (uint32_t)x;
}

static inline uint32_t ceil_div_u32(uint32_t num, uint32_t den) {
    if (num == 0u) return 0u;
    return 1u + (num - 1u) / den;
}

static inline uint32_t round_half_away_u32(uint32_t num, uint32_t den) {
    uint32_t q = num / den;
    uint32_t r = num % den;
    if (r >= den - r) q += 1u;
    return q;
}

/* Exact arithmetic floor shift matching Rocq Z.shiftr (toward -infinity). */
static inline int32_t floor_shr_i32(int32_t v, int32_t sh) {
    if (sh == 0) return v;
    if (sh < 0) return (int32_t)((uint32_t)v << (uint32_t)(-sh));
    if (sh >= 32) return v < 0 ? -1 : 0;
    if (v >= 0) return (int32_t)((uint32_t)v >> (uint32_t)sh);
    return (int32_t)(~((~(uint32_t)v) >> (uint32_t)sh));
}

static inline uint32_t neg_word(sbp_fmt_t f, uint32_t w) {
    uint32_t c = w & f.mask;
    if (c == 0u || c == f.nan) return c;
    return f.mask - c;
}

static inline uint32_t clamp_pos_rail(sbp_fmt_t f, int64_t target, uint32_t res_neg, uint32_t under_sat, uint32_t over_sat) {
    uint32_t pos_out;
    if (target < (int64_t)f.msb) {
        pos_out = under_sat;
    } else if (target > (int64_t)f.largest_pos) {
        pos_out = over_sat;
    } else {
        pos_out = (uint32_t)target;
    }
    return res_neg ? neg_word(f, pos_out) : pos_out;
}

/* Cross-TU prototypes shared between sbp_wasm.c and sbp_wasm_layer1.c */
uint32_t sbp_classify(uint32_t preset, uint32_t w);
uint32_t sbp_wline_add(uint32_t bits, uint32_t m, uint32_t a, uint32_t b);
uint32_t sbp_wline_sub(uint32_t bits, uint32_t m, uint32_t a, uint32_t b);
uint32_t sbp_wline_reflect(uint32_t bits, uint32_t m, uint32_t a);
uint32_t sbp_polar_mul(uint32_t wr, uint32_t wt, uint32_t w1, uint32_t w2);

#endif /* SBP_WASM_INTERNAL_H */
