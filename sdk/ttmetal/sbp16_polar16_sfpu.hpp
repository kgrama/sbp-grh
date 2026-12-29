/*
 * sbp16_polar16_sfpu.hpp — Tenstorrent TT-Metalium (Wormhole / Blackhole)
 * SBP16 & Polar16 (8:8) tile-level (32x32 = 1024 elem) scientific compute kernels.
 *
 * Grounded directly on:
 *   - engine/P00F_TwoReadings.v          (sign mirror H=0x8000, unit mirror ONE=0xC000)
 *   - engine/P00J_PolarMirrorCylinder.v  (packed Polar16 (8:8): rho[15:8], theta[7:0])
 *   - riscv/sbp_rtl/sbp_systolic_pe.v    (5-pt PDE stencil, constant-step +/-Q rebase)
 *
 * ZERO float, ZERO double, ZERO lookup tables, ZERO libm.
 * Compiles cleanly both as standalone C++17 host reference AND as the kernel
 * body inside a TT-Metalium TRISC compute kernel (cb_wait_front / cb_push_back).
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_TTMETAL_SBP16_POLAR16_HPP
#define SBP_TTMETAL_SBP16_POLAR16_HPP

#include <cstdint>
#include <cstddef>

namespace sbp::ttmetal {

static constexpr std::size_t TILE_H    = 32;
static constexpr std::size_t TILE_W    = 32;
static constexpr std::size_t TILE_ELEM = TILE_H * TILE_W; /* 1,024 elements/tile */

/* SBP16 unsigned word constants (P00F_TwoReadings.v) */
static constexpr uint16_t SBP16_ZERO    = 0x0000u;
static constexpr uint16_t SBP16_NEG_INF = 0x0001u;
static constexpr uint16_t SBP16_HALF    = 0x8000u; /* sign mirror H */
static constexpr uint16_t SBP16_Q       = 0x4000u; /* constant rebase step Q */
static constexpr uint16_t SBP16_ONE     = 0xC000u; /* multiplicative mirror ONE = 3Q */
static constexpr uint16_t SBP16_TOP     = 0xFFFDu; /* max finite code */
static constexpr uint16_t SBP16_POS_INF = 0xFFFEu;
static constexpr uint16_t SBP16_NAN     = 0xFFFFu;

static inline uint16_t lin_clamp_rebase(int32_t raw, int32_t* beta) {
    while (raw > static_cast<int32_t>(SBP16_TOP)) {
        raw -= static_cast<int32_t>(SBP16_Q);
        if (beta) (*beta)++;
    }
    while (raw < 2) {
        raw += static_cast<int32_t>(SBP16_Q);
        if (beta) (*beta)--;
    }
    return static_cast<uint16_t>(raw);
}

/* ========================================================================= */
/* 1. SBP16 ELEMENTWISE TILE OPS (Two Readings on One Unsigned Word)         */
/* ========================================================================= */

static inline uint16_t sbp16_add(uint16_t a, uint16_t b, int32_t* beta = nullptr) {
    int32_t raw = static_cast<int32_t>(a) + static_cast<int32_t>(b) - static_cast<int32_t>(SBP16_HALF);
    return lin_clamp_rebase(raw, beta);
}

static inline uint16_t sbp16_sub(uint16_t a, uint16_t b, int32_t* beta = nullptr) {
    int32_t raw = static_cast<int32_t>(a) - static_cast<int32_t>(b) + static_cast<int32_t>(SBP16_HALF);
    return lin_clamp_rebase(raw, beta);
}

static inline uint16_t sbp16_mul(uint16_t a, uint16_t b, int32_t* beta = nullptr) {
    if (a == SBP16_NAN || b == SBP16_NAN) return SBP16_NAN;
    if (a == SBP16_ZERO || b == SBP16_ZERO) return SBP16_ZERO;
    bool sa = (a < SBP16_HALF);
    bool sb = (b < SBP16_HALF);
    uint32_t ma = sa ? (0xFFFFu - a) : a;
    uint32_t mb = sb ? (0xFFFFu - b) : b;
    int32_t raw = static_cast<int32_t>(ma) + static_cast<int32_t>(mb) - static_cast<int32_t>(SBP16_ONE);
    while (raw > static_cast<int32_t>(SBP16_TOP)) {
        raw -= static_cast<int32_t>(SBP16_Q);
        if (beta) (*beta)++;
    }
    while (raw < static_cast<int32_t>(SBP16_HALF)) {
        raw += static_cast<int32_t>(SBP16_Q);
        if (beta) (*beta)--;
    }
    uint16_t mag = static_cast<uint16_t>(raw);
    return (sa ^ sb) ? static_cast<uint16_t>(0xFFFFu - mag) : mag;
}

static inline uint16_t sbp16_div(uint16_t a, uint16_t b, int32_t* beta = nullptr) {
    if (a == SBP16_NAN || b == SBP16_NAN || b == SBP16_ZERO) return SBP16_NAN;
    if (a == SBP16_ZERO) return SBP16_ZERO;
    bool sa = (a < SBP16_HALF);
    bool sb = (b < SBP16_HALF);
    uint32_t ma = sa ? (0xFFFFu - a) : a;
    uint32_t mb = sb ? (0xFFFFu - b) : b;
    int32_t raw = static_cast<int32_t>(ma) - static_cast<int32_t>(mb) + static_cast<int32_t>(SBP16_ONE);
    while (raw > static_cast<int32_t>(SBP16_TOP)) {
        raw -= static_cast<int32_t>(SBP16_Q);
        if (beta) (*beta)++;
    }
    while (raw < static_cast<int32_t>(SBP16_HALF)) {
        raw += static_cast<int32_t>(SBP16_Q);
        if (beta) (*beta)--;
    }
    uint16_t mag = static_cast<uint16_t>(raw);
    return (sa ^ sb) ? static_cast<uint16_t>(0xFFFFu - mag) : mag;
}

/* Exact log-domain halving square root around ONE (zero sqrt() instruction) */
static inline uint16_t sbp16_geo_sqrt(uint16_t a) {
    if (a < SBP16_HALF || a > SBP16_TOP) return SBP16_NAN;
    int32_t d = static_cast<int32_t>(a) - static_cast<int32_t>(SBP16_ONE);
    return static_cast<uint16_t>(static_cast<int32_t>(SBP16_ONE) + (d >> 1));
}

static inline void sbp16_tile_add(const uint16_t* a, const uint16_t* b, uint16_t* out, int32_t* beta = nullptr) {
    for (std::size_t i = 0; i < TILE_ELEM; ++i) out[i] = sbp16_add(a[i], b[i], beta);
}

static inline void sbp16_tile_mul(const uint16_t* a, const uint16_t* b, uint16_t* out, int32_t* beta = nullptr) {
    for (std::size_t i = 0; i < TILE_ELEM; ++i) out[i] = sbp16_mul(a[i], b[i], beta);
}

static inline void sbp16_tile_div(const uint16_t* a, const uint16_t* b, uint16_t* out, int32_t* beta = nullptr) {
    for (std::size_t i = 0; i < TILE_ELEM; ++i) out[i] = sbp16_div(a[i], b[i], beta);
}

static inline void sbp16_tile_geo_sqrt(const uint16_t* a, uint16_t* out) {
    for (std::size_t i = 0; i < TILE_ELEM; ++i) out[i] = sbp16_geo_sqrt(a[i]);
}

/* ========================================================================= */
/* 2. 2D 5-POINT PDE STENCIL ON ONE 32x32 TENSIX TILE (NO RELAXERS)          */
/*    Matches riscv/sbp_rtl/sbp_systolic_pe.v Mode 1 exactly.                */
/* ========================================================================= */
static inline void sbp16_tile_stencil5(const uint16_t* u_in, uint16_t* u_out,
                                       int alpha_shift = 3,
                                       uint16_t bc = SBP16_HALF) {
    for (std::size_t r = 0; r < TILE_H; ++r) {
        for (std::size_t c = 0; c < TILE_W; ++c) {
            uint16_t uc = u_in[r * TILE_W + c];
            uint16_t un = (r > 0)          ? u_in[(r - 1) * TILE_W + c] : bc;
            uint16_t us = (r + 1 < TILE_H) ? u_in[(r + 1) * TILE_W + c] : bc;
            uint16_t uw = (c > 0)          ? u_in[r * TILE_W + (c - 1)] : bc;
            uint16_t ue = (c + 1 < TILE_W) ? u_in[r * TILE_W + (c + 1)] : bc;
            int32_t dc = static_cast<int32_t>(uc) - static_cast<int32_t>(SBP16_HALF);
            int32_t dn = static_cast<int32_t>(un) - static_cast<int32_t>(SBP16_HALF);
            int32_t ds = static_cast<int32_t>(us) - static_cast<int32_t>(SBP16_HALF);
            int32_t dw = static_cast<int32_t>(uw) - static_cast<int32_t>(SBP16_HALF);
            int32_t de = static_cast<int32_t>(ue) - static_cast<int32_t>(SBP16_HALF);
            int32_t lap5 = (dn + ds + dw + de) - (dc << 2);
            int32_t raw  = static_cast<int32_t>(SBP16_HALF) + dc + (lap5 >> alpha_shift);
            if (raw < 0) raw = 0;
            if (raw > 0xFFFF) raw = 0xFFFF;
            u_out[r * TILE_W + c] = static_cast<uint16_t>(raw);
        }
    }
}

/* ========================================================================= */
/* 3. POLAR16 (8:8) PACKED TILE OPS (rho[15:8] x theta[7:0])                 */
/*    Zero trig tables, zero branch cut, exact quarter-turn (+0x40).         */
/* ========================================================================= */
static inline uint16_t polar16_pack(uint8_t rho, uint8_t theta) {
    return static_cast<uint16_t>((static_cast<uint16_t>(rho) << 8) | theta);
}

static inline uint8_t polar16_rho(uint16_t w)   { return static_cast<uint8_t>(w >> 8); }
static inline uint8_t polar16_theta(uint16_t w) { return static_cast<uint8_t>(w & 0xFFu); }

static inline uint16_t polar16_turn(uint16_t w, uint8_t dtheta) {
    return polar16_pack(polar16_rho(w), static_cast<uint8_t>(polar16_theta(w) + dtheta));
}

static inline uint16_t polar16_rot90(uint16_t w) { return polar16_turn(w, 0x40u); }
static inline uint16_t polar16_conj(uint16_t w)  { return polar16_pack(polar16_rho(w), static_cast<uint8_t>(~polar16_theta(w))); }

static inline uint16_t polar16_mul(uint16_t a, uint16_t b) {
    int32_t r = static_cast<int32_t>(polar16_rho(a)) + static_cast<int32_t>(polar16_rho(b)) - 0xC0;
    if (r < 0x80) r = 0x80;
    if (r > 0xFD) r = 0xFD;
    uint8_t t = static_cast<uint8_t>(polar16_theta(a) + polar16_theta(b));
    return polar16_pack(static_cast<uint8_t>(r), t);
}

static inline void polar16_tile_turn(const uint16_t* a, uint8_t dtheta, uint16_t* out) {
    for (std::size_t i = 0; i < TILE_ELEM; ++i) out[i] = polar16_turn(a[i], dtheta);
}

static inline void polar16_tile_mul(const uint16_t* a, const uint16_t* b, uint16_t* out) {
    for (std::size_t i = 0; i < TILE_ELEM; ++i) out[i] = polar16_mul(a[i], b[i]);
}

/*
 * TT-Metalium TRISC compute kernel skeleton (enable with -D__TT_METAL__ inside tt-metal):
 *
 *   #ifdef __TT_METAL__
 *   #include "compute_kernel_api/common.h"
 *   namespace NAMESPACE {
 *   void MAIN {
 *       uint32_t num_tiles = get_arg_val<uint32_t>(0);
 *       for (uint32_t t = 0; t < num_tiles; ++t) {
 *           cb_wait_front(tt::CBIndex::c_0, 1);
 *           cb_wait_front(tt::CBIndex::c_1, 1);
 *           cb_reserve_back(tt::CBIndex::c_16, 1);
 *           // Map L1 tile pointers (uint16_t*, 2 KB each) -> sbp16_tile_* / polar16_tile_*
 *           // (or lower inner loop to SFPU vInt lanes in dst register).
 *           cb_push_back(tt::CBIndex::c_16, 1);
 *           cb_pop_front(tt::CBIndex::c_0, 1);
 *           cb_pop_front(tt::CBIndex::c_1, 1);
 *       }
 *   }
 *   } // namespace NAMESPACE
 *   #endif
 */

} // namespace sbp::ttmetal

#endif // SBP_TTMETAL_SBP16_POLAR16_HPP
