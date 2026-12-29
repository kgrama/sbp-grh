/*
 * sbp16_polar16.cuh — CUDA / Host C++17 SBP16 & Polar16 (8:8) Scientific Compute Kernels
 *
 * Grounded directly on:
 *   - engine/P07C_TTMetalTiles.v         (Two Readings, +/-Q rebase, 5-pt stencil, Polar16)
 *   - engine/P00F_TwoReadings.v          (H=0x8000, ONE=0xC000, Q=0x4000, TOP=0xFFFD)
 *   - engine/P00J_PolarMirrorCylinder.v  (packed Polar16 (8:8): rho[15:8], theta[7:0])
 *
 * ZERO float, ZERO double, ZERO lookup tables, ZERO libm.
 * Compiles with nvcc (CUDA GPU) OR g++/clang++ (host CPU verification).
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_CUDA_SBP16_POLAR16_CUH
#define SBP_CUDA_SBP16_POLAR16_CUH

#include <cstddef>
#include <cstdint>

#if defined(__CUDACC__)
#define SBP_HD __host__ __device__
#else
#define SBP_HD
#endif

namespace sbp::cuda {

static constexpr uint16_t SBP16_ZERO = 0x0000u;
static constexpr uint16_t SBP16_HALF = 0x8000u; /* sign mirror H */
static constexpr uint16_t SBP16_Q    = 0x4000u; /* constant rebase step Q */
static constexpr uint16_t SBP16_ONE  = 0xC000u; /* unit mirror ONE = 3Q */
static constexpr uint16_t SBP16_TOP  = 0xFFFDu; /* max finite code */
static constexpr uint16_t SBP16_NAN  = 0xFFFFu;

SBP_HD static inline uint16_t sbp16_lin_rebase(int32_t raw, int32_t* beta_out) {
    int32_t b = 0;
    while (raw > static_cast<int32_t>(SBP16_TOP)) { raw -= static_cast<int32_t>(SBP16_Q); b++; }
    while (raw < 2)                               { raw += static_cast<int32_t>(SBP16_Q); b--; }
    if (beta_out) *beta_out = b;
    return static_cast<uint16_t>(raw);
}

SBP_HD static inline uint16_t sbp16_add(uint16_t a, uint16_t b, int32_t* beta_out = nullptr) {
    return sbp16_lin_rebase(static_cast<int32_t>(a) + static_cast<int32_t>(b) - static_cast<int32_t>(SBP16_HALF), beta_out);
}

SBP_HD static inline uint16_t sbp16_sub(uint16_t a, uint16_t b, int32_t* beta_out = nullptr) {
    return sbp16_lin_rebase(static_cast<int32_t>(a) - static_cast<int32_t>(b) + static_cast<int32_t>(SBP16_HALF), beta_out);
}

SBP_HD static inline uint16_t sbp16_mul(uint16_t a, uint16_t b, int32_t* beta_out = nullptr) {
    if (a == SBP16_NAN || b == SBP16_NAN) return SBP16_NAN;
    if (a == SBP16_ZERO || b == SBP16_ZERO) return SBP16_ZERO;
    bool sa = (a < SBP16_HALF), sb = (b < SBP16_HALF);
    uint32_t ma = sa ? (0xFFFFu - a) : a;
    uint32_t mb = sb ? (0xFFFFu - b) : b;
    int32_t raw = static_cast<int32_t>(ma) + static_cast<int32_t>(mb) - static_cast<int32_t>(SBP16_ONE);
    int32_t bo = 0;
    while (raw > static_cast<int32_t>(SBP16_TOP))  { raw -= static_cast<int32_t>(SBP16_Q); bo++; }
    while (raw < static_cast<int32_t>(SBP16_HALF)) { raw += static_cast<int32_t>(SBP16_Q); bo--; }
    if (beta_out) *beta_out = bo;
    uint16_t mag = static_cast<uint16_t>(raw);
    return (sa ^ sb) ? static_cast<uint16_t>(0xFFFFu - mag) : mag;
}

SBP_HD static inline uint16_t sbp16_div(uint16_t a, uint16_t b, int32_t* beta_out = nullptr) {
    if (a == SBP16_NAN || b == SBP16_NAN || b == SBP16_ZERO) return SBP16_NAN;
    if (a == SBP16_ZERO) return SBP16_ZERO;
    bool sa = (a < SBP16_HALF), sb = (b < SBP16_HALF);
    uint32_t ma = sa ? (0xFFFFu - a) : a;
    uint32_t mb = sb ? (0xFFFFu - b) : b;
    int32_t raw = static_cast<int32_t>(ma) - static_cast<int32_t>(mb) + static_cast<int32_t>(SBP16_ONE);
    int32_t bo = 0;
    while (raw > static_cast<int32_t>(SBP16_TOP))  { raw -= static_cast<int32_t>(SBP16_Q); bo++; }
    while (raw < static_cast<int32_t>(SBP16_HALF)) { raw += static_cast<int32_t>(SBP16_Q); bo--; }
    if (beta_out) *beta_out = bo;
    uint16_t mag = static_cast<uint16_t>(raw);
    return (sa ^ sb) ? static_cast<uint16_t>(0xFFFFu - mag) : mag;
}

SBP_HD static inline uint16_t sbp16_geo_sqrt(uint16_t a) {
    if (a < SBP16_HALF || a > SBP16_TOP) return SBP16_NAN;
    return static_cast<uint16_t>(static_cast<int32_t>(SBP16_ONE) + ((static_cast<int32_t>(a) - static_cast<int32_t>(SBP16_ONE)) >> 1));
}

SBP_HD static inline uint16_t polar16_pack(uint8_t rho, uint8_t theta) {
    return static_cast<uint16_t>((static_cast<uint16_t>(rho) << 8) | theta);
}
SBP_HD static inline uint8_t polar16_rho(uint16_t w)   { return static_cast<uint8_t>(w >> 8); }
SBP_HD static inline uint8_t polar16_theta(uint16_t w) { return static_cast<uint8_t>(w & 0xFFu); }
SBP_HD static inline uint16_t polar16_turn(uint16_t w, uint8_t dt) {
    return polar16_pack(polar16_rho(w), static_cast<uint8_t>(polar16_theta(w) + dt));
}
SBP_HD static inline uint16_t polar16_mul(uint16_t a, uint16_t b) {
    int32_t r = static_cast<int32_t>(polar16_rho(a)) + static_cast<int32_t>(polar16_rho(b)) - 0xC0;
    if (r < 0x80) r = 0x80;
    if (r > 0xFD) r = 0xFD;
    return polar16_pack(static_cast<uint8_t>(r), static_cast<uint8_t>(polar16_theta(a) + polar16_theta(b)));
}

/* Host-callable 2D stencil step (identical to CUDA kernel body below) */
SBP_HD static inline uint16_t sbp16_stencil5_cell(const uint16_t* u, int rows, int cols,
                                                  int r, int c, int alpha_shift, uint16_t bc) {
    uint16_t uc = u[r * cols + c];
    uint16_t un = (r > 0)        ? u[(r - 1) * cols + c] : bc;
    uint16_t us = (r + 1 < rows) ? u[(r + 1) * cols + c] : bc;
    uint16_t uw = (c > 0)        ? u[r * cols + (c - 1)] : bc;
    uint16_t ue = (c + 1 < cols) ? u[r * cols + (c + 1)] : bc;
    int32_t dc = static_cast<int32_t>(uc) - static_cast<int32_t>(SBP16_HALF);
    int32_t dn = static_cast<int32_t>(un) - static_cast<int32_t>(SBP16_HALF);
    int32_t ds = static_cast<int32_t>(us) - static_cast<int32_t>(SBP16_HALF);
    int32_t dw = static_cast<int32_t>(uw) - static_cast<int32_t>(SBP16_HALF);
    int32_t de = static_cast<int32_t>(ue) - static_cast<int32_t>(SBP16_HALF);
    int32_t raw = static_cast<int32_t>(SBP16_HALF) + dc + (((dn + ds + dw + de) - (dc << 2)) >> alpha_shift);
    if (raw < 0) raw = 0;
    if (raw > 0xFFFF) raw = 0xFFFF;
    return static_cast<uint16_t>(raw);
}

#if defined(__CUDACC__)
/* CUDA GPU kernels (one thread per element / grid cell, zero float) */
__global__ void sbp16_add_kernel(const uint16_t* a, const uint16_t* b,
                                 uint16_t* out, int32_t* beta, std::size_t n) {
    std::size_t i = static_cast<std::size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < n) out[i] = sbp16_add(a[i], b[i], beta ? &beta[i] : nullptr);
}

__global__ void sbp16_mul_kernel(const uint16_t* a, const uint16_t* b,
                                 uint16_t* out, int32_t* beta, std::size_t n) {
    std::size_t i = static_cast<std::size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < n) out[i] = sbp16_mul(a[i], b[i], beta ? &beta[i] : nullptr);
}

__global__ void sbp16_geo_sqrt_kernel(const uint16_t* a, uint16_t* out, std::size_t n) {
    std::size_t i = static_cast<std::size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < n) out[i] = sbp16_geo_sqrt(a[i]);
}

__global__ void sbp16_stencil5_kernel(const uint16_t* u_in, uint16_t* u_out,
                                      int rows, int cols, int alpha_shift, uint16_t bc) {
    int c = static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
    int r = static_cast<int>(blockIdx.y * blockDim.y + threadIdx.y);
    if (r < rows && c < cols)
        u_out[r * cols + c] = sbp16_stencil5_cell(u_in, rows, cols, r, c, alpha_shift, bc);
}

__global__ void polar16_turn_kernel(const uint16_t* a, uint8_t dtheta,
                                    uint16_t* out, std::size_t n) {
    std::size_t i = static_cast<std::size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i < n) out[i] = polar16_turn(a[i], dtheta);
}
#endif

} // namespace sbp::cuda

#endif // SBP_CUDA_SBP16_POLAR16_CUH
