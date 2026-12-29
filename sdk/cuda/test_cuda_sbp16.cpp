/*
 * test_cuda_sbp16.cpp — Host verification for sdk/cuda/sbp16_polar16.cuh
 * Build & run:
 *   g++ -std=c++17 -O2 -Wall -Wextra -Werror -o /tmp/test_cuda_sbp16 sdk/cuda/test_cuda_sbp16.cpp
 *   /tmp/test_cuda_sbp16
 */
#include <cassert>
#include <cstdio>
#include "sbp16_polar16.cuh"

using namespace sbp::cuda;

int main() {
    /* 1. Two Readings & rebase */
    int32_t bo = 0;
    assert(sbp16_add(SBP16_HALF + 100u, SBP16_HALF + 200u, &bo) == SBP16_HALF + 300u && bo == 0);
    assert(sbp16_sub(SBP16_HALF + 300u, SBP16_HALF + 100u, &bo) == SBP16_HALF + 200u && bo == 0);
    assert(sbp16_mul(0xF000u, 0xF000u, &bo) == 0xE000u && bo == 1);
    uint16_t neg = static_cast<uint16_t>(0xFFFFu - (SBP16_ONE + 12u));
    assert(sbp16_mul(neg, SBP16_ONE + 8u) == static_cast<uint16_t>(0xFFFFu - (SBP16_ONE + 20u)));
    assert(sbp16_div(sbp16_mul(SBP16_ONE + 50u, SBP16_ONE + 20u), SBP16_ONE + 20u) == SBP16_ONE + 50u);

    /* 2. Exact log-domain halving sqrt */
    uint16_t sq = sbp16_mul(SBP16_ONE + 36u, SBP16_ONE + 36u);
    assert(sbp16_geo_sqrt(sq) == SBP16_ONE + 36u);
    assert(sbp16_geo_sqrt(SBP16_HALF - 1u) == SBP16_NAN);

    /* 3. 2D 5-point stencil cell update */
    constexpr int N = 32;
    uint16_t grid[N * N], out[N * N];
    for (int i = 0; i < N * N; ++i) grid[i] = SBP16_HALF;
    grid[16 * N + 16] = SBP16_HALF + 1024u;
    for (int r = 0; r < N; ++r)
        for (int c = 0; c < N; ++c)
            out[r * N + c] = sbp16_stencil5_cell(grid, N, N, r, c, 3, SBP16_HALF);
    assert(out[16 * N + 16] == SBP16_HALF + 512u);
    assert(out[16 * N + 17] == SBP16_HALF + 128u);

    /* 4. Polar16 (8:8) exact 4x90 deg = identity & zero rho drift */
    uint16_t p = polar16_pack(0xC8u, 0x15u);
    uint16_t p4 = polar16_turn(polar16_turn(polar16_turn(polar16_turn(p, 0x40u), 0x40u), 0x40u), 0x40u);
    assert(p4 == p);
    uint16_t pr = polar16_mul(p, polar16_pack(0xC0u, 0x20u));
    assert(polar16_rho(pr) == 0xC8u && polar16_theta(pr) == 0x35u);

    std::printf("test_cuda_sbp16: ALL 4 CUDA KERNEL HOST CHECKS PASSED (0 float, 0 LUT)\n");
    return 0;
}
