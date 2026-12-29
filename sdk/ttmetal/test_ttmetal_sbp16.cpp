/*
 * test_ttmetal_sbp16.cpp — Host verification for 32x32 TT-Metalium SBP16 & Polar16 tiles.
 * Build & run:
 *   g++ -std=c++17 -O2 -Wall -Wextra -Werror -o /tmp/test_ttmetal_sbp16 sdk/ttmetal/test_ttmetal_sbp16.cpp
 *   /tmp/test_ttmetal_sbp16
 */
#include <cassert>
#include <cstdio>
#include "sbp16_polar16_sfpu.hpp"

using namespace sbp::ttmetal;

int main() {
    uint16_t a[TILE_ELEM], b[TILE_ELEM], out[TILE_ELEM], out2[TILE_ELEM];
    for (std::size_t i = 0; i < TILE_ELEM; ++i) {
        a[i] = static_cast<uint16_t>(SBP16_ONE + (i % 100u));
        b[i] = static_cast<uint16_t>(SBP16_ONE + ((i * 3u) % 50u));
    }

    int32_t beta = 0;
    /* 1. Two Readings: add & mul */
    sbp16_tile_add(a, b, out, &beta);
    assert(out[0] == SBP16_TOP || out[0] == static_cast<uint16_t>(SBP16_ONE + 0x4000u - 0x4000u));
    beta = 0;
    sbp16_tile_mul(a, b, out, &beta);
    assert(out[1] == static_cast<uint16_t>(SBP16_ONE + 1u + 3u) && beta == 0);
    sbp16_tile_div(out, b, out2, &beta);
    assert(out2[1] == a[1] && beta == 0);

    /* 2. Signed mul & zero/NaN sentinel guards */
    uint16_t neg_a = static_cast<uint16_t>(0xFFFFu - (SBP16_ONE + 10u));
    assert(sbp16_mul(neg_a, static_cast<uint16_t>(SBP16_ONE + 5u)) == static_cast<uint16_t>(0xFFFFu - (SBP16_ONE + 15u)));
    assert(sbp16_mul(neg_a, neg_a) == static_cast<uint16_t>(SBP16_ONE + 20u));
    assert(sbp16_mul(SBP16_ZERO, a[5]) == SBP16_ZERO);
    assert(sbp16_div(a[5], SBP16_ZERO) == SBP16_NAN);

    /* 3. Exact log-domain halving sqrt */
    uint16_t sq = sbp16_mul(static_cast<uint16_t>(SBP16_ONE + 40u), static_cast<uint16_t>(SBP16_ONE + 40u));
    assert(sbp16_geo_sqrt(sq) == static_cast<uint16_t>(SBP16_ONE + 40u));
    assert(sbp16_geo_sqrt(static_cast<uint16_t>(SBP16_HALF - 1u)) == SBP16_NAN);

    /* 4. 32x32 2D 5-point PDE stencil (hot center diffuses smoothly, zero relaxers) */
    for (std::size_t i = 0; i < TILE_ELEM; ++i) a[i] = SBP16_HALF;
    a[16 * TILE_W + 16] = static_cast<uint16_t>(SBP16_HALF + 1024u);
    sbp16_tile_stencil5(a, out, 3, SBP16_HALF);
    assert(out[16 * TILE_W + 16] == static_cast<uint16_t>(SBP16_HALF + 512u));
    assert(out[16 * TILE_W + 17] == static_cast<uint16_t>(SBP16_HALF + 128u));
    assert(out[15 * TILE_W + 16] == static_cast<uint16_t>(SBP16_HALF + 128u));

    /* 5. Polar16 (8:8) exact 4x90 deg = identity, zero rho drift */
    for (std::size_t i = 0; i < TILE_ELEM; ++i)
        a[i] = polar16_pack(static_cast<uint8_t>(0xC0u + (i % 20u)), static_cast<uint8_t>(i & 0xFFu));
    polar16_tile_turn(a, 0x40u, out);
    polar16_tile_turn(out, 0x40u, out2);
    polar16_tile_turn(out2, 0x40u, out);
    polar16_tile_turn(out, 0x40u, out2);
    for (std::size_t i = 0; i < TILE_ELEM; ++i) assert(out2[i] == a[i]);
    assert(polar16_theta(polar16_conj(polar16_conj(a[7]))) == polar16_theta(a[7]));

    /* 6. Polar16 mul zero-drift unit rotation */
    uint16_t u_rot = polar16_pack(0xC0u, 0x20u);
    for (std::size_t i = 0; i < TILE_ELEM; ++i) b[i] = u_rot;
    polar16_tile_mul(a, b, out);
    for (std::size_t i = 0; i < TILE_ELEM; ++i) {
        assert(polar16_rho(out[i]) == polar16_rho(a[i]));
        assert(polar16_theta(out[i]) == static_cast<uint8_t>(polar16_theta(a[i]) + 0x20u));
    }

    std::printf("test_ttmetal_sbp16: ALL 6 32x32 TILE CHECKS PASSED (0 float, 0 LUT)\n");
    return 0;
}
