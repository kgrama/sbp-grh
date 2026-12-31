/*
 * test_polar4_rebase.c — Exhaustive verification for Polar4 (2:2) <-> Dual SBP4 Coordinate Split
 * Mirrors every theorem of engine/P09AG_Polar4Rebase.v.
 *
 * Compile & run:
 *   gcc -std=c11 -O2 -march=native -Wall -Wextra -Werror -o /tmp/test_polar4_rebase sdk/ml/test_polar4_rebase.c && /tmp/test_polar4_rebase
 */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "sbp4_block.h"

int main(void) {
    /* 1. Block size stays exactly 18 bytes (4.50 bpe) */
    assert(sizeof(sbp4_blk32_t) == 18u);
    printf("PASS [1/6] sizeof(sbp4_blk32_t) == 18 bytes (4.50 bpe preserved)\n");

    /* 2. Lossless coordinate split & round-trip over ALL 16 Polar4 words (incl. rho=0) */
    for (uint8_t r = 0u; r < 4u; ++r) {
        for (uint8_t t = 0u; t < 4u; ++t) {
            uint8_t w = polar4_pack(r, t);
            sbp4_coords_t c = polar4_split_to_sbp4_coords(w);
            assert(c.rho_sbp4 >= SBP4_MSB && c.rho_sbp4 <= SBP4_TOP);
            assert(c.theta_sbp4 >= SBP4_MSB && c.theta_sbp4 <= SBP4_TOP);
            if (r == POLAR4_R_MID) assert(c.rho_sbp4 == SBP4_ONE);
            assert(sbp4_coords_to_polar4(c.rho_sbp4, c.theta_sbp4) == w);
        }
    }
    printf("PASS [2/6] All 16 Polar4 words: finite-pos [8..13], R_MID->ONE(12), 100%% lossless\n");

    /* 3. Radial log-mul / log-div homomorphism on rho_sbp4 around SBP4_ONE */
    for (uint8_t r1 = 0u; r1 < 4u; ++r1) {
        for (uint8_t r2 = 0u; r2 < 4u; ++r2) {
            sbp4_coords_t c1 = polar4_split_to_sbp4_coords(polar4_pack(r1, 0u));
            sbp4_coords_t c2 = polar4_split_to_sbp4_coords(polar4_pack(r2, 0u));
            int32_t mul_sbp4 = (int32_t)c1.rho_sbp4 + (int32_t)c2.rho_sbp4 - (int32_t)SBP4_ONE;
            int32_t mul_p4   = (int32_t)SBP4_ONE + (((int32_t)r1 + (int32_t)r2 - (int32_t)POLAR4_R_MID) - (int32_t)POLAR4_R_MID);
            assert(mul_sbp4 == mul_p4);
            int32_t div_sbp4 = (int32_t)c1.rho_sbp4 - (int32_t)c2.rho_sbp4 + (int32_t)SBP4_ONE;
            int32_t div_p4   = (int32_t)SBP4_ONE + (((int32_t)r1 - (int32_t)r2 + (int32_t)POLAR4_R_MID) - (int32_t)POLAR4_R_MID);
            assert(div_sbp4 == div_p4);
        }
    }
    printf("PASS [3/6] Radial log mul/div matches SBP4 line_add/line_sub around ONE=12\n");

    /* 4. Wrap-free phase turns preserve rho_sbp4 and shift theta_sbp4 mod 4 */
    for (uint8_t r = 0u; r < 4u; ++r) {
        for (uint8_t t = 0u; t < 4u; ++t) {
            uint8_t w = polar4_pack(r, t);
            sbp4_coords_t c = polar4_split_to_sbp4_coords(w);
            for (uint8_t dth = 0u; dth < 4u; ++dth) {
                sbp4_coords_t ct = polar4_split_to_sbp4_coords(polar4_turn(w, dth));
                assert(ct.rho_sbp4 == c.rho_sbp4);
                assert(ct.theta_sbp4 == (uint8_t)(SBP4_MSB + (((c.theta_sbp4 - SBP4_MSB) + dth) & 3u)));
            }
        }
    }
    printf("PASS [4/6] Wrap-free phase turns commute with coordinate split\n");

    /* 5. Exact radial rebase (new_rho + 4*carry == old_rho + drho) for drho in [-16, 16] */
    for (uint8_t r = 0u; r < 4u; ++r) {
        for (uint8_t t = 0u; t < 4u; ++t) {
            uint8_t w = polar4_pack(r, t);
            for (int32_t drho = -16; drho <= 16; ++drho) {
                polar4_rebase_res_t res = polar4_rebase_rho(w, drho);
                assert(res.word < 16u);
                assert((int32_t)polar4_rho(res.word) + 4 * res.carry == (int32_t)r + drho);
                assert(polar4_theta(res.word) == t);
            }
        }
    }
    printf("PASS [5/6] Radial rebase exact over all (r, t, drho in [-16, 16])\n");

    /* 6. Block-level 1x Polar4 blk32 <-> 2x SBP4 blk32 (rho + theta) + header shift */
    sbp4_blk32_t pblk, rho_blk, theta_blk, pblk_back;
    pblk.s = p07l_hdr_pack(5u, 100u);
    for (uint32_t i = 0u; i < SBP4_QK; ++i) {
        sbp4_set(&pblk, i, polar4_pack((uint8_t)(i & 3u), (uint8_t)((i * 3u) & 3u)));
    }
    polar4_blk_split_to_sbp4_coords(&pblk, &rho_blk, &theta_blk);
    assert(rho_blk.s == pblk.s && theta_blk.s == pblk.s);
    sbp4_coords_blks_to_polar4(&rho_blk, &theta_blk, &pblk_back);
    assert(memcmp(&pblk, &pblk_back, sizeof(pblk)) == 0);

    int16_t hdr_shifted = p07l_hdr_shift_s(pblk.s, 42);
    assert(p07l_hdr_base_id(hdr_shifted) == 5u && p07l_hdr_s_off(hdr_shifted) == 142u);
    printf("PASS [6/6] Block-level 1x Polar4 blk32 <-> 2x SBP4 blk32 (incl. rho=0) exact\n");
    return 0;
}
