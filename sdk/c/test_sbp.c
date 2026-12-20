/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include "sbp.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    sbp_base_t base = SBP_BASE_E;
    const uint64_t expected_one[7] = {
        0xCULL, 0x30ULL, 0xC0ULL, 0xC000ULL,
        0xC0000000ULL, 0xC00000000000ULL, 0xC000000000000000ULL
    };

    for (int i = 0; i < 7; i++) {
        sbp_format_t f = sbp_make_format((sbp_preset_t)i, base);
        assert(f.one == expected_one[i]);
        assert(sbp_neg(&f, f.zero) == f.zero);
        assert(sbp_neg(&f, f.nan) == f.nan);
        assert(sbp_neg(&f, f.one) == f.neg_one);
        assert(sbp_neg(&f, f.neg_one) == f.one);
        assert(sbp_classify(&f, f.one) == SBP_CLS_FINITE_POS);
        assert(sbp_classify(&f, f.neg_one) == SBP_CLS_FINITE_NEG);

        uint64_t a = sbp_pack_word(&f, f.half + f.quarter, 1);
        uint64_t b = sbp_pack_word(&f, f.half + f.quarter, 2);
        uint64_t prod = sbp_unit_mul(&f, a, b);
        assert(sbp_unit_div(&f, prod, b) == a);
        assert(sbp_unit_recip(&f, sbp_unit_recip(&f, a)) == a);

        uint64_t sum = sbp_log_offset_add(&f, a, b);
        assert(sbp_log_offset_sub(&f, sum, b) == a);
        assert(sbp_log_offset_neg(&f, sbp_log_offset_neg(&f, a)) == a);
    }

    assert(sbp_line_add(192, 195, 200) == 203);
    assert(sbp_line_sub(192, 203, 200) == 195);
    assert(sbp_line_reflect(192, 200) == 184);
    assert(sbp_line_scale(192, 3, 195) == 201);
    assert(sbp_gray_decode(sbp_gray_encode(0x123456789ABCDEF0ULL)) == 0x123456789ABCDEF0ULL);
    assert(sbp_gray_decode(sbp_gray_line_add(192, sbp_gray_encode(195), sbp_gray_encode(200))) == 203);

    uint64_t p1 = sbp_polar_pack(8, 8, 130, 40);
    uint64_t p2 = sbp_polar_pack(8, 8, 132, 25);
    uint64_t pm = sbp_polar_mul(8, 8, p1, p2);
    assert(sbp_polar_div(8, 8, pm, p2) == p1);
    sbp_polar_t pu = sbp_polar_unpack(8, 8, pm);
    assert(pu.rho == 134 && pu.theta == 65);
    assert(sbp_polar_conj(8, 8, sbp_polar_conj(8, 8, p1)) == p1);
    assert(sbp_polar_recip(8, 8, sbp_polar_recip(8, 8, p1)) == p1);

    uint64_t rc = sbp_rcyl_pack(8, 8, 8, 0xAB, 0xCD, 0xEF);
    sbp_rcyl_t rcu = sbp_rcyl_unpack(8, 8, 8, rc);
    assert(rcu.rho == 0xAB && rcu.theta == 0xCD && rcu.beta == 0xEF);

    assert(sbp_qleg(7, 2) == 1);
    assert(sbp_qleg(7, 3) == -1);
    assert(sbp_qleg(7, 14) == 0);
    sbp_kuttaka_t kg = sbp_kuttaka_gcd(252, 105);
    assert(kg.gcd == 21 && 252 * kg.x + 105 * kg.y == 21);
    assert(sbp_divisor_conv_qleg(7, 9) == 1);
    assert(sbp_von_mangoldt_base(27) == 3);
    assert(sbp_von_mangoldt_base(12) == 1);
    assert(sbp_radical(72) == 6);
    assert(sbp_lattice_covolume2(3, 1, 2, 5) == 13);
    int64_t inv = 0;
    assert(sbp_mod_inverse(3, 11, &inv) && inv == 4);
    assert(sbp_eisenstein_norm(3, 2) == 7);

    int64_t w[4] = {1, 2, 3, 4};
    sbp_fwht_inplace(w, 4);
    assert(w[0] == 10 && w[1] == -2 && w[2] == -4 && w[3] == 0);

    int64_t drives[4] = {1, 2, 3, 4};
    assert(sbp_rebase_integral(100, drives, 4) == 110);
    assert(sbp_elliptic_discriminant(-1, 0) == 64);
    sbp_frob_t fr = sbp_shtuka_frob_char(7, 2, 3, 1, 5);
    assert(fr.trace == 0 && fr.det == 0);
    sbp_tensor2_t ts = sbp_tensor2x2_invariants(5, 2, 3);
    assert(ts.trace == 8 && ts.det == 11 && ts.trace_free_diag_diff == 2 && ts.off_diag == 2);
    int64_t hc[2] = {1, 2}, hx[2] = {3, 4};
    assert(sbp_halfspace_defect(hc, hx, 2, 10) == 1);

    printf("C11 SDK: all unit tests PASSED\n");
    return 0;
}
