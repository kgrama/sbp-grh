// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// test_sbp_domains.c — verifies every theorem in P00G_ReadingDomains.v against sbp_domains.h.

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#include "sbp_domains.h"

static int near_rel(double a, double b, double tol) {
    double d = fabs(a - b);
    double s = fmax(1.0, fmax(fabs(a), fabs(b)));
    return d <= tol * s;
}

int main(void) {
    sbp_format_t f32 = sbp_make_format(SBP_32, SBP_BASE_E);
    const double Q = (double)f32.rdx;
    const double lnB = f32.base.ln_base;
    const int64_t N = 65536;

    /* 1. General native_ops across all 4 domains */
    sbp_domain_ctx_t c_int = sbp_domain_from_format(&f32, SBP_DOM_INT, N);
    sbp_domain_ctx_t c_log = sbp_domain_from_format(&f32, SBP_DOM_LOG, N);
    sbp_domain_ctx_t c_lin = sbp_domain_from_format(&f32, SBP_DOM_LIN, N);
    sbp_domain_ctx_t c_ang = sbp_domain_from_format(&f32, SBP_DOM_ANG, N);

    /* INT domain */
    assert(sbp_dom_rpos(&c_int, 0) == 0.0);
    assert(sbp_dom_rpos(&c_int, sbp_dom_line_add(0, 17, -5)) == 12.0);
    assert(sbp_dom_rpos(&c_int, sbp_dom_line_sub(0, 17, -5)) == 22.0);
    assert(sbp_dom_rpos(&c_int, sbp_dom_line_reflect(0, 17)) == -17.0);
    assert(sbp_dom_rpos(&c_int, sbp_dom_line_scale(0, 4, 7)) == 28.0);

    /* LOG domain (mirror = one) */
    int64_t p1 = c_log.mirror + 5000000;
    int64_t p2 = c_log.mirror - 2000000;
    assert(near_rel(sbp_dom_rpos(&c_log, c_log.mirror), 1.0, 1e-15));
    assert(near_rel(sbp_dom_rpos(&c_log, sbp_dom_line_add(c_log.mirror, p1, p2)),
                    sbp_dom_rpos(&c_log, p1) * sbp_dom_rpos(&c_log, p2), 1e-12));
    assert(near_rel(sbp_dom_rpos(&c_log, sbp_dom_line_sub(c_log.mirror, p1, p2)),
                    sbp_dom_rpos(&c_log, p1) / sbp_dom_rpos(&c_log, p2), 1e-12));
    assert(near_rel(sbp_dom_rpos(&c_log, sbp_dom_line_reflect(c_log.mirror, p1)),
                    1.0 / sbp_dom_rpos(&c_log, p1), 1e-12));
    assert(near_rel(sbp_dom_rpos(&c_log, sbp_dom_line_scale(c_log.mirror, 3, p1)),
                    pow(sbp_dom_rpos(&c_log, p1), 3.0), 1e-12));

    /* LIN domain (mirror = msb) */
    int64_t l1 = c_lin.mirror + 1234567;
    int64_t l2 = c_lin.mirror - 765432;
    assert(sbp_dom_rpos(&c_lin, c_lin.mirror) == 0.0);
    assert(near_rel(sbp_dom_rpos(&c_lin, sbp_dom_line_add(c_lin.mirror, l1, l2)),
                    sbp_dom_rpos(&c_lin, l1) + sbp_dom_rpos(&c_lin, l2), 1e-12));
    assert(near_rel(sbp_dom_rpos(&c_lin, sbp_dom_line_sub(c_lin.mirror, l1, l2)),
                    sbp_dom_rpos(&c_lin, l1) - sbp_dom_rpos(&c_lin, l2), 1e-12));
    assert(near_rel(sbp_dom_rpos(&c_lin, sbp_dom_line_reflect(c_lin.mirror, l1)),
                    -sbp_dom_rpos(&c_lin, l1), 1e-12));
    assert(near_rel(sbp_dom_rpos(&c_lin, sbp_dom_line_scale(c_lin.mirror, 5, l1)),
                    5.0 * sbp_dom_rpos(&c_lin, l1), 1e-12));

    /* ANG domain (mod N) */
    assert(sbp_dom_rpos(&c_ang, 0) == 0.0);
    assert(sbp_dom_line_add_mod(0, N, 50000, 30000) == 14464);
    assert(sbp_dom_line_sub_mod(0, N, 1000, 2000) == 64536);
    assert(sbp_dom_line_reflect_mod(0, N, 1000) == 64536);

    /* drives_in_domain */
    int64_t ds[4] = { 100, -25, 300, 50 };
    int64_t sum = sbp_dom_line_sum(ds, 4);
    assert(sum == 425);
    assert(near_rel(sbp_rd_lin(Q, lnB, sum),
                    sbp_rd_lin(Q, lnB, 100) + sbp_rd_lin(Q, lnB, -25) +
                    sbp_rd_lin(Q, lnB, 300) + sbp_rd_lin(Q, lnB, 50), 1e-12));
    assert(near_rel(sbp_rd_log(Q, lnB, sum),
                    sbp_rd_log(Q, lnB, 100) * sbp_rd_log(Q, lnB, -25) *
                    sbp_rd_log(Q, lnB, 300) * sbp_rd_log(Q, lnB, 50), 1e-12));

    /* 4. integral_switches_domains */
    sbp_domain_switch_t sw = sbp_dom_integral_switch(Q, lnB, N, 65500, 50);
    assert(sw.p_int == 65550);
    assert(near_rel(sw.v_log, sbp_rd_log(Q, lnB, 65500) * pow(sbp_rd_log(Q, lnB, 1), 50.0), 1e-12));
    assert(near_rel(sw.v_lin, sbp_rd_lin(Q, lnB, 65500) + 50.0 * sbp_rd_lin(Q, lnB, 1), 1e-12));
    assert(sw.v_ang == sbp_dom_line_add_mod(0, N, sbp_rd_ang_mod(N, 65500), sbp_rd_ang_mod(N, 50)));

    /* 5. Cross-domain defects & bounds */
    int64_t x = 1000, y = -700;
    double u = sbp_rd_log(Q, lnB, x) - 1.0;
    double v = sbp_rd_log(Q, lnB, y) - 1.0;
    assert(near_rel(sbp_cross_log_sum_defect(Q, lnB, x, y), u * v, 1e-10));
    assert(near_rel(sbp_cross_log_diff_defect(Q, lnB, x, y), -(v * (u - v)) / (1.0 + v), 1e-10));

    double eps = sbp_dom_eps(Q, lnB);
    assert(fabs(sbp_cross_log_sum_defect(Q, lnB, 1, 1)) <= eps * 1.01);

    sbp_ang_sum_t as = sbp_cross_ang_sum_defect_mod(N, 50000, 30000);
    assert(as.result == 14464 && as.wrap == N);
    sbp_ang_sum_t as2 = sbp_cross_ang_sum_defect_mod(N, 1000, 2000);
    assert(as2.result == 3000 && as2.wrap == 0);

    /* 6. Log x Polar vector-scalar and vector-vector */
    sbp_dom_vec_t v1 = { 4000000, 12345 };
    sbp_dom_vec_t v2 = { -1500000, 58000 };
    sbp_dom_cart_t c1 = sbp_dom_vec_to_cart(Q, lnB, N, v1);
    sbp_dom_cart_t c2 = sbp_dom_vec_to_cart(Q, lnB, N, v2);
    sbp_dom_cart_t cs = sbp_dom_vec_to_cart(Q, lnB, N, sbp_dom_scalar_vec(2000000, v1));
    double sc = sbp_rd_log(Q, lnB, 2000000);
    assert(near_rel(cs.x, sc * c1.x, 1e-12));
    assert(near_rel(cs.y, sc * c1.y, 1e-12));

    sbp_dom_cart_t cm = sbp_dom_vec_to_cart(Q, lnB, N, sbp_dom_vec_mul(N, v1, v2));
    assert(near_rel(cm.x, c1.x * c2.x - c1.y * c2.y, 1e-12));
    assert(near_rel(cm.y, c1.x * c2.y + c1.y * c2.x, 1e-12));

    /* 7. Displacement shift_l/shift_r + P85d gap-doubling (matching sbp_reading_domains.v) */
    const int64_t M = c_log.mirror;
    int64_t p_sl = sbp_dom_line_shift_l(M, p1, 3);
    assert(near_rel(sbp_dom_rpos(&c_log, p_sl),
                    pow(sbp_dom_rpos(&c_log, p1), 8.0), 1e-11));
    assert(sbp_dom_line_shift_r(M, p_sl, 3) == p1);
    assert(sbp_dom_line_shift_r(M, M + 7, 1) == M + 4);
    assert(sbp_dom_line_shift_r(M, M - 7, 1) == M - 4);

    /* Cross-domain defect shrinks by ~4^k under shift_r */
    double d0 = fabs(sbp_cross_log_sum_defect(Q, lnB, 2000, -1400));
    double d2 = fabs(sbp_cross_log_sum_defect(Q, lnB, 2000 >> 2, -1400 >> 2));
    assert(d2 < d0 / 10.0);

    /* P85d gap-doubling identity: exact match to log(1 - e^-psi) */
    double psi = 0.05;
    double ref_l1m = log(-expm1(-psi));
    double gd_l1m = sbp_dom_gap_double_diff_log1mexp(psi, 4);
    assert(near_rel(gd_l1m, ref_l1m, 1e-12));

    /* 8. P88_UnaryWordBounds.v Section 6 sign-mirror mode-map conversion */
    const unsigned L8 = 8;
    const int64_t stride = (int64_t)1 << L8;
    const int64_t MP = (int64_t)f32.msb;
    assert(sbp_p88_sign_to_log_pos(MP, L8, sbp_p88_log_to_sign_pos(MP, L8, MP + 173)) == MP + 173);
    int64_t pw = MP + 12345;
    int64_t prt = sbp_p88_sign_to_log_pos(MP, L8, sbp_p88_log_to_sign_pos(MP, L8, pw));
    assert(pw - prt >= 0 && pw - prt <= 1);
    int64_t psum = sbp_p88_index_add(MP, L8, MP + 5 * stride, MP + 7 * stride);
    assert(psum - MP == 12 * (stride - 1));
    assert(sbp_p88_sign_to_log_pos(MP, L8, psum) == MP + 12 * stride - 1);

    /* 9. AVX2 (or scalar fallback) 8-lane batch kernels vs scalar reference */
    const size_t LEN = 19; /* covers 2 full 8-lane vectors + 3-lane scalar tail */
    uint32_t va[19], vb[19], vo[19];
    uint32_t M32 = (uint32_t)f32.msb;
    for (size_t i = 0; i < LEN; i++) {
        int32_t da = (int32_t)((i * 1973u) % 50000u) - 25000;
        int32_t db = (int32_t)((i * 3191u) % 50000u) - 25000;
        va[i] = M32 + (uint32_t)da;
        vb[i] = M32 + (uint32_t)db;
    }
    sbp32_dom_line_add_n(M32, va, vb, vo, LEN);
    for (size_t i = 0; i < LEN; i++) assert(vo[i] == va[i] + vb[i] - M32);
    sbp32_dom_line_sub_n(M32, va, vb, vo, LEN);
    for (size_t i = 0; i < LEN; i++) assert(vo[i] == va[i] - vb[i] + M32);
    sbp32_dom_line_reflect_n(M32, va, vo, LEN);
    for (size_t i = 0; i < LEN; i++) assert(vo[i] == (M32 + M32) - va[i]);
    sbp32_dom_ang_add_n(0xFFFFu, va, vb, vo, LEN);
    for (size_t i = 0; i < LEN; i++) assert(vo[i] == ((va[i] + vb[i]) & 0xFFFFu));
    sbp32_dom_ang_sub_n(0xFFFFu, va, vb, vo, LEN);
    for (size_t i = 0; i < LEN; i++) assert(vo[i] == ((va[i] - vb[i]) & 0xFFFFu));
    sbp32_dom_p88_to_lin_n(M32, L8, va, vo, LEN);
    for (size_t i = 0; i < LEN; i++)
        assert(vo[i] == (uint32_t)sbp_p88_log_to_sign_pos((int64_t)M32, L8, (int64_t)va[i]));
    sbp32_dom_p88_to_log_n(M32, L8, va, vo, LEN);
    for (size_t i = 0; i < LEN; i++)
        assert(vo[i] == (uint32_t)sbp_p88_sign_to_log_pos((int64_t)M32, L8, (int64_t)va[i]));
    sbp32_dom_line_shift_l_n(M32, 3u, va, vo, LEN);
    for (size_t i = 0; i < LEN; i++)
        assert(vo[i] == (uint32_t)sbp_dom_line_shift_l((int64_t)M32, (int64_t)va[i], 3u));
    sbp32_dom_line_shift_r_n(M32, 1u, va, vo, LEN);
    for (size_t i = 0; i < LEN; i++)
        assert(vo[i] == (uint32_t)sbp_dom_line_shift_r((int64_t)M32, (int64_t)va[i], 1u));

    /* 10. Overflow-rebasing Polar (rho, theta) mul/div */
    sbp_format_t f16 = sbp_make_format(SBP_16, SBP_BASE_E);
    uint64_t za = sbp_polar_pack(16, 16, f16.largest_pos - 10, 50000);
    uint64_t zb = sbp_polar_pack(16, 16, f16.largest_pos - 20, 30000);
    sbp_polar_rebase_t pr = sbp_polar_mul_rebase(&f16, 16, za, zb);
    assert(pr.rebased && pr.scale_factor == 2);
    sbp_polar_t up = sbp_polar_unpack(16, 16, pr.packed);
    assert(up.theta == 14464);
    double ex_p = sbp_to_double(&f16, f16.largest_pos - 10, f16.base.ln_base) *
                  sbp_to_double(&f16, f16.largest_pos - 20, f16.base.ln_base);
    double got_p = sbp_to_double(&pr.fmt, up.rho, pr.base.ln_base);
    assert(near_rel(got_p, ex_p, 1e-3));

    printf("P00G ReadingDomains + P88 + shift_l/r + SIMD + Polar rebase: all tests PASSED\n");
    return 0;
}
