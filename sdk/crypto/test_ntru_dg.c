/*
 * test_ntru_dg.c — Host verification of Coq-extracted sdk/crypto/sbp_ntru_dg.h
 * Build & run:
 *   gcc -O2 -Wall -Wextra -Werror -o /tmp/test_ntru_dg sdk/crypto/test_ntru_dg.c
 *   /tmp/test_ntru_dg
 */
#include <assert.h>
#include <stdio.h>
#include "sbp_ntru_dg.h"

int main(void) {
    /* 1. Concrete NTRU trapdoor: f*G - g*F = q = 12289
     *    Pick f = 3, g = 2, G = 4097, F = 1 -> 3*4097 - 2*1 = 12291 - 2 = 12289 */
    const int64_t q = 12289, f = 3, g = 2, F = 1, G = 4097;
    assert(sbp_ntru_det(f, g, F, G) == q);

    /* 2. Exact Falcon sign-verify identity across multiple (c, k0, k1) */
    for (int64_t c = -5; c <= 5; ++c) {
        for (int64_t k0 = -3; k0 <= 3; ++k0) {
            for (int64_t k1 = -2; k1 <= 2; ++k1) {
                int64_t s1 = sbp_ntru_s1(g, G, c, k0, k1);
                int64_t s2 = sbp_ntru_s2(f, F, k0, k1);
                assert(s1 * f + s2 * g == c * f - k1 * q);
                int64_t nsq = sbp_ntru_norm_sq(s1, s2);
                assert(nsq >= 0);
                assert(sbp_ntru_verifies(q, f, g, nsq, c, s1, s2) == 1);
                assert(sbp_ntru_verifies(q, f, g, nsq - 1, c, s1, s2) == 0);
                assert(sbp_ntru_norm_sq(-s1, -s2) == nsq);
            }
        }
    }

    /* 3. Log-domain discrete Gaussian identities (zero exp(), zero float) */
    assert(sbp_dg_log_w(7, 7) == 0);
    assert(sbp_dg_log_w(10, 7) == sbp_dg_log_w(4, 7)); /* mirror symmetry */
    assert(sbp_dg_log_w(11, 7) < sbp_dg_log_w(10, 7)); /* strict tail decay */
    assert(sbp_dg_log_w(10 + 5, 7 + 5) == sbp_dg_log_w(10, 7)); /* shift invariant */
    assert(sbp_dg_log_w(9, 5) - sbp_dg_log_w(12, 5) == (12 - 9) * (9 + 12 - 10));
    assert(sbp_dg_log_w2(9, 3, 5, 6) == -sbp_ntru_norm_sq(4, -3));

    printf("test_ntru_dg: ALL COQ-EXTRACTED NTRU & DISCRETE GAUSSIAN CHECKS PASSED\n");
    return 0;
}
