#include <assert.h>
#include <stdio.h>
#include "alphafold_cylinder.h"

int main(void) {
    uint16_t hist[4] = { 0x8010u, 0x8020u, 0x8018u, 0x8008u };
    af_word_cyl_t c = af_word_cyl_intercept(0xC100u, 0,
        af_p16_pack(140, 40), af_p16_pack(130, -60), af_p16_pack(128, 128), hist, 4u);
    af_word_cyl_t r = af_word_cyl_rotate(10, -5, 0, c);
    af_word_cyl_t b = af_word_cyl_rebase(0xC080u, 0x8004u, r);
    assert(b.afw_dist_sbp16 == 0xC180u && b.afw_beta == 0);
    assert(b.afw_phi_p16 == 0x8C32u && b.afw_psi_p16 == 0x82BFu && b.afw_omega_p16 == 0x8080u);
    assert(af_word_hist_sum(b.afw_hist_sbp16, b.afw_hist_len) == 0x8040u);
    printf("PASS: C11 SBP16+Polar16 (dist=0x%04X beta=%d phi=0x%04X psi=0x%04X om=0x%04X hsum=0x%04X)\n",
           b.afw_dist_sbp16, b.afw_beta, b.afw_phi_p16, b.afw_psi_p16, b.afw_omega_p16,
           af_word_hist_sum(b.afw_hist_sbp16, b.afw_hist_len));
    return 0;
}
