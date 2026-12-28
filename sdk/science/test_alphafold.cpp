#include <cassert>
#include <cstdio>
#include "alphafold_cylinder.hpp"

int main() {
    using namespace sbp::science;
    uint16_t hist[4] = { 0x8010u, 0x8020u, 0x8018u, 0x8008u };
    auto c = intercept(0xC100u, 0, p16_pack(140, 40), p16_pack(130, -60), p16_pack(128, 128), hist, 4);
    auto r = rotate(10, -5, 0, c);
    auto b = rebase(0xC080u, 0x8004u, r);
    assert(b.afw_dist_sbp16 == 0xC180u && b.afw_beta == 0);
    assert(b.afw_phi_p16 == 0x8C32u && b.afw_psi_p16 == 0x82BFu && b.afw_omega_p16 == 0x8080u);
    assert(hist_sum(b.afw_hist_sbp16, b.afw_hist_len) == 0x8040u);
    std::printf("PASS: C++17 SBP16+Polar16 (dist=0x%04X beta=%d phi=0x%04X psi=0x%04X om=0x%04X hsum=0x%04X)\n",
                b.afw_dist_sbp16, b.afw_beta, b.afw_phi_p16, b.afw_psi_p16, b.afw_omega_p16,
                hist_sum(b.afw_hist_sbp16, b.afw_hist_len));
    return 0;
}
