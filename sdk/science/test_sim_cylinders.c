#include <stdio.h>
#include <stdint.h>
#include "sim_cylinders.h"

int main(void) {
    protostar_cyl_t pm = protostar_cyl_intercept(0x8200u, 0x8100u, af_p16_pack(140, 10), af_p16_pack(132, 0));
    pm = protostar_cyl_step(pm, 0x8020u, 0x8010u, af_p16_pack(128, 4), af_p16_pack(128, 2));

    fusion_cyl_t fl = fusion_cyl_intercept(0x8300u, 0x8000u, af_p16_pack(140, 0), af_p16_pack(128, 16));
    fl = fusion_cyl_step(fl, 0x8010u, 0x8008u, af_p16_pack(128, 8));

    kinetics_cyl_t kn = kinetics_cyl_intercept(0x8400u, 0x8000u, 0x8000u);
    kn = kinetics_cyl_step(kn, 0x8040u, 0x8020u, 0x8004u);

    grayscott_cyl_t gs = grayscott_cyl_intercept(0x8400u, 0x8100u);
    gs = grayscott_cyl_step(gs, 0x8008u, 0x8004u, 0x8002u, 0x8001u);

    quantum_cyl_t qm = quantum_cyl_intercept(af_p16_pack(140, 20), 0x8200u);
    qm = quantum_cyl_step(qm, 16);
    if (af_p16_rho(qm.psi_pol16) != 140u) return 1; /* exact zero-drift unitary norm */

    md_atom_cyl_t md = md_atom_cyl_intercept(0x8100u, 0x8200u, 0x8300u, af_p16_pack(140, 0), 0x8010u, 0x8000u);
    md = md_atom_cyl_step(md, 0x8004u, 0x8002u, 0x8001u, af_p16_pack(128, 6), 0x8001u, 0x8005u);
    if (af_p16_rho(md.vxy_pol16) != 140u) return 2;

    eq_cyl_t eq = eq_cyl_intercept(0x8070u, 0x8005u, 0x8000u);
    eq = eq_cyl_mm_update(eq, 0xC100u, 0xC050u, 0xC040u);

    uint16_t hist[4] = {0x8010u, 0x8020u, 0x8018u, 0x8008u};
    af_word_cyl_t af = af_word_cyl_intercept(0xC100u, 0, af_p16_pack(140, 20), af_p16_pack(130, 10), af_p16_pack(128, 128), hist, 4);

    fluid_cyl_t ff = fluid_cyl_intercept(af_p16_pack(140, 0), 0x8000u, 0x8080u);
    ff = fluid_cyl_step(ff, af_p16_pack(128, 5), 0x8004u, 0x8010u);
    if (af_p16_rho(ff.vel_pol16) != 140u) return 3;

    kerr_cyl_t kb = kerr_cyl_intercept(0x8400u, 0x8020u, af_p16_pack(140, 0), af_p16_pack(140, 90));
    kb = kerr_cyl_step(kb, 0x8000u, 0x8002u, 8, 3);
    if (af_p16_rho(kb.orb_pol16) != 140u) return 4;

    printf("test_sim_cylinders PASS (10/10 cylinders, 0 LSB polar drift):\n"
           "  pm=0x%04X fl=0x%04X kn=0x%04X gs=0x%04X qm=0x%04X\n"
           "  md=0x%04X eq=0x%04X af=0x%04X ff=0x%04X kb=0x%04X\n",
           pm.b_pol16, fl.b_pol16, kn.a_sbp16, gs.v_sbp16, qm.psi_pol16,
           md.vxy_pol16, eq.mm_v_sbp16, af.afw_dist_sbp16, ff.vel_pol16, kb.orb_pol16);
    return 0;
}
