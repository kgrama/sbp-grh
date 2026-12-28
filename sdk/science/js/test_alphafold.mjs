import assert from "node:assert/strict";
import * as af from "./alphafold_cylinder.js";

const c = af.intercept(0xC100, 0, af.p16Pack(140, 40), af.p16Pack(130, -60), af.p16Pack(128, 128), [0x8010, 0x8020, 0x8018, 0x8008]);
const r = af.rotate(10, -5, 0, c);
const b = af.rebaseCyl(0xC080, 0x8004, r);
assert.deepEqual([b.afw_dist_sbp16, b.afw_beta, b.afw_phi_p16, b.afw_psi_p16, b.afw_omega_p16, af.wordHistSum(b.afw_hist_sbp16)],
                 [0xC180, 0, 0x8C32, 0x82BF, 0x8080, 0x8040]);
const hx = (v) => "0x" + v.toString(16).toUpperCase().padStart(4, "0");
console.log(`PASS: JS ES module SBP16+Polar16 (dist=${hx(b.afw_dist_sbp16)} beta=${b.afw_beta} phi=${hx(b.afw_phi_p16)} psi=${hx(b.afw_psi_p16)} om=${hx(b.afw_omega_p16)} hsum=${hx(af.wordHistSum(b.afw_hist_sbp16))})`);
