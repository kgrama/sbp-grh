/*
 * test_alphafold_alphaseq.mjs — Demo & Verification Suite:
 * Combined AlphaFold (Polar16 backbone cylinder) x AlphaSeq (SBP16 log K_D binding matrix)
 *
 * Strictly pure integer arithmetic (zero float, zero Math.log, zero Math.exp).
 * Grounded directly on:
 *   - engine/P00Y_AlphaFoldCylinder.v  (via sdk/science/js/alphafold_cylinder.js)
 *   - engine/P07F_AlphaSeqCylinder.v   (K_D = k_off/k_on, control calibration, joint score)
 *
 * Run:
 *   node sdk/science/test_alphafold_alphaseq.mjs
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import assert from "node:assert/strict";
import {
  msb, one, mirrorGap,
  sadd, madd, msub, geoRec,
} from "../js/two_readings.js";
import * as af from "./js/alphafold_cylinder.js";

/* --- SBP16 format (I=4, L=12) via real sdk/js/two_readings.js --- */
const I = 4, L = 12;
const MSB = msb(I, L);
const ONE = one(I, L);
const GAP = mirrorGap(I, L);

/* --- AlphaSeq Cylinder ops composed purely from Two Readings SDK --- */
const as_kd    = (k_off, k_on)         => msub(I, L, k_off, k_on);
const as_ka    = (k_on, k_off)         => msub(I, L, k_on, k_off);
const as_cal   = (sample, ctrl)        => msub(I, L, sample, ctrl);
const as_joint = (contact_off, kd_geo) => sadd(I, L, contact_off, kd_geo - GAP);

/* --- Test 1: AlphaFold Polar16 backbone 4x90 turn preserves radius (0-LSB drift) --- */
const c0 = af.intercept(
  ONE + 120, 0,
  af.p16Pack(140, 0x15),
  af.p16Pack(135, 0x42),
  af.p16Pack(128, 0x80),
  [MSB + 10, MSB + 25]
);
const r1 = af.rotate(0x40, 0x40, 0x40, c0);
const r2 = af.rotate(0x40, 0x40, 0x40, r1);
const r3 = af.rotate(0x40, 0x40, 0x40, r2);
const r4 = af.rotate(0x40, 0x40, 0x40, r3);
assert.equal(af.p16Rho(r4.afw_phi_p16), af.p16Rho(c0.afw_phi_p16), "phi rho 0-LSB drift");
assert.equal(af.p16Theta(r4.afw_phi_p16), af.p16Theta(c0.afw_phi_p16), "phi theta 4x90 identity");
assert.equal(af.p16Rho(r4.afw_psi_p16), af.p16Rho(c0.afw_psi_p16), "psi rho 0-LSB drift");
assert.equal(af.p16Theta(r4.afw_psi_p16), af.p16Theta(c0.afw_psi_p16), "psi theta 4x90 identity");
console.log("PASS [1/5] AlphaFold Polar16 backbone (real alphafold_cylinder.js): 4x90 deg = exact identity (0-LSB drift)");

/* --- Test 2: AlphaSeq K_D * K_A = ONE (exact thermodynamic inverse) --- */
const k_off_t = ONE - 140;
const k_on_t  = ONE + 95;
const kd_t = as_kd(k_off_t, k_on_t);
const ka_t = as_ka(k_on_t, k_off_t);
assert.equal(madd(I, L, kd_t, ka_t), ONE, "K_D * K_A must equal ONE exactly");
assert.equal(as_kd(ONE + 77, ONE + 77), ONE, "Equal rates must give K_D = ONE");
console.log(`PASS [2/5] AlphaSeq thermodynamics: K_D=0x${kd_t.toString(16)} * K_A=0x${ka_t.toString(16)} === ONE (0x${ONE.toString(16)})`);

/* --- Test 3: Internal yeast-control cancellation across library --- */
const binderA = ONE - 210; // tightest
const binderB = ONE - 40;  // medium
const ctrl_run1 = ONE + 120;
const ctrl_run2 = ONE + 480; // drifted replicate!
assert.equal(
  as_cal(binderA, ctrl_run1) - as_cal(binderB, ctrl_run1),
  binderA - binderB,
  "Shared control must cancel identically (run 1)"
);
assert.equal(
  as_cal(binderA, ctrl_run2) - as_cal(binderB, ctrl_run2),
  binderA - binderB,
  "Shared control must cancel identically even when replicate drifts (run 2)"
);
assert.ok(as_cal(binderA, ctrl_run2) < as_cal(binderB, ctrl_run2), "Calibration preserves ranking");
console.log("PASS [3/5] AlphaSeq control calibration: shared bias cancels identically across replicates");

/* --- Test 4: Combined AlphaFold (fold contacts) x AlphaSeq (log K_D) ranking --- */
// Higher contact_off = better 3D fold match; LOWER kd_geo = tighter stickiness (so use -d_kd for affinity reward).
const candidates = [
  { name: "VHH-01 (tight + well-folded)", contacts: 34, k_off: ONE - 240, k_on: ONE + 110 },
  { name: "VHH-02 (weak + well-folded)",  contacts: 33, k_off: ONE + 180, k_on: ONE - 20  },
  { name: "VHH-03 (tight + misfolded)",   contacts: 9,  k_off: ONE - 220, k_on: ONE + 90  },
  { name: "VHH-04 (med + well-folded)",   contacts: 30, k_off: ONE - 60,  k_on: ONE + 40  },
  { name: "VHH-05 (escape mutant)",       contacts: 12, k_off: ONE + 260, k_on: ONE - 90  },
];

const scored = candidates.map((c) => {
  const kd = as_kd(c.k_off, c.k_on);
  // Mirror-safe contact offset around MSB
  const contact_off = MSB + c.contacts * 16;
  // Convert kd_geo -> affinity reward via exact reflection around ONE (tighter = higher)
  const aff_geo = geoRec(I, L, kd);
  const joint = as_joint(contact_off, aff_geo);
  return { ...c, kd, joint_disp: joint - MSB };
}).sort((a, b) => b.joint_disp - a.joint_disp);

assert.equal(scored[0].name, "VHH-01 (tight + well-folded)", "Best fold + tightest K_D must rank #1");
assert.equal(scored[scored.length - 1].name, "VHH-05 (escape mutant)", "Escape mutant must rank last");
assert.equal(as_joint(MSB + 42, ONE), MSB + 42, "Neutral K_D = ONE must leave contact score unchanged (0 +Q drift)");

console.log("PASS [4/5] Combined AlphaFold x AlphaSeq ranking (0 +Q mirror-mix drift):");
for (const [i, s] of scored.entries()) {
  console.log(`  #${i + 1} ${s.name.padEnd(30)} contacts=${String(s.contacts).padStart(2)}  K_D=0x${s.kd.toString(16).toUpperCase()}  joint=${s.joint_disp}`);
}

/* --- Test 5: Point mutation / escape variant detection --- */
const wildType = scored.find((s) => s.name.startsWith("VHH-01"));
const mutant   = scored.find((s) => s.name.startsWith("VHH-05"));
assert.ok(mutant.kd > wildType.kd, "Escape mutant must have strictly weaker (larger) K_D");
assert.ok(mutant.joint_disp < wildType.joint_disp, "Escape mutant must drop in joint Fold+Bind score");
console.log(`PASS [5/5] Escape-variant drop detected: delta_K_D=+${mutant.kd - wildType.kd}  delta_joint=${mutant.joint_disp - wildType.joint_disp}`);
console.log("\nALL 5 ALPHAFOLD x ALPHASEQ DEMO TESTS PASSED (0 float, 0 Math.log, 0 Math.exp)");
