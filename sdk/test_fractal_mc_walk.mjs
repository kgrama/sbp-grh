#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * SBP8 (8-bit, base 2^8 matching FP16's normal dynamic range) vs IEEE FP16
 * Fractal Monte Carlo Walk Suite — ZERO BigInt for SBP width < 32!
 *
 * - All SBP4 / SBP8 / SBP16 arithmetic, walks, and ground-truth displacement
 *   rulers run strictly on plain 32-bit JS integers (no BigInt, no IEEE floats).
 * - The BigInt reference API is invoked ONLY in Section 0 (parity check) to
 *   prove bit-for-bit identity against the generic arbitrary-width SDK.
 * - IEEE FP16 (quantizeF16) exists strictly at the comparator boundary.
 */
import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import * as sbp from "./js/sbp.js";
import { quantizeF16 } from "./test_sbp_vs_bf16_f16.mjs";
import {
  makeRngU32,
  fpComplexMul,
  renderAsciiTable,
  isCliMain,
  createAssertionCounter,
} from "./test_helpers.mjs";

// Self-similar multi-scale step offset in SBP8 ULPs (plain integer):
//   75%: small  ±(1..3) ULPs
//   20%: medium ±8 ULPs
//    5%: Lévy   ±24 ULPs
function sampleFractalStepOffset(rng) {
  const u = rng() % 100;
  const neg = (rng() & 1) === 1;
  let mag;
  if (u < 75) mag = 1 + (rng() % 3);
  else if (u < 95) mag = 8;
  else mag = 24;
  return neg ? -mag : mag;
}

function verifyU32BigIntParity(tracker) {
  for (const name of ["SBP4", "SBP8", "SBP16"]) {
    const fU = sbp.makeFormatU32(name, sbp.BASES.E);
    const fB = sbp.makeFormat(name, sbp.BASES.E);
    let pairs;
    if (name === "SBP4") {
      pairs = [];
      for (let a = 0; a < 16; a++) for (let b = 0; b < 16; b++) pairs.push([a, b]);
    } else {
      const pts = [
        fU.zero, fU.negInf, fU.largestNeg, fU.msb - 2, fU.msb - 1,
        fU.msb, fU.msb + 1, fU.one - 5, fU.one, fU.one + 5,
        fU.largestPos, fU.posInf, fU.nan,
      ];
      pairs = [];
      for (const a of pts) for (const b of pts) pairs.push([a, b]);
    }
    for (const [a, b] of pairs) {
      assert.equal(sbp.sbpNegU32(fU, a), Number(sbp.sbpNeg(fB, BigInt(a))), `${name} neg parity (${a})`);
      assert.equal(sbp.unitMulSatU32(fU, a, b), Number(sbp.unitMulSat(fB, BigInt(a), BigInt(b))), `${name} mulSat parity (${a},${b})`);
      assert.equal(sbp.unitDivSatU32(fU, a, b), Number(sbp.unitDivSat(fB, BigInt(a), BigInt(b))), `${name} divSat parity (${a},${b})`);
      assert.equal(sbp.logOffsetAddSatU32(fU, a, b), Number(sbp.logOffsetAddSat(fB, BigInt(a), BigInt(b))), `${name} addSat parity (${a},${b})`);
      assert.equal(sbp.logOffsetSubSatU32(fU, a, b), Number(sbp.logOffsetSubSat(fB, BigInt(a), BigInt(b))), `${name} subSat parity (${a},${b})`);
    }
    tracker.add(pairs.length * 5);
  }
}

function verifyDynamicRangeSpan(tracker, f8, base2x8) {
  const sbp8MinPos = sbp.sbpToDoubleU32(f8, f8.smallestPos);
  const sbp8MaxPos = sbp.sbpToDoubleU32(f8, f8.largestPos);
  const sbp8Decades = Math.log10(sbp8MaxPos / sbp8MinPos);
  const sbp8RelStepPct = (Math.exp(base2x8.lnBase / f8.rdx) - 1) * 100;

  const fp16MinNorm = Math.pow(2, -14);
  const fp16MinSub = Math.pow(2, -24);
  const fp16Max = 65504;
  const fp16NormDecades = Math.log10(fp16Max / fp16MinNorm);
  const fp16FullDecades = Math.log10(fp16Max / fp16MinSub);

  const rangeInfo = {
    sbp8MinPos, sbp8MaxPos, sbp8Decades, sbp8RelStepPct,
    fp16MinNorm, fp16MinSub, fp16Max, fp16NormDecades, fp16FullDecades,
  };
  tracker.ok(sbp8Decades >= fp16NormDecades,
    `SBP8(base 2^8) single-frame span (${sbp8Decades.toFixed(2)} dec) must match/exceed FP16 normal span (${fp16NormDecades.toFixed(2)} dec)`);
  return rangeInfo;
}

function setupCascadeWalk(f8, W, S, seed) {
  const rng = makeRngU32(seed);
  const steps = new Int8Array(W * S);
  const stepF16Lut = new Map();
  const dExactFinal = new Int32Array(W);
  const absDispSum = { 32: 0, 64: 0, 128: 0 };

  for (let w = 0; w < W; w++) {
    let d = 0;
    const baseIdx = w * S;
    for (let s = 0; s < S; s++) {
      const off = sampleFractalStepOffset(rng);
      steps[baseIdx + s] = off;
      if (!stepF16Lut.has(off)) {
        stepF16Lut.set(off, quantizeF16(sbp.sbpToDoubleU32(f8, f8.one + off)));
      }
      d += off;
      if (s === 31) absDispSum[32] += Math.abs(d);
      else if (s === 63) absDispSum[64] += Math.abs(d);
      else if (s === 127) absDispSum[128] += Math.abs(d);
    }
    dExactFinal[w] = d;
  }
  return { steps, stepF16Lut, dExactFinal, absDispSum };
}

function runCascadeWalkKernels(f8, W, S, steps, stepF16Lut, fp16MinNorm) {
  const satEnd = new Uint8Array(W);
  let t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let acc = f8.one;
    const baseIdx = w * S;
    for (let s = 0; s < S; s++) {
      acc = sbp.unitMulSatU32(f8, acc, f8.one + steps[baseIdx + s]);
    }
    satEnd[w] = acc;
  }
  const satMs = performance.now() - t0;

  const rebEnd = new Array(W);
  t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let acc = new sbp.SbpWordU32(f8, f8.one);
    const baseIdx = w * S;
    for (let s = 0; s < S; s++) {
      acc = acc.mul(new sbp.SbpWordU32(f8, f8.one + steps[baseIdx + s]));
    }
    rebEnd[w] = acc;
  }
  const rebMs = performance.now() - t0;

  const f16End = new Float64Array(W);
  const f16Sub = new Uint8Array(W);
  t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let acc = 1.0;
    let subHit = 0;
    const baseIdx = w * S;
    for (let s = 0; s < S; s++) {
      acc = quantizeF16(acc * stepF16Lut.get(steps[baseIdx + s]));
      if (acc !== 0 && Number.isFinite(acc) && Math.abs(acc) < fp16MinNorm) subHit = 1;
    }
    f16End[w] = acc;
    f16Sub[w] = subHit;
  }
  const f16Ms = performance.now() - t0;

  return { satEnd, satMs, rebEnd, rebMs, f16End, f16Sub, f16Ms };
}

function classifySbpOutcome(st, cls) {
  if (cls === "zero" || cls === "neg_inf") st.underflow++;
  else if (cls === "pos_inf") st.overflow++;
  else st.nan++;
}

function scoreCascadeWalk(f8, W, dExactFinal, absDispSum, raw) {
  const w1Sat = { survived: 0, underflow: 0, overflow: 0, nan: 0, sumErrUlp: 0, maxErrUlp: 0, ms: raw.satMs };
  const w1Reb = { survived: 0, underflow: 0, overflow: 0, nan: 0, sumErrUlp: 0, maxErrUlp: 0, maxScaleK: 1, rebasedCount: 0, driftBad: 0, ms: raw.rebMs };
  const w1F16 = { survived: 0, underflow: 0, overflow: 0, nan: 0, subnormalHits: 0, sumErrUlp: 0, maxErrUlp: 0, ms: raw.f16Ms };

  for (let w = 0; w < W; w++) {
    const dExact = dExactFinal[w];

    const satCls = sbp.classifyU32(f8, raw.satEnd[w]);
    if (satCls === "finite_pos") {
      w1Sat.survived++;
      const err = Math.abs((raw.satEnd[w] - f8.one) - dExact);
      w1Sat.sumErrUlp += err;
      if (err > w1Sat.maxErrUlp) w1Sat.maxErrUlp = err;
    } else classifySbpOutcome(w1Sat, satCls);

    const reb = raw.rebEnd[w];
    const rebCls = sbp.classifyU32(reb.fmt, reb.bits);
    if (rebCls === "finite_pos") {
      w1Reb.survived++;
      const k = reb.fmt.scaleK;
      if (k > 1) w1Reb.rebasedCount++;
      if (k > w1Reb.maxScaleK) w1Reb.maxScaleK = k;
      const err = Math.abs((reb.bits - reb.fmt.one) * k - dExact);
      if (k === 1 && err !== 0) w1Reb.driftBad++;
      w1Reb.sumErrUlp += err;
      if (err > w1Reb.maxErrUlp) w1Reb.maxErrUlp = err;
    } else classifySbpOutcome(w1Reb, rebCls);

    if (raw.f16Sub[w]) w1F16.subnormalHits++;
    const fv = raw.f16End[w];
    if (Number.isNaN(fv)) w1F16.nan++;
    else if (!Number.isFinite(fv)) w1F16.overflow++;
    else if (fv === 0) w1F16.underflow++;
    else {
      w1F16.survived++;
      const err = Math.abs(4 * Math.log2(fv) - dExact);
      w1F16.sumErrUlp += err;
      if (err > w1F16.maxErrUlp) w1F16.maxErrUlp = err;
    }
  }

  for (const st of [w1Sat, w1Reb, w1F16]) {
    st.meanErrUlp = st.survived > 0 ? st.sumErrUlp / st.survived : 0;
  }
  const ln2div4 = Math.LN2 / 4;
  const diffusion = {
    t32: (absDispSum[32] / W) * ln2div4,
    t64: (absDispSum[64] / W) * ln2div4,
    t128: (absDispSum[128] / W) * ln2div4,
  };
  diffusion.slope = Math.log2(diffusion.t128 / diffusion.t32) / 2;
  return { w1Sat, w1Reb, w1F16, diffusion };
}

function assertCascadeWalk(tracker, W, w1Sat, w1Reb, w1F16) {
  tracker.ok(w1Reb.survived === W && w1Reb.underflow === 0 && w1Reb.overflow === 0 && w1Reb.nan === 0,
    `Walk 1 SBP8-rebase must survive 100% (${w1Reb.survived}/${W})`);
  tracker.ok(w1Reb.driftBad === 0,
    `Walk 1 SBP8-rebase non-rebased walkers must have 0-ULP internal drift (bad=${w1Reb.driftBad})`);
  tracker.ok(w1Sat.maxErrUlp === 0,
    `Walk 1 SBP8-sat surviving walkers must have 0-ULP error (got ${w1Sat.maxErrUlp})`);
  tracker.ok(w1F16.survived < W,
    `Walk 1 FP16 must exhibit underflow/overflow collapse (survived=${w1F16.survived}/${W})`);
}

function runMirrorOffsetWalk(tracker, f8, W, S, seed) {
  const rng = makeRngU32(seed);
  const w2 = { total: W, survived: 0, exactCancels: 0, nans: 0, rebased: 0 };

  for (let w = 0; w < W; w++) {
    let pos = new sbp.SbpWordU32(f8, f8.zero);
    let neg = new sbp.SbpWordU32(f8, f8.zero);
    for (let s = 0; s < S; s++) {
      const off = sampleFractalStepOffset(rng);
      const stepPos = off >= 0 ? (f8.msb + off) : (f8.msb - 1 + off);
      const stepNeg = sbp.sbpNegU32(f8, stepPos);
      pos = pos.add(new sbp.SbpWordU32(f8, stepPos));
      neg = neg.add(new sbp.SbpWordU32(f8, stepNeg));
    }
    const posCls = sbp.classifyU32(pos.fmt, pos.bits);
    const negCls = sbp.classifyU32(neg.fmt, neg.bits);
    if (posCls === "nan" || negCls === "nan") w2.nans++;
    if (posCls !== "nan" && posCls !== "pos_inf" && posCls !== "neg_inf") w2.survived++;
    if (pos.fmt.scaleK > 1) w2.rebased++;
    const sum = pos.add(neg);
    if (sbp.classifyU32(sum.fmt, sum.bits) === "zero") w2.exactCancels++;
  }

  tracker.ok(w2.nans === 0 && w2.survived === W && w2.exactCancels === W,
    `Walk 2 mirror-offset walk failed (surv=${w2.survived}, cancel=${w2.exactCancels}, nan=${w2.nans})`);
  return w2;
}

function runLogPolarSpiralWalk(tracker, f8, W, S, seed) {
  const rng = makeRngU32(seed);
  const w3Sbp = { survived: 0, underflow: 0, overflow: 0, nan: 0, recipExact: 0, maxScaleK: 1 };
  const w3F16 = { survived: 0, underflow: 0, overflow: 0, nan: 0 };

  for (let w = 0; w < W; w++) {
    let rad = new sbp.SbpWordU32(f8, f8.one);
    let ang = 0;
    let x = 1.0;
    let y = 0.0;

    for (let s = 0; s < S; s++) {
      const rOff = sampleFractalStepOffset(rng);
      const stepR = f8.one + rOff;
      const dTheta = rng() & 0xFF;

      // Pure 32-bit integer SBP8 Log-Polar update (zero BigInt, zero trig, zero floats!)
      rad = rad.mul(new sbp.SbpWordU32(f8, stepR));
      ang = sbp.lineAddU32(0, 255, ang, dTheta);

      // Comparator FP16 Cartesian update
      const mag = sbp.sbpToDoubleU32(f8, stepR);
      const thetaRad = (dTheta / 256) * 2 * Math.PI;
      const dx = quantizeF16(mag * Math.cos(thetaRad));
      const dy = quantizeF16(mag * Math.sin(thetaRad));
      [x, y] = fpComplexMul(quantizeF16, x, y, dx, dy);
    }

    const rCls = sbp.classifyU32(rad.fmt, rad.bits);
    if (rCls === "finite_pos") {
      w3Sbp.survived++;
      if (rad.fmt.scaleK > w3Sbp.maxScaleK) w3Sbp.maxScaleK = rad.fmt.scaleK;
      const prod = rad.mul(rad.recip());
      const angSum = sbp.lineAddU32(0, 255, ang, 255 - ang);
      if (angSum === 255 && prod.bits === prod.fmt.one) w3Sbp.recipExact++;
    } else classifySbpOutcome(w3Sbp, rCls);

    if (Number.isNaN(x) || Number.isNaN(y)) w3F16.nan++;
    else if (!Number.isFinite(x) || !Number.isFinite(y)) w3F16.overflow++;
    else if (x === 0 && y === 0) w3F16.underflow++;
    else w3F16.survived++;
  }

  tracker.ok(w3Sbp.survived === W && w3Sbp.underflow === 0 && w3Sbp.overflow === 0 && w3Sbp.nan === 0,
    `Walk 3 SBP8 Log-Polar must survive 100% (${w3Sbp.survived}/${W})`);
  tracker.ok(w3Sbp.recipExact === W,
    `Walk 3 SBP8 Log-Polar exact reciprocal/conj check must pass 100% (${w3Sbp.recipExact}/${W})`);
  tracker.ok(w3Sbp.survived > w3F16.survived,
    `Walk 3 SBP8 Log-Polar (${w3Sbp.survived}/${W}) must strictly beat FP16 Cartesian (${w3F16.survived}/${W})`);
  return { w3Sbp, w3F16 };
}

export function runFractalMcWalkSuite() {
  const tracker = createAssertionCounter();

  // Base 2^8: 1 SBP8 ULP = 2^(8/32) = 2^(1/4), span = 9.41 decades (matches FP16 normal 9.03 dec)
  const base2x8 = sbp.scaleBase(sbp.BASES.TWO, 8);
  const f8 = sbp.makeFormatU32("SBP8", base2x8);

  verifyU32BigIntParity(tracker);
  const rangeInfo = verifyDynamicRangeSpan(tracker, f8, base2x8);

  const W1 = 1000, S1 = 128;
  const setup1 = setupCascadeWalk(f8, W1, S1, 0x5B98F16C);
  const raw1 = runCascadeWalkKernels(f8, W1, S1, setup1.steps, setup1.stepF16Lut, rangeInfo.fp16MinNorm);
  const { w1Sat, w1Reb, w1F16, diffusion } = scoreCascadeWalk(f8, W1, setup1.dExactFinal, setup1.absDispSum, raw1);
  assertCascadeWalk(tracker, W1, w1Sat, w1Reb, w1F16);

  const W2 = 500, S2 = 64;
  const w2 = runMirrorOffsetWalk(tracker, f8, W2, S2, 0xA11CE5B9);

  const W3 = 500, S3 = 96;
  const { w3Sbp, w3F16 } = runLogPolarSpiralWalk(tracker, f8, W3, S3, 0xC020C040);

  return {
    assertions: tracker.count(),
    rangeInfo,
    W1, S1, w1Sat, w1Reb, w1F16, diffusion,
    W2, S2, w2,
    W3, S3, w3Sbp, w3F16,
  };
}

function printFractalMcWalkReport(res) {
  const r = res.rangeInfo;
  const ops = res.W1 * res.S1;
  console.log("=== Dynamic Range Verification: SBP8 (base 2^8, pure U32) vs IEEE FP16 ===");
  console.log(`SBP8 (8-bit, base 2^8): minPos=${r.sbp8MinPos.toExponential(3)}, maxPos=${r.sbp8MaxPos.toExponential(3)}, span=${r.sbp8Decades.toFixed(2)} decades, uniform relStep=${r.sbp8RelStepPct.toFixed(2)}% (0 subnormals, 0 BigInt)`);
  console.log(`FP16 (16-bit IEEE):     minNorm=${r.fp16MinNorm.toExponential(3)}, minSub=${r.fp16MinSub.toExponential(3)}, max=${r.fp16Max.toExponential(3)}, normSpan=${r.fp16NormDecades.toFixed(2)} dec, fullSpan=${r.fp16FullDecades.toFixed(2)} dec`);

  console.log(`\n=== Walk 1: 1D Multiplicative Fractal Cascade (${res.W1} x ${res.S1} = ${ops} ops, 0 BigInt) ===`);
  const walk1Cols = [
    "Format",
    { header: "Survived", align: "right" },
    { header: "Under", align: "right" },
    { header: "Over", align: "right" },
    { header: "NaN", align: "right" },
    { header: "MaxK", align: "right" },
    { header: "MeanErr (ULP)", align: "right" },
    { header: "MaxErr (ULP)", align: "right" },
    { header: "Throughput", align: "right" },
    "Extra",
  ];
  const walk1Row = (name, st, extra) => [
    name,
    `${st.survived}/${res.W1}`,
    st.underflow,
    st.overflow,
    st.nan,
    st.maxScaleK ?? 1,
    st.meanErrUlp.toFixed(2),
    st.maxErrUlp.toFixed(2),
    `${(ops / (st.ms * 1000)).toFixed(2)} Mops/s`,
    extra,
  ];
  console.log(renderAsciiTable(walk1Cols, [
    walk1Row("SBP8-sat (u32)", res.w1Sat, "single-frame"),
    walk1Row("SBP8-rebase (u32)", res.w1Reb, `rebased=${res.w1Reb.rebasedCount}, driftBad=${res.w1Reb.driftBad}`),
    walk1Row("FP16 (16-bit)", res.w1F16, `subnormHits=${res.w1F16.subnormalHits}`),
  ]));
  console.log(`Empirical diffusion <|ln X_t|>: t=32 -> ${res.diffusion.t32.toFixed(3)}, t=64 -> ${res.diffusion.t64.toFixed(3)}, t=128 -> ${res.diffusion.t128.toFixed(3)}, scaling exponent H≈${res.diffusion.slope.toFixed(3)}`);

  console.log(`\n=== Walk 2: Two-Reading Mirror-Offset Walk (${res.W2} x ${res.S2}, 0 BigInt) ===`);
  console.log(`SBP8-rebase (P00F.vadd): survived=${res.w2.survived}/${res.W2}, exactCancel=${res.w2.exactCancels}/${res.W2}, nans=${res.w2.nans}, rebased=${res.w2.rebased}`);

  console.log(`\n=== Walk 3: 2D Complex / Log-Polar Fractal Spiral (${res.W3} x ${res.S3}, 0 BigInt) ===`);
  const walk3Cols = [
    "Format",
    { header: "Survived", align: "right" },
    { header: "Under", align: "right" },
    { header: "Over", align: "right" },
    { header: "NaN", align: "right" },
    "Notes",
  ];
  console.log(renderAsciiTable(walk3Cols, [
    ["SBP8 Log-Polar (u32)", `${res.w3Sbp.survived}/${res.W3}`, res.w3Sbp.underflow, res.w3Sbp.overflow, res.w3Sbp.nan, `maxK=${res.w3Sbp.maxScaleK}, recipExact=${res.w3Sbp.recipExact}/${res.W3}`],
    ["FP16 Cartesian (16-bit)", `${res.w3F16.survived}/${res.W3}`, res.w3F16.underflow, res.w3F16.overflow, res.w3F16.nan, "intermediate mul overflow/underflow"],
  ]));

  console.log(`\nFractal MC Walk Suite PASSED (${res.assertions} assertions incl. SBP4/8/16 U32==BigInt parity, 0 BigInt in walks, 0 floats in SBP)`);
}

if (isCliMain(import.meta.url)) {
  printFractalMcWalkReport(runFractalMcWalkSuite());
}
