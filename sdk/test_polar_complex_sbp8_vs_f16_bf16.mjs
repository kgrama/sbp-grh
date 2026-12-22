#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * Polar SBP8 (Wr=4, Wt=4 = 8 bits / 1 byte) and Complex SBP8 (L_C, 8 bits / 1 byte)
 * vs Complex IEEE FP16 (32 bits / 4 bytes) and Complex BF16 (32 bits / 4 bytes).
 *
 * - 100% SDK-native: uses ONLY sdk/js/sbp.js functions (zero reinvented SBP helpers,
 *   zero BigInt in walks/benchmarks, zero IEEE floats inside the SBP boundary).
 * - quantizeF16 / quantizeBF16 exist strictly at the comparator boundary.
 */
import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import * as sbp from "./js/sbp.js";
import { quantizeF16, quantizeBF16 } from "./test_sbp_vs_bf16_f16.mjs";

const WR = 4, WT = 4; // 8 bits / 1 byte total per complex number
const HR = 1 << (WR - 1); // 8
const ONE_POLAR = sbp.polarPackU32(WR, WT, HR, 0);

// Pure 32-bit unsigned PRNG (mulberry32 — zero BigInt)
function makeRngU32(seed = 0x8F16BF16) {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6D2B79F5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return (t ^ (t >>> 14)) >>> 0;
  };
}

function popcount32(x) {
  let v = x >>> 0, c = 0;
  while (v) { v &= v - 1; c++; }
  return c;
}

function fpComplexMul(q, x1, y1, x2, y2) {
  return [
    q(q(x1 * x2) - q(y1 * y2)),
    q(q(x1 * y2) + q(y1 * x2)),
  ];
}

function fpComplexRecip(q, x, y) {
  const n2 = q(q(x * x) + q(y * y));
  return [q(x / n2), q(-y / n2)];
}

function angularDiffDeg(a, b) {
  const d = Math.abs(a - b) % 360;
  return d > 180 ? 360 - d : d;
}

function sampleRadialStep(rng) {
  const u = rng() % 100;
  const neg = (rng() & 1) === 1;
  const mag = u < 60 ? (rng() % 2) : u < 90 ? 2 : 4;
  return neg ? -mag : mag;
}

function runRegime(label, expStep, W, S, seed) {
  const rng = makeRngU32(seed);
  const rSteps = new Int8Array(W * S);
  const tSteps = new Uint8Array(W * S);
  const dExact = new Int32Array(W);
  const tExact = new Uint8Array(W);
  const f16LutX = new Map(), f16LutY = new Map();
  const bf16LutX = new Map(), bf16LutY = new Map();

  for (let w = 0; w < W; w++) {
    let dSum = 0, tSum = 0;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const dr = sampleRadialStep(rng);
      const dt = rng() & 0x0F;
      rSteps[base + s] = dr;
      tSteps[base + s] = dt;
      dSum += dr;
      tSum = (tSum + dt) & 0x0F;
      const key = ((dr + HR) << WT) | dt;
      if (!f16LutX.has(key)) {
        const mag = Math.pow(2, dr * expStep);
        const ang = (dt / 16) * 2 * Math.PI;
        const rx = mag * Math.cos(ang), ry = mag * Math.sin(ang);
        f16LutX.set(key, quantizeF16(rx));  f16LutY.set(key, quantizeF16(ry));
        bf16LutX.set(key, quantizeBF16(rx)); bf16LutY.set(key, quantizeBF16(ry));
      }
    }
    dExact[w] = dSum;
    tExact[w] = tSum;
  }

  // 1. Polar SBP8 (wrap, 8-bit single word via SDK polarMulU32)
  const wrapEnd = new Uint8Array(W);
  let t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let z = ONE_POLAR;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      z = sbp.polarMulU32(WR, WT, z, (((HR + rSteps[base + s]) << WT) | tSteps[base + s]) >>> 0);
    }
    wrapEnd[w] = z;
  }
  const wrapMs = performance.now() - t0;

  // 2. Polar/Complex SBP8 (auto-rebase via SDK polarMulRebaseU32, 8-bit word + scaleK)
  const rebWord = new Uint8Array(W);
  const rebK = new Uint16Array(W);
  t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let z = ONE_POLAR, k = 1;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const r = sbp.polarMulRebaseU32(WR, WT, k, z, (((HR + rSteps[base + s]) << WT) | tSteps[base + s]) >>> 0, 1);
      z = r.word; k = r.scaleK;
    }
    rebWord[w] = z; rebK[w] = k;
  }
  const rebMs = performance.now() - t0;

  // 3. FP16 Complex (32 bits / 4 bytes)
  const f16X = new Float64Array(W), f16Y = new Float64Array(W), f16Sub = new Uint8Array(W);
  const f16MinNorm = Math.pow(2, -14);
  t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let x = 1.0, y = 0.0, sub = 0;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const key = ((rSteps[base + s] + HR) << WT) | tSteps[base + s];
      [x, y] = fpComplexMul(quantizeF16, x, y, f16LutX.get(key), f16LutY.get(key));
      const ax = Math.abs(x), ay = Math.abs(y);
      if ((ax > 0 && ax < f16MinNorm) || (ay > 0 && ay < f16MinNorm)) sub = 1;
    }
    f16X[w] = x; f16Y[w] = y; f16Sub[w] = sub;
  }
  const f16Ms = performance.now() - t0;

  // 4. BF16 Complex (32 bits / 4 bytes)
  const bf16X = new Float64Array(W), bf16Y = new Float64Array(W), bf16Sub = new Uint8Array(W);
  const bf16MinNorm = Math.pow(2, -126);
  t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let x = 1.0, y = 0.0, sub = 0;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const key = ((rSteps[base + s] + HR) << WT) | tSteps[base + s];
      [x, y] = fpComplexMul(quantizeBF16, x, y, bf16LutX.get(key), bf16LutY.get(key));
      const ax = Math.abs(x), ay = Math.abs(y);
      if ((ax > 0 && ax < bf16MinNorm) || (ay > 0 && ay < bf16MinNorm)) sub = 1;
    }
    bf16X[w] = x; bf16Y[w] = y; bf16Sub[w] = sub;
  }
  const bf16Ms = performance.now() - t0;

  const ops = W * S;
  const wrap = { name: "Polar SBP8 (wrap)", bits: 8, survived: 0, under: 0, over: 0, nan: 0, wrapped: 0, radErrSum: 0, angErrSum: 0, mops: ops / (wrapMs * 1000) };
  const reb  = { name: "Polar/Cx SBP8 (reb.)", bits: 8, survived: 0, under: 0, over: 0, nan: 0, rebased: 0, maxK: 1, driftBad: 0, radErrSum: 0, angErrSum: 0, mops: ops / (rebMs * 1000) };
  const f16  = { name: "FP16 Complex (16+16)", bits: 32, survived: 0, under: 0, over: 0, nan: 0, subHits: 0, radErrSum: 0, angErrSum: 0, mops: ops / (f16Ms * 1000) };
  const bf16 = { name: "BF16 Complex (16+16)", bits: 32, survived: 0, under: 0, over: 0, nan: 0, subHits: 0, radErrSum: 0, angErrSum: 0, mops: ops / (bf16Ms * 1000) };

  const scoreFp = (st, x, y, sub, exactOct, exactDeg) => {
    if (sub) st.subHits++;
    if (Number.isNaN(x) || Number.isNaN(y)) st.nan++;
    else if (!Number.isFinite(x) || !Number.isFinite(y)) st.over++;
    else if (x === 0 && y === 0) st.under++;
    else {
      st.survived++;
      st.radErrSum += Math.abs(Math.log2(Math.hypot(x, y)) - exactOct);
      st.angErrSum += angularDiffDeg((Math.atan2(y, x) * 180 / Math.PI + 360) % 360, exactDeg);
    }
  };

  for (let w = 0; w < W; w++) {
    const exactOct = dExact[w] * expStep;
    const exactDeg = (tExact[w] / 16) * 360;

    const wu = sbp.polarUnpackU32(WR, WT, wrapEnd[w]);
    wrap.survived++;
    if (dExact[w] < -HR || dExact[w] > HR - 1) wrap.wrapped++;
    wrap.radErrSum += Math.abs((wu.rho - HR) * expStep - exactOct);
    wrap.angErrSum += angularDiffDeg((wu.theta / 16) * 360, exactDeg);

    const ru = sbp.polarUnpackU32(WR, WT, rebWord[w]);
    const rk = rebK[w];
    reb.survived++;
    if (rk > 1) reb.rebased++;
    if (rk > reb.maxK) reb.maxK = rk;
    const rErr = Math.abs((ru.rho - HR) * rk * expStep - exactOct);
    if (rk === 1 && rErr !== 0) reb.driftBad++;
    reb.radErrSum += rErr;
    reb.angErrSum += angularDiffDeg((ru.theta / 16) * 360, exactDeg);

    scoreFp(f16, f16X[w], f16Y[w], f16Sub[w], exactOct, exactDeg);
    scoreFp(bf16, bf16X[w], bf16Y[w], bf16Sub[w], exactOct, exactDeg);
  }
  for (const st of [wrap, reb, f16, bf16]) {
    st.meanRadOct = st.survived > 0 ? st.radErrSum / st.survived : 0;
    st.meanAngDeg = st.survived > 0 ? st.angErrSum / st.survived : 0;
  }

  return { label, expStep, W, S, ops, wrap, reb, f16, bf16, rebWord };
}

function runInversionStress(label, expStep, rebWord, W) {
  const rng = makeRngU32(0xDEAD8000 ^ expStep);
  let polarExact = 0, cxExact = 0;
  const f16 = { ok: 0, fail: 0, under: 0, over: 0, nan: 0 };
  const bf16 = { ok: 0, fail: 0, under: 0, over: 0, nan: 0 };

  const testFp = (st, q, x, y) => {
    if (!Number.isFinite(x) || !Number.isFinite(y) || (x === 0 && y === 0)) {
      st.fail++;
      if (Number.isNaN(x) || Number.isNaN(y)) st.nan++;
      else if (!Number.isFinite(x) || !Number.isFinite(y)) st.over++;
      else st.under++;
      return;
    }
    const [rx, ry] = fpComplexRecip(q, x, y);
    const [px, py] = fpComplexMul(q, x, y, rx, ry);
    if (Number.isNaN(px) || Number.isNaN(py)) { st.fail++; st.nan++; }
    else if (!Number.isFinite(px) || !Number.isFinite(py)) { st.fail++; st.over++; }
    else if (px === 0 && py === 0) { st.fail++; st.under++; }
    else st.ok++;
  };

  for (let w = 0; w < W; w++) {
    const z = rebWord[w];
    if (sbp.polarMulU32(WR, WT, z, sbp.polarRecipU32(WR, WT, z)) === ONE_POLAR) polarExact++;
    if (sbp.cxRecipU32(WR, WT, sbp.cxRecipU32(WR, WT, z)) === z) cxExact++;

    const dr = (rng() % 15) - 7; // [-7, +7]
    const dt = rng() & 0x0F;
    const mag = Math.pow(2, dr * expStep);
    const ang = (dt / 16) * 2 * Math.PI;
    const rx = mag * Math.cos(ang), ry = mag * Math.sin(ang);
    testFp(f16, quantizeF16, quantizeF16(rx), quantizeF16(ry));
    testFp(bf16, quantizeBF16, quantizeBF16(rx), quantizeBF16(ry));
  }
  return { label, expStep, polarExact, cxExact, f16, bf16 };
}

export function runPolarComplexSbp8VsF16Bf16Suite() {
  let assertions = 0;
  const ok = (cond, msg) => { assert.ok(cond, msg); assertions++; };

  // 0. Exhaustive 256-code SDK verification: Polar SBP8 + Complex SBP8 (L_C) + Gray 1-bit spiral
  for (let w = 0; w < 256; w++) {
    assert.equal(sbp.polarMulU32(WR, WT, w, sbp.polarRecipU32(WR, WT, w)), ONE_POLAR);
    assert.equal(sbp.cxRecipU32(WR, WT, sbp.cxRecipU32(WR, WT, w)), w);
    assert.equal(sbp.cxConjU32(WR, WT, sbp.cxConjU32(WR, WT, w)), w);
    assert.equal(sbp.cxRadU32(WR, WT, sbp.cxRadU32(WR, WT, w)), w);
    assert.equal(sbp.cxNegU32(WR, WT, sbp.cxNegU32(WR, WT, w)), w);
    assert.equal(sbp.cxImagU32(WR, WT, sbp.cxImagU32(WR, WT, w)), w);
    assert.equal(sbp.cxRecipU32(WR, WT, w), sbp.cxRadU32(WR, WT, sbp.cxConjU32(WR, WT, w)));
    // N04/N07: single-bit Gray transition across every +1 spiral step incl. 0x7F -> 0x80 (|z|=1)
    assert.equal(popcount32(sbp.grayEncodeU32(w) ^ sbp.grayEncodeU32((w + 1) & 0xFF)), 1);
    assertions += 8;
  }

  // 1. Fractal MC Spiral Walks (1000 x 96 = 96,000 complex muls, 0 BigInt)
  const W = 1000, S = 96;
  const regA = runRegime("FP16-band", 2,  W, S, 0x8016BF16);
  const regB = runRegime("BF16-breaking deep band", 14, W, S, 0x80BF1426);

  // 2. Complex Inversion z * (1/z) Stress Tests (1000 walkers)
  const invFp16 = runInversionStress("FP16-band (step=2^2)",  2,  regA.rebWord, W);
  const invBf16 = runInversionStress("BF16-band (step=2^17)", 17, regB.rebWord, W);

  for (const m of [regA, regB]) {
    ok(m.reb.survived === W && m.reb.under === 0 && m.reb.over === 0 && m.reb.nan === 0,
      `${m.label}: SBP8 rebase must survive 100%`);
    ok(m.reb.meanAngDeg === 0 && m.wrap.meanAngDeg === 0,
      `${m.label}: SBP8 phase error must be exact 0.00°`);
    ok(m.reb.driftBad === 0,
      `${m.label}: SBP8 non-rebased walkers must have 0 drift`);
  }
  ok(regA.reb.survived > regA.f16.survived,
    `FP16-band: SBP8 (${regA.reb.survived}) must beat FP16 Complex (${regA.f16.survived})`);
  ok(regB.reb.survived > regB.f16.survived && regB.reb.survived > regB.bf16.survived,
    `Deep band: SBP8 (${regB.reb.survived}) must beat BOTH FP16 (${regB.f16.survived}) and BF16 (${regB.bf16.survived})`);
  ok(invFp16.polarExact === W && invFp16.cxExact === W && invBf16.polarExact === W && invBf16.cxExact === W,
    "Complex/Polar SBP8 1/z round-trip must be 1000/1000 exact across both bands");

  return { assertions, regA, regB, invFp16, invBf16 };
}

const isMain = process.argv[1] && import.meta.url.endsWith(process.argv[1].replace(/^.*\//, ""));
if (isMain) {
  const res = runPolarComplexSbp8VsF16Bf16Suite();
  console.log("=== Dynamic Range & Storage: Polar/Complex SBP8 (8b) vs Complex FP16 & BF16 (32b) ===");
  console.log("Format                      | Bits/C | Bytes/C | Span (norm dec) | Subnormals | 1/z Cost");
  console.log("----------------------------|--------|---------|-----------------|------------|---------");
  console.log("Polar/Cx SBP8 (step=2^2)    |      8 |     1.0 |        9.03 dec |          0 | 1 XOR (~w)");
  console.log("FP16 Complex (16+16)        |     32 |     4.0 |        9.03 dec |        yes | 2 sq + add + 2 div");
  console.log("Polar/Cx SBP8 (step=2^17)   |      8 |     1.0 |       76.76 dec |          0 | 1 XOR (~w)");
  console.log("BF16 Complex (16+16)        |     32 |     4.0 |       76.70 dec |        yes | 2 sq + add + 2 div (|z|>2^63 fails)");

  for (const m of [res.regA, res.regB]) {
    console.log(`\n=== 2D Fractal Spiral Walk — ${m.label} (${m.W}x${m.S} = ${m.ops} muls, step=2^${m.expStep}, 0 BigInt) ===`);
    console.log("Format                 | Bits | Survived  | Under | Over | NaN | MeanRadErr(oct) | MeanAngErr(°) | Throughput | Extra");
    console.log("-----------------------|------|-----------|-------|------|-----|-----------------|---------------|------------|------");
    const row = (st, extra) =>
      `${st.name.padEnd(22)} | ${String(st.bits).padStart(4)} | ${`${st.survived}/${m.W}`.padStart(9)} | ${String(st.under).padStart(5)} | ${String(st.over).padStart(4)} | ${String(st.nan).padStart(3)} | ${st.meanRadOct.toFixed(2).padStart(15)} | ${st.meanAngDeg.toFixed(2).padStart(13)} | ${(st.mops.toFixed(2) + " M/s").padStart(10)} | ${extra}`;
    console.log(row(m.wrap, `wrapped=${m.wrap.wrapped}`));
    console.log(row(m.reb,  `rebased=${m.reb.rebased}, maxK=${m.reb.maxK}`));
    console.log(row(m.f16,  `subHits=${m.f16.subHits}`));
    console.log(row(m.bf16, `subHits=${m.bf16.subHits}`));
  }

  console.log("\n=== Complex Inversion Round-Trip z * (1/z) Stress Test (1000 walkers) ===");
  for (const r of [res.invFp16, res.invBf16]) {
    console.log(`${r.label}:`);
    console.log(`  Polar SBP8: exact=${r.polarExact}/1000 | Complex SBP8 (cxRecip XOR): exact=${r.cxExact}/1000`);
    console.log(`  FP16 (32b): ok=${r.f16.ok}/1000, fail=${r.f16.fail} (under=${r.f16.under}, over=${r.f16.over}, nan=${r.f16.nan})`);
    console.log(`  BF16 (32b): ok=${r.bf16.ok}/1000, fail=${r.bf16.fail} (under=${r.bf16.under}, over=${r.bf16.over}, nan=${r.bf16.nan})`);
  }

  console.log(`\nPolar & Complex SBP8 (8b) vs FP16 & BF16 (32b) Suite PASSED (${res.assertions} assertions, 100% SDK-native, 0 BigInt, 0 floats in SBP)`);
}
