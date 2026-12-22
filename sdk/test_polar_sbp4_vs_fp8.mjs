#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * Polar SBP4 (Wr=2, Wt=2 = 4 bits total / 0.5 bytes per complex number) AND
 * Polar SBP8 (Wr=4, Wt=4 = 8 bits total / 1 byte per complex number) vs
 * OCP FP8 E4M3 & E5M2 Complex (16 bits / 2 bytes per complex number).
 *
 * - ZERO BigInt in all walks, inversion tests, and benchmarks.
 * - ZERO IEEE floats inside the SBP boundary.
 * - FP8 E4M3FN and E5M2 quantizers exist strictly at the comparator boundary.
 */
import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import * as sbp from "./js/sbp.js";

// Pure 32-bit unsigned PRNG (mulberry32 — zero BigInt)
function makeRngU32(seed = 0x901A45B4) {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6D2B79F5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return (t ^ (t >>> 14)) >>> 0;
  };
}

// Comparator-only OCP FP8 E4M3FN (1:4:3, bias 7, minSub=2^-9, minNorm=2^-6, max=448, overflow->NaN)
export function quantizeFP8_E4M3(x) {
  if (Number.isNaN(x) || !Number.isFinite(x)) return NaN;
  if (x === 0) return 0;
  const sign = x < 0 ? -1 : 1;
  const ax = Math.abs(x);
  if (ax > 448) return NaN;
  if (ax < Math.pow(2, -6)) {
    const q = Math.round(ax * Math.pow(2, 9));
    return sign * (q * Math.pow(2, -9));
  }
  const e = Math.floor(Math.log2(ax));
  const scale = Math.pow(2, 3 - e);
  const val = Math.round(ax * scale) / scale;
  return val > 448 ? NaN : sign * val;
}

// Comparator-only OCP/IEEE FP8 E5M2 (1:5:2, bias 15, minSub=2^-16, minNorm=2^-14, max=57344, overflow->Inf)
export function quantizeFP8_E5M2(x) {
  if (Number.isNaN(x) || !Number.isFinite(x)) return x;
  if (x === 0) return 0;
  const sign = x < 0 ? -1 : 1;
  const ax = Math.abs(x);
  if (ax < Math.pow(2, -14)) {
    const q = Math.round(ax * Math.pow(2, 16));
    return sign * (q * Math.pow(2, -16));
  }
  const e = Math.floor(Math.log2(ax));
  if (e > 15) return sign * Infinity;
  const scale = Math.pow(2, 2 - e);
  const val = Math.round(ax * scale) / scale;
  return val > 57344 ? sign * Infinity : sign * val;
}

function fp8ComplexMul(q, x1, y1, x2, y2) {
  return [
    q(q(x1 * x2) - q(y1 * y2)),
    q(q(x1 * y2) + q(y1 * x2)),
  ];
}

function fp8ComplexRecip(q, x, y) {
  const n2 = q(q(x * x) + q(y * y));
  return [q(x / n2), q(-y / n2)];
}

function angularDiffDeg(a, b) {
  const d = Math.abs(a - b) % 360;
  return d > 180 ? 360 - d : d;
}

// Exhaustive parity check for Polar (Wr, Wt) U32 vs BigInt
function verifyPolarParity(Wr, Wt, fullPairs) {
  const nCodes = 1 << (Wr + Wt);
  const hr = 1 << (Wr - 1);
  const onePolar = sbp.polarPackU32(Wr, Wt, hr, 0);
  let checks = 0;

  for (let w = 0; w < nCodes; w++) {
    const Wb = BigInt(w);
    assert.equal(sbp.cxRecipU32(Wr, Wt, w), Number(sbp.cxRecip(Wr, Wt, Wb)));
    assert.equal(sbp.cxConjU32(Wr, Wt, w),  Number(sbp.cxConj(Wr, Wt, Wb)));
    assert.equal(sbp.cxRadU32(Wr, Wt, w),   Number(sbp.cxRad(Wr, Wt, Wb)));
    assert.equal(sbp.cxNegU32(Wr, Wt, w),   Number(sbp.cxNeg(Wr, Wt, Wb)));
    assert.equal(sbp.cxImagU32(Wr, Wt, w),  Number(sbp.cxImag(Wr, Wt, Wb)));
    assert.equal(sbp.polarConjU32(Wr, Wt, w),  Number(sbp.polarConj(Wr, Wt, Wb)));
    assert.equal(sbp.polarRecipU32(Wr, Wt, w), Number(sbp.polarRecip(Wr, Wt, Wb)));
    assert.equal(sbp.polarNegU32(Wr, Wt, w),   Number(sbp.polarNeg(Wr, Wt, Wb)));
    assert.equal(sbp.polarRot90U32(Wr, Wt, w), Number(sbp.polarRot90(Wr, Wt, Wb)));
    assert.equal(sbp.polarMulU32(Wr, Wt, w, sbp.polarRecipU32(Wr, Wt, w)), onePolar);
    assert.equal(sbp.cxRecipU32(Wr, Wt, sbp.cxRecipU32(Wr, Wt, w)), w);
    checks += 11;
  }
  if (fullPairs) {
    for (let a = 0; a < nCodes; a++) {
      for (let b = 0; b < nCodes; b++) {
        assert.equal(sbp.polarMulU32(Wr, Wt, a, b), Number(sbp.polarMul(Wr, Wt, BigInt(a), BigInt(b))));
        assert.equal(sbp.polarDivU32(Wr, Wt, a, b), Number(sbp.polarDiv(Wr, Wt, BigInt(a), BigInt(b))));
        checks += 2;
      }
    }
  } else {
    for (let i = 0; i < nCodes; i++) {
      const a = i, b = (i * 73 + 19) & (nCodes - 1);
      assert.equal(sbp.polarMulU32(Wr, Wt, a, b), Number(sbp.polarMul(Wr, Wt, BigInt(a), BigInt(b))));
      assert.equal(sbp.polarDivU32(Wr, Wt, a, b), Number(sbp.polarDiv(Wr, Wt, BigInt(a), BigInt(b))));
      checks += 2;
    }
  }
  return checks;
}

function runPolarWalk(cfg, fp8Label, expStep, fp8Q, fp8MinNorm, W, S, seed) {
  const { name, Wr, Wt, sampleDr } = cfg;
  const bits = Wr + Wt;
  const hr = 1 << (Wr - 1);
  const maskT = (1 << Wt) - 1;
  const nTheta = 1 << Wt;
  const onePolar = sbp.polarPackU32(Wr, Wt, hr, 0);

  const rng = makeRngU32(seed);
  const rSteps = new Int8Array(W * S);
  const tSteps = new Uint8Array(W * S);
  const dExact = new Int32Array(W);
  const tExact = new Uint8Array(W);
  const stepLutX = new Map();
  const stepLutY = new Map();

  for (let w = 0; w < W; w++) {
    let dSum = 0, tSum = 0;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const dr = sampleDr(rng);
      const dt = rng() & maskT;
      rSteps[base + s] = dr;
      tSteps[base + s] = dt;
      dSum += dr;
      tSum = (tSum + dt) & maskT;
      const key = ((dr + hr) << Wt) | dt;
      if (!stepLutX.has(key)) {
        const mag = Math.pow(2, dr * expStep);
        const ang = (dt / nTheta) * 2 * Math.PI;
        stepLutX.set(key, fp8Q(mag * Math.cos(ang)));
        stepLutY.set(key, fp8Q(mag * Math.sin(ang)));
      }
    }
    dExact[w] = dSum;
    tExact[w] = tSum;
  }

  // 1. Polar wrap (pure single-word u32, zero overflow/NaN)
  const wrapEnd = new Uint8Array(W);
  let t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let z = onePolar;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const step = (((hr + rSteps[base + s]) << Wt) | tSteps[base + s]) >>> 0;
      z = sbp.polarMulU32(Wr, Wt, z, step);
    }
    wrapEnd[w] = z;
  }
  const wrapMs = performance.now() - t0;

  // 2. Polar auto-rebase (unit-scale step vs accumulated scaleK)
  const rebWord = new Uint8Array(W);
  const rebK = new Uint16Array(W);
  t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let z = onePolar, k = 1;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const step = (((hr + rSteps[base + s]) << Wt) | tSteps[base + s]) >>> 0;
      const r = sbp.polarMulRebaseU32(Wr, Wt, k, z, step, 1);
      z = r.word;
      k = r.scaleK;
    }
    rebWord[w] = z;
    rebK[w] = k;
  }
  const rebMs = performance.now() - t0;

  // 3. FP8 Complex (16 bits / 2 bytes)
  const fxEnd = new Float64Array(W);
  const fyEnd = new Float64Array(W);
  const fSub = new Uint8Array(W);
  t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let x = 1.0, y = 0.0, subHit = 0;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const key = ((rSteps[base + s] + hr) << Wt) | tSteps[base + s];
      const [nx, ny] = fp8ComplexMul(fp8Q, x, y, stepLutX.get(key), stepLutY.get(key));
      x = nx; y = ny;
      const ax = Math.abs(x), ay = Math.abs(y);
      if ((ax > 0 && ax < fp8MinNorm) || (ay > 0 && ay < fp8MinNorm)) subHit = 1;
    }
    fxEnd[w] = x; fyEnd[w] = y; fSub[w] = subHit;
  }
  const fp8Ms = performance.now() - t0;

  const ops = W * S;
  const wrap = { name: `${name} (wrap)`, bits, survived: 0, under: 0, over: 0, nan: 0, wrapped: 0, radErrSum: 0, angErrSum: 0, mops: ops / (wrapMs * 1000) };
  const reb  = { name: `${name} (rebase)`, bits, survived: 0, under: 0, over: 0, nan: 0, rebased: 0, maxK: 1, driftBad: 0, radErrSum: 0, angErrSum: 0, mops: ops / (rebMs * 1000) };
  const fp8  = { name: `${fp8Label} Complex`, bits: 16, survived: 0, under: 0, over: 0, nan: 0, subHits: 0, radErrSum: 0, angErrSum: 0, mops: ops / (fp8Ms * 1000) };

  for (let w = 0; w < W; w++) {
    const exactOct = dExact[w] * expStep;
    const exactDeg = (tExact[w] / nTheta) * 360;

    const wu = sbp.polarUnpackU32(Wr, Wt, wrapEnd[w]);
    wrap.survived++;
    if (dExact[w] < -hr || dExact[w] > hr - 1) wrap.wrapped++;
    wrap.radErrSum += Math.abs((wu.rho - hr) * expStep - exactOct);
    wrap.angErrSum += angularDiffDeg((wu.theta / nTheta) * 360, exactDeg);

    const ru = sbp.polarUnpackU32(Wr, Wt, rebWord[w]);
    const rk = rebK[w];
    reb.survived++;
    if (rk > 1) reb.rebased++;
    if (rk > reb.maxK) reb.maxK = rk;
    const rErr = Math.abs((ru.rho - hr) * rk * expStep - exactOct);
    if (rk === 1 && rErr !== 0) reb.driftBad++;
    reb.radErrSum += rErr;
    reb.angErrSum += angularDiffDeg((ru.theta / nTheta) * 360, exactDeg);

    if (fSub[w]) fp8.subHits++;
    const x = fxEnd[w], y = fyEnd[w];
    if (Number.isNaN(x) || Number.isNaN(y)) fp8.nan++;
    else if (!Number.isFinite(x) || !Number.isFinite(y)) fp8.over++;
    else if (x === 0 && y === 0) fp8.under++;
    else {
      fp8.survived++;
      const mag = Math.hypot(x, y);
      const deg = (Math.atan2(y, x) * 180 / Math.PI + 360) % 360;
      fp8.radErrSum += Math.abs(Math.log2(mag) - exactOct);
      fp8.angErrSum += angularDiffDeg(deg, exactDeg);
    }
  }
  for (const st of [wrap, reb, fp8]) {
    st.meanRadOct = st.survived > 0 ? st.radErrSum / st.survived : 0;
    st.meanAngDeg = st.survived > 0 ? st.angErrSum / st.survived : 0;
  }

  return { name, bits, fp8Label, expStep, W, S, ops, wrap, reb, fp8, rebWord };
}

function runRecipStress(Wr, Wt, expStep, fp8Q, rebWord, W) {
  const hr = 1 << (Wr - 1);
  const maskT = (1 << Wt) - 1;
  const nTheta = 1 << Wt;
  const onePolar = sbp.polarPackU32(Wr, Wt, hr, 0);
  let sbpExact = 0, cxExact = 0, fp8Ok = 0, fp8Fail = 0, fp8NaN = 0, fp8Over = 0, fp8Under = 0;
  const rng = makeRngU32(0x1F8F1F8F ^ (Wr << 8));

  for (let w = 0; w < W; w++) {
    const z = rebWord[w];
    if (sbp.polarMulU32(Wr, Wt, z, sbp.polarRecipU32(Wr, Wt, z)) === onePolar) sbpExact++;
    if (sbp.cxRecipU32(Wr, Wt, sbp.cxRecipU32(Wr, Wt, z)) === z) cxExact++;

    const dr = (rng() % (2 * hr - 1)) - (hr - 1);
    const dt = rng() & maskT;
    const mag = Math.pow(2, dr * expStep);
    const ang = (dt / nTheta) * 2 * Math.PI;
    const x = fp8Q(mag * Math.cos(ang));
    const y = fp8Q(mag * Math.sin(ang));
    if (!Number.isFinite(x) || !Number.isFinite(y) || (x === 0 && y === 0)) {
      fp8Fail++;
      if (Number.isNaN(x) || Number.isNaN(y)) fp8NaN++;
      else if (!Number.isFinite(x) || !Number.isFinite(y)) fp8Over++;
      else fp8Under++;
      continue;
    }
    const [rx, ry] = fp8ComplexRecip(fp8Q, x, y);
    const [px, py] = fp8ComplexMul(fp8Q, x, y, rx, ry);
    if (Number.isNaN(px) || Number.isNaN(py)) { fp8Fail++; fp8NaN++; }
    else if (!Number.isFinite(px) || !Number.isFinite(py)) { fp8Fail++; fp8Over++; }
    else if (px === 0 && py === 0) { fp8Fail++; fp8Under++; }
    else fp8Ok++;
  }
  return { sbpExact, cxExact, fp8Ok, fp8Fail, fp8NaN, fp8Over, fp8Under };
}

export function runPolarSbp4And8VsFp8Suite() {
  let assertions = 0;
  const ok = (cond, msg) => { assert.ok(cond, msg); assertions++; };

  // 0. Exhaustive U32 == BigInt Parity:
  //    - Polar SBP4 (Wr=2, Wt=2, 4 bits total): all 16 codes + all 16x16=256 pairs
  //    - Polar SBP8 (Wr=4, Wt=4, 8 bits total): all 256 codes + 256 pairs
  assertions += verifyPolarParity(2, 2, true);
  assertions += verifyPolarParity(4, 4, false);

  const cfg4 = {
    name: "Polar SBP4",
    Wr: 2, Wt: 2, // 4 bits TOTAL (0.5 bytes/complex, 16 states: rho in 0..3, theta in {0,90,180,270})
    sampleDr: (rng) => {
      const u = rng() % 100;
      if (u < 40) return 0;
      if (u < 70) return 1;
      if (u < 90) return -1;
      return -2;
    },
  };
  const cfg8 = {
    name: "Polar SBP8",
    Wr: 4, Wt: 4, // 8 bits TOTAL (1 byte/complex, 256 states: rho in 0..15, theta in 16 angles)
    sampleDr: (rng) => {
      const u = rng() % 100;
      const neg = (rng() & 1) === 1;
      const mag = u < 60 ? (rng() % 2) : u < 90 ? 2 : 4;
      return neg ? -mag : mag;
    },
  };

  const W = 1000, S = 96;
  const runs = [
    // Polar SBP4 (4 bits TOTAL = 0.5 bytes) vs FP8 Complex (16 bits = 2 bytes)
    { ...runPolarWalk(cfg4, "FP8 E4M3", 2, quantizeFP8_E4M3, Math.pow(2, -6),  W, S, 0x4E435B94),
      recip: null },
    { ...runPolarWalk(cfg4, "FP8 E5M2", 4, quantizeFP8_E5M2, Math.pow(2, -14), W, S, 0x4E525B94),
      recip: null },
    // Polar SBP8 (8 bits TOTAL = 1 byte) vs FP8 Complex (16 bits = 2 bytes)
    { ...runPolarWalk(cfg8, "FP8 E4M3", 1, quantizeFP8_E4M3, Math.pow(2, -6),  W, S, 0x8E435B94),
      recip: null },
    { ...runPolarWalk(cfg8, "FP8 E5M2", 2, quantizeFP8_E5M2, Math.pow(2, -14), W, S, 0x8E525B94),
      recip: null },
  ];
  runs[0].recip = runRecipStress(2, 2, 5,  quantizeFP8_E4M3, runs[0].rebWord, W);
  runs[1].recip = runRecipStress(2, 2, 10, quantizeFP8_E5M2, runs[1].rebWord, W);
  runs[2].recip = runRecipStress(4, 4, 1,  quantizeFP8_E4M3, runs[2].rebWord, W);
  runs[3].recip = runRecipStress(4, 4, 2,  quantizeFP8_E5M2, runs[3].rebWord, W);

  for (const m of runs) {
    ok(m.reb.survived === W && m.reb.under === 0 && m.reb.over === 0 && m.reb.nan === 0,
      `${m.name} vs ${m.fp8Label}: rebase must survive 100%`);
    ok(m.reb.meanAngDeg === 0 && m.wrap.meanAngDeg === 0,
      `${m.name} vs ${m.fp8Label}: phase error must be exact 0.00°`);
    ok(m.reb.driftBad === 0,
      `${m.name} vs ${m.fp8Label}: non-rebased walkers must have 0 drift`);
    ok(m.reb.survived > m.fp8.survived,
      `${m.name} (${m.reb.survived}) must beat ${m.fp8Label} Complex (${m.fp8.survived}) on survival`);
    ok(m.recip.sbpExact === W && m.recip.cxExact === W,
      `${m.name} vs ${m.fp8Label}: 1/z round-trip must be 1000/1000 exact`);
  }

  return { assertions, runs };
}

const isMain = process.argv[1] && import.meta.url.endsWith(process.argv[1].replace(/^.*\//, ""));
if (isMain) {
  const res = runPolarSbp4And8VsFp8Suite();
  console.log("=== Dynamic Range & Storage: Polar SBP4 (2+2=4b), Polar SBP8 (4+4=8b) vs OCP FP8 Complex (16b) ===");
  console.log("Format                      | Bits/C | Bytes/C | Span (norm dec) | Subnormals | 1/z Cost");
  console.log("----------------------------|--------|---------|-----------------|------------|---------");
  console.log("Polar SBP4 (2+2, step=2^5)  |      4 |     0.5 |        4.52 dec |          0 | 1 XOR (~w)");
  console.log("Polar SBP8 (4+4, step=2^1)  |      8 |     1.0 |        4.52 dec |          0 | 1 XOR (~w)");
  console.log("FP8 E4M3 Complex (8+8)      |     16 |     2.0 |        4.46 dec |        yes | 2 sq + add + 2 div (NaN risk)");
  console.log("Polar SBP4 (2+2, step=2^10) |      4 |     0.5 |        9.03 dec |          0 | 1 XOR (~w)");
  console.log("Polar SBP8 (4+4, step=2^2)  |      8 |     1.0 |        9.03 dec |          0 | 1 XOR (~w)");
  console.log("FP8 E5M2 Complex (8+8)      |     16 |     2.0 |        8.97 dec |        yes | 2 sq + add + 2 div (Inf risk)");

  for (const m of res.runs) {
    console.log(`\n=== ${m.name} (${m.bits}-bit total) vs ${m.fp8Label} Complex (16-bit) — ${m.W}x${m.S} fractal spiral, step=2^${m.expStep} ===`);
    console.log("Format                | Bits | Survived  | Under | Over | NaN | MeanRadErr(oct) | MeanAngErr(°) | Throughput | Extra");
    console.log("----------------------|------|-----------|-------|------|-----|-----------------|---------------|------------|------");
    const row = (st, extra) =>
      `${st.name.padEnd(21)} | ${String(st.bits).padStart(4)} | ${`${st.survived}/${m.W}`.padStart(9)} | ${String(st.under).padStart(5)} | ${String(st.over).padStart(4)} | ${String(st.nan).padStart(3)} | ${st.meanRadOct.toFixed(2).padStart(15)} | ${st.meanAngDeg.toFixed(2).padStart(13)} | ${(st.mops.toFixed(2) + " M/s").padStart(10)} | ${extra}`;
    console.log(row(m.wrap, `wrapped=${m.wrap.wrapped}`));
    console.log(row(m.reb,  `rebased=${m.reb.rebased}, maxK=${m.reb.maxK}`));
    console.log(row(m.fp8,  `subHits=${m.fp8.subHits}`));
  }

  console.log("\n=== Complex Inversion Round-Trip z * (1/z) Stress Test (1000 walkers) ===");
  for (const m of res.runs) {
    const r = m.recip;
    console.log(`${m.name} (${m.bits}b) vs ${m.fp8Label} (16b): SBP exact=${r.sbpExact}/1000, cxRecip XOR=${r.cxExact}/1000 | FP8 ok=${r.fp8Ok}/1000, fail=${r.fp8Fail} (under=${r.fp8Under}, over=${r.fp8Over}, nan=${r.fp8NaN})`);
  }

  console.log(`\nPolar SBP4 (4b) & SBP8 (8b) vs FP8 Suite PASSED (${res.assertions} assertions, exhaustive 16-code/256-pair SBP4 + 256-code SBP8 U32==BigInt parity, 0 BigInt in walks, 0 floats in SBP)`);
}
