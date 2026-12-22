/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * Shared JS benchmark & test harness for SBP verification suites.
 *
 * - Pure 32-bit helpers (makeRngU32, popcount32) use zero BigInt and zero floats.
 * - Polar/complex walk helpers use only sdk/js/sbp.js primitives (zero reinvented
 *   SBP ops, zero BigInt for < 32-bit widths, zero floats inside SBP arithmetic).
 * - FP quantizer comparators (fpComplexMul, fpComplexRecip, angularDiffDeg) sit
 *   strictly at the IEEE/FP8 comparator boundary.
 */
import * as sbp from "./js/sbp.js";

/** Pure 32-bit unsigned PRNG (mulberry32 — zero BigInt). */
export function makeRngU32(seed = 0x5B98F16C) {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6D2B79F5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return (t ^ (t >>> 14)) >>> 0;
  };
}

/** Exact BigInt absolute value (re-exported from sdk/js/sbp.js). */
export const absBig = sbp.absBig;

/** 32-bit unsigned integer popcount (zero BigInt). */
export function popcount32(x) {
  let v = x >>> 0;
  let c = 0;
  while (v) {
    v &= v - 1;
    c++;
  }
  return c;
}

/** Comparator-only quantized complex multiply. */
export function fpComplexMul(q, x1, y1, x2, y2) {
  return [
    q(q(x1 * x2) - q(y1 * y2)),
    q(q(x1 * y2) + q(y1 * x2)),
  ];
}

/** Comparator-only quantized complex reciprocal. */
export function fpComplexRecip(q, x, y) {
  const n2 = q(q(x * x) + q(y * y));
  return [q(x / n2), q(-y / n2)];
}

/** Shortest angular difference in degrees in [0, 180]. */
export function angularDiffDeg(a, b) {
  const d = Math.abs(a - b) % 360;
  return d > 180 ? 360 - d : d;
}

/** Return true when this module is the CLI entry point. */
export function isCliMain(importMetaUrl) {
  return Boolean(
    typeof process !== "undefined" &&
    Array.isArray(process.argv) &&
    process.argv[1] &&
    importMetaUrl.endsWith(process.argv[1].replace(/^.*\//, ""))
  );
}

function failAssertion(msg) {
  throw new Error(msg || "Assertion failed");
}

function deepEqualValues(a, b) {
  if (Object.is(a, b)) return true;
  if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) return false;
  if (Array.isArray(a) !== Array.isArray(b)) return false;
  const keysA = Object.keys(a);
  const keysB = Object.keys(b);
  if (keysA.length !== keysB.length) return false;
  return keysA.every((k) => Object.prototype.hasOwnProperty.call(b, k) && deepEqualValues(a[k], b[k]));
}

/** Create an assertion tracker with ok, eq, neq, deepEq, add, and count. */
export function createAssertionCounter() {
  let count = 0;
  return {
    ok(cond, msg) {
      if (!cond) failAssertion(msg ?? "Expected truthy value");
      count++;
    },
    eq(actual, expected, msg) {
      if (!Object.is(actual, expected)) {
        failAssertion(msg ? `${msg} (${String(actual)} !== ${String(expected)})` : `Expected ${String(actual)} === ${String(expected)}`);
      }
      count++;
    },
    neq(actual, expected, msg) {
      if (Object.is(actual, expected)) {
        failAssertion(msg ? `${msg} (unexpected ${String(actual)})` : `Expected ${String(actual)} !== ${String(expected)}`);
      }
      count++;
    },
    deepEq(actual, expected, msg) {
      if (!deepEqualValues(actual, expected)) {
        failAssertion(msg ?? "Deep equality assertion failed");
      }
      count++;
    },
    add(n) {
      count += n;
    },
    count() {
      return count;
    },
  };
}

/**
 * Render a pipe-delimited ASCII table.
 * @param {Array<string|{header: string, align?: "left"|"right", minWidth?: number}>} columns
 * @param {Array<Array<unknown>>} rows
 * @returns {string}
 */
export function renderAsciiTable(columns, rows) {
  const specs = columns.map((c) => (typeof c === "string" ? { header: c, align: "left" } : c));
  const widths = specs.map((col, i) => {
    let w = Math.max(col.minWidth ?? 0, col.header.length);
    for (const r of rows) {
      const len = String(r[i] ?? "").length;
      if (len > w) w = len;
    }
    return w;
  });
  const formatCell = (val, width, align) => {
    const s = String(val ?? "");
    return align === "right" ? s.padStart(width) : s.padEnd(width);
  };
  const headerLine = specs.map((col, i) => col.header.padEnd(widths[i])).join(" | ").trimEnd();
  const sepLine = widths.map((w) => "-".repeat(w)).join("-|-");
  const bodyLines = rows.map((r) =>
    specs.map((col, i) => formatCell(r[i], widths[i], col.align)).join(" | ").trimEnd()
  );
  return [headerLine, sepLine, ...bodyLines].join("\n");
}

function allocWordArray(bits, len) {
  return bits <= 8 ? new Uint8Array(len) : new Uint16Array(len);
}

/** Pre-generate polar walk steps, exact integer ground-truth totals, and FP LUTs. */
function setupPolarWalkData({ Wr, Wt, W, S, seed, expStep, sampleDr, comparators }) {
  const hr = 1 << (Wr - 1);
  const maskT = (1 << Wt) - 1;
  const nTheta = 1 << Wt;
  const rng = makeRngU32(seed);
  const packedSteps = allocWordArray(Wr + Wt, W * S);
  const dExact = new Int32Array(W);
  const tExact = new Uint8Array(W);
  const luts = comparators.map(() => ({ x: new Map(), y: new Map() }));

  for (let w = 0; w < W; w++) {
    let dSum = 0;
    let tSum = 0;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const dr = sampleDr(rng);
      const dt = rng() & maskT;
      const step = sbp.polarPackU32(Wr, Wt, hr + dr, dt);
      packedSteps[base + s] = step;
      dSum += dr;
      tSum = (tSum + dt) & maskT;

      if (!luts[0]?.x.has(step)) {
        const mag = Math.pow(2, dr * expStep);
        const ang = (dt / nTheta) * 2 * Math.PI;
        const rx = mag * Math.cos(ang);
        const ry = mag * Math.sin(ang);
        for (let i = 0; i < comparators.length; i++) {
          const q = comparators[i].quantize;
          luts[i].x.set(step, q(rx));
          luts[i].y.set(step, q(ry));
        }
      }
    }
    dExact[w] = dSum;
    tExact[w] = tSum;
  }

  return { packedSteps, dExact, tExact, luts };
}

/** Time pure-u32 wrapping polar multiplication walk via SDK polarMulU32. */
function timePolarWrap(Wr, Wt, W, S, packedSteps) {
  const hr = 1 << (Wr - 1);
  const onePolar = sbp.polarPackU32(Wr, Wt, hr, 0);
  const wrapEnd = allocWordArray(Wr + Wt, W);
  const t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let z = onePolar;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      z = sbp.polarMulU32(Wr, Wt, z, packedSteps[base + s]);
    }
    wrapEnd[w] = z;
  }
  return { wrapEnd, wrapMs: performance.now() - t0 };
}

/** Time pure-u32 auto-rebasing polar multiplication walk via SDK polarMulRebaseU32. */
function timePolarRebase(Wr, Wt, W, S, packedSteps) {
  const hr = 1 << (Wr - 1);
  const onePolar = sbp.polarPackU32(Wr, Wt, hr, 0);
  const rebWord = allocWordArray(Wr + Wt, W);
  const rebK = new Uint16Array(W);
  const t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let z = onePolar;
    let k = 1;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const r = sbp.polarMulRebaseU32(Wr, Wt, k, z, packedSteps[base + s], 1);
      z = r.word;
      k = r.scaleK;
    }
    rebWord[w] = z;
    rebK[w] = k;
  }
  return { rebWord, rebK, rebMs: performance.now() - t0 };
}

/** Time comparator floating-point complex multiplication walk. */
function timeFpComplex(W, S, packedSteps, cmp, lut) {
  const xEnd = new Float64Array(W);
  const yEnd = new Float64Array(W);
  const subHits = new Uint8Array(W);
  const { quantize, minNorm } = cmp;
  const t0 = performance.now();
  for (let w = 0; w < W; w++) {
    let x = 1.0;
    let y = 0.0;
    let sub = 0;
    const base = w * S;
    for (let s = 0; s < S; s++) {
      const key = packedSteps[base + s];
      [x, y] = fpComplexMul(quantize, x, y, lut.x.get(key), lut.y.get(key));
      const ax = Math.abs(x);
      const ay = Math.abs(y);
      if ((ax > 0 && ax < minNorm) || (ay > 0 && ay < minNorm)) sub = 1;
    }
    xEnd[w] = x;
    yEnd[w] = y;
    subHits[w] = sub;
  }
  return { xEnd, yEnd, subHits, ms: performance.now() - t0 };
}

function scoreFpComparator(st, x, y, sub, exactOct, exactDeg) {
  if (sub) st.subHits++;
  if (Number.isNaN(x) || Number.isNaN(y)) st.nan++;
  else if (!Number.isFinite(x) || !Number.isFinite(y)) st.over++;
  else if (x === 0 && y === 0) st.under++;
  else {
    st.survived++;
    st.radErrSum += Math.abs(Math.log2(Math.hypot(x, y)) - exactOct);
    st.angErrSum += angularDiffDeg((Math.atan2(y, x) * 180 / Math.PI + 360) % 360, exactDeg);
  }
}

/** Score wrap, rebase, and FP comparator walks against exact integer ground truth. */
function scorePolarWalk({
  name, wrapLabel, rebLabel, Wr, Wt, W, ops, expStep,
  dExact, tExact, wrapEnd, wrapMs, rebWord, rebK, rebMs,
  comparators, fpRuns,
}) {
  const bits = Wr + Wt;
  const hr = 1 << (Wr - 1);
  const nTheta = 1 << Wt;
  const wrap = {
    name: wrapLabel ?? `${name} (wrap)`, bits,
    survived: 0, under: 0, over: 0, nan: 0, wrapped: 0,
    radErrSum: 0, angErrSum: 0, mops: ops / (wrapMs * 1000),
  };
  const reb = {
    name: rebLabel ?? `${name} (rebase)`, bits,
    survived: 0, under: 0, over: 0, nan: 0, rebased: 0, maxK: 1, driftBad: 0,
    radErrSum: 0, angErrSum: 0, mops: ops / (rebMs * 1000),
  };
  const cmpStats = comparators.map((c, idx) => ({
    key: c.key, name: c.name, bits: c.bits,
    survived: 0, under: 0, over: 0, nan: 0, subHits: 0,
    radErrSum: 0, angErrSum: 0, mops: ops / (fpRuns[idx].ms * 1000),
  }));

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

    for (let i = 0; i < cmpStats.length; i++) {
      const fr = fpRuns[i];
      scoreFpComparator(cmpStats[i], fr.xEnd[w], fr.yEnd[w], fr.subHits[w], exactOct, exactDeg);
    }
  }

  for (const st of [wrap, reb, ...cmpStats]) {
    st.meanRadOct = st.survived > 0 ? st.radErrSum / st.survived : 0;
    st.meanAngDeg = st.survived > 0 ? st.angErrSum / st.survived : 0;
  }

  const byKey = Object.fromEntries(cmpStats.map((st) => [st.key, st]));
  return { wrap, reb, comparators: cmpStats, byKey };
}

/**
 * Parameterized complex polar walk runner comparing pure-u32 Polar/Complex SBP
 * (wrap and auto-rebase) against one or more floating-point complex comparators.
 */
export function runComplexPolarWalk(opts) {
  const { name, Wr, Wt, expStep, W, S, comparators } = opts;
  const setup = setupPolarWalkData(opts);
  const { wrapEnd, wrapMs } = timePolarWrap(Wr, Wt, W, S, setup.packedSteps);
  const { rebWord, rebK, rebMs } = timePolarRebase(Wr, Wt, W, S, setup.packedSteps);
  const fpRuns = comparators.map((cmp, idx) =>
    timeFpComplex(W, S, setup.packedSteps, cmp, setup.luts[idx])
  );
  const ops = W * S;
  const scored = scorePolarWalk({
    ...opts, ops, ...setup, wrapEnd, wrapMs, rebWord, rebK, rebMs, fpRuns,
  });
  return { name, bits: Wr + Wt, expStep, W, S, ops, ...scored, rebWord };
}

function classifyFpRecipCheck(st, q, x, y) {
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
}

/**
 * Parameterized complex inversion z * (1/z) stress test for Polar/Complex SBP vs FP comparators.
 */
export function runPolarInversionStress({ label, Wr, Wt, expStep, words, W, seed, comparators }) {
  const hr = 1 << (Wr - 1);
  const maskT = (1 << Wt) - 1;
  const nTheta = 1 << Wt;
  const onePolar = sbp.polarPackU32(Wr, Wt, hr, 0);
  const rng = makeRngU32(seed);
  let polarExact = 0;
  let cxExact = 0;
  const cmpStats = comparators.map((c) => ({ key: c.key, ok: 0, fail: 0, under: 0, over: 0, nan: 0 }));

  for (let w = 0; w < W; w++) {
    const z = words[w];
    if (sbp.polarMulU32(Wr, Wt, z, sbp.polarRecipU32(Wr, Wt, z)) === onePolar) polarExact++;
    if (sbp.cxRecipU32(Wr, Wt, sbp.cxRecipU32(Wr, Wt, z)) === z) cxExact++;

    const dr = (rng() % (2 * hr - 1)) - (hr - 1);
    const dt = rng() & maskT;
    const mag = Math.pow(2, dr * expStep);
    const ang = (dt / nTheta) * 2 * Math.PI;
    const rx = mag * Math.cos(ang);
    const ry = mag * Math.sin(ang);
    for (let i = 0; i < comparators.length; i++) {
      const q = comparators[i].quantize;
      classifyFpRecipCheck(cmpStats[i], q, q(rx), q(ry));
    }
  }

  return {
    label,
    expStep,
    polarExact,
    cxExact,
    comparators: cmpStats,
    byKey: Object.fromEntries(cmpStats.map((st) => [st.key, st])),
  };
}

/** Shared assertion checks for a complex polar walk result. */
export function assertComplexWalkInvariants(ok, run, label) {
  const { W, wrap, reb, comparators } = run;
  ok(reb.survived === W && reb.under === 0 && reb.over === 0 && reb.nan === 0,
    `${label}: rebase must survive 100%`);
  ok(reb.meanAngDeg === 0 && wrap.meanAngDeg === 0,
    `${label}: phase error must be exact 0.00°`);
  ok(reb.driftBad === 0,
    `${label}: non-rebased walkers must have 0 drift`);
  for (const cmp of comparators) {
    ok(reb.survived > cmp.survived,
      `${label}: SBP (${reb.survived}) must beat ${cmp.name} (${cmp.survived}) on survival`);
  }
}

export const COMPLEX_WALK_COLUMNS = [
  "Format",
  { header: "Bits", align: "right" },
  { header: "Survived", align: "right" },
  { header: "Under", align: "right" },
  { header: "Over", align: "right" },
  { header: "NaN", align: "right" },
  { header: "MeanRadErr(oct)", align: "right" },
  { header: "MeanAngErr(°)", align: "right" },
  { header: "Throughput", align: "right" },
  "Extra",
];

/** Format rows for a complex polar walk result using COMPLEX_WALK_COLUMNS. */
export function formatComplexWalkRows(run) {
  const row = (st, extra) => [
    st.name,
    st.bits,
    `${st.survived}/${run.W}`,
    st.under,
    st.over,
    st.nan,
    st.meanRadOct.toFixed(2),
    st.meanAngDeg.toFixed(2),
    `${st.mops.toFixed(2)} M/s`,
    extra,
  ];
  return [
    row(run.wrap, `wrapped=${run.wrap.wrapped}`),
    row(run.reb, `rebased=${run.reb.rebased}, maxK=${run.reb.maxK}`),
    ...run.comparators.map((c) => row(c, `subHits=${c.subHits}`)),
  ];
}
