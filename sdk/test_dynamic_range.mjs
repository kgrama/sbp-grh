#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * SBP 4-to-64-bit SBP-Native Dynamic Range, Two-Domain Numerics & BigInt Verification Suite.
 * Zero floats are used in ANY SBP numerical check: all dynamic-range spans, uniform steps,
 * two-domain arithmetic, auto-rebasing chains, cross-format/base conversions, and 64-bit
 * polar/complex cylinder laws are verified in exact BigInt using the SDK's own API.
 */
import * as sbp from "./js/sbp.js";
import {
  absBig,
  renderAsciiTable,
  isCliMain,
  createAssertionCounter,
} from "./test_helpers.mjs";

const ceilDiv = (a, b) => (a + b - 1n) / b;

// Scaled integer log10 bounds (log10(e) ≈ 0.4342944819032518, scaled by 10^15)
const LOG10E_NUM = 4342944819032518n;
const LOG10E_DEN = 10000000000000000n;
const fmtScaled100 = (num, den) => {
  const s = (num * 100n) / den;
  const neg = s < 0n;
  const a = absBig(s);
  return `${neg ? "-" : "+"}${a / 100n}.${String(a % 100n).padStart(2, "0")}`;
};

function verifyPresetDynamicRangeAndOps(ok, f) {
  const dMin = f.smallestPos - f.one;
  const dMax = f.largestPos - f.one;
  ok(dMin === -(f.quarter * f.rdx), `${f.name} dMin exact`);
  ok(dMax === f.quarter * f.rdx - 3n, `${f.name} dMax exact`);
  ok(dMax - dMin === f.largestPos - f.smallestPos, `${f.name} span exact`);

  // Zero subnormal cliff — 100% SBP-native (0 floats)
  ok(sbp.unitDiv(f, f.smallestPos + 1n, f.smallestPos).word === f.one + 1n, `${f.name} uniform step at min_pos`);
  ok(sbp.unitDiv(f, f.one + 1n, f.one).word === f.one + 1n, `${f.name} uniform step at 1.0`);
  ok(sbp.unitDiv(f, f.largestPos, f.largestPos - 1n).word === f.one + 1n, `${f.name} uniform step at max_pos`);

  // Geometric domain BigInt homomorphism & auto-rebase checks
  const step = f.rdx > 4n ? f.rdx / 4n : 1n;
  const a = f.one + step;
  const b = f.one - step;
  const prod = sbp.unitMul(f, a, b);
  ok(!prod.rebased && prod.word === f.one, `${f.name} geo a * b == 1.0 exact`);
  const aHi = f.largestPos - (f.quarter > 1n ? step : 0n);
  const recHi = sbp.unitRecip(f, aHi);
  ok(!recHi.rebased ? sbp.unitMul(f, aHi, recHi.word).word === f.one : recHi.scaleFactor >= 2n, `${f.name} geo recip extreme`);
  if (!recHi.rebased) {
    ok(sbp.unitDiv(f, prod.word, b).word === a, `${f.name} geo div inverse exact`);
  }

  const ovf = sbp.unitMul(f, f.largestPos, f.largestPos);
  const dSum = (f.largestPos - f.one) + (f.largestPos - f.one);
  const maxDGeo = f.largestPos - f.one;
  const expKGeo = ceilDiv(dSum, maxDGeo);
  const expDGeo = sbp.roundHalfAway(dSum, expKGeo);
  ok(ovf.rebased && ovf.scaleFactor === expKGeo && ovf.word === ovf.fmt.one + expDGeo, `${f.name} geo auto-rebase BigInt exact`);

  let w = new sbp.SbpWord(f, f.largestPos);
  for (let i = 0; i < 4; i++) {
    w = w.mul(new sbp.SbpWord(f, f.largestPos));
    ok(sbp.classify(w.fmt, w.bits) === "finite_pos", `${f.name} chained mul ${i} finite`);
    ok(w.fmt.base.scaleNum >= 2n, `${f.name} chained mul ${i} rebased`);
  }

  // Offset/linear domain BigInt verification across all 4 sign quadrants + cancellation + auto-rebase
  const mpPos = f.msb;
  const mpNeg = f.msb - 1n;
  const oMaxD = f.largestPos - mpPos;
  const dSmall = oMaxD >= 4n ? oMaxD / 4n : 1n;
  const p1 = mpPos + dSmall;
  const p2 = mpPos + (dSmall > 1n ? dSmall - 1n : 1n);
  const n1 = mpNeg - dSmall;
  const n2 = mpNeg - (dSmall > 1n ? dSmall - 1n : 1n);
  const rp = sbp.logOffsetAdd(f, p1, p2);
  ok(!rp.rebased && rp.word === mpPos + (p1 - mpPos) + (p2 - mpPos), `${f.name} off (+ +) exact`);
  const rn = sbp.logOffsetAdd(f, n1, n2);
  ok(!rn.rebased && rn.word === mpNeg - (mpNeg - n1) - (mpNeg - n2), `${f.name} off (- -) exact`);
  const rposWin = sbp.logOffsetAdd(f, p1, n2);
  ok(!rposWin.rebased && rposWin.word === (p1 === sbp.sbpNeg(f, n2) ? f.zero : mpPos + (p1 - mpPos) - (mpNeg - n2)), `${f.name} off (+ -) pos win exact`);
  const rnegWin = sbp.logOffsetAdd(f, p2, n1);
  ok(!rnegWin.rebased && rnegWin.word === (p2 === sbp.sbpNeg(f, n1) ? f.zero : mpNeg - (mpNeg - n1) + (p2 - mpPos)), `${f.name} off (+ -) neg win exact`);
  ok(sbp.logOffsetAdd(f, p1, sbp.sbpNeg(f, p1)).word === f.zero, `${f.name} off cancellation exact`);
  const oOvf = sbp.logOffsetAdd(f, f.largestPos, f.largestPos);
  const dOffSum = 2n * oMaxD;
  const expKOff = ceilDiv(dOffSum, oMaxD);
  ok(oOvf.rebased && oOvf.scaleFactor === expKOff && oOvf.word === mpPos + sbp.roundHalfAway(dOffSum, expKOff), `${f.name} off auto-rebase BigInt exact`);

  return {
    name: f.name,
    split: `${f.idxBits}:${f.linBits}`,
    log10MinNum: dMin * LOG10E_NUM,
    log10MaxNum: dMax * LOG10E_NUM,
    den: f.rdx * LOG10E_DEN,
    dMin,
    dMax,
    rdx: f.rdx,
  };
}

function verifyCoverageInequalities(ok, rows) {
  const byName = Object.fromEntries(rows.map((r) => [r.name, r]));
  const r32 = byName.SBP32, r48 = byName.SBP48, r64 = byName.SBP64;
  ok(r32.dMin / r32.rdx < -104n && r32.dMax / r32.rdx > 89n, "SBP32 exceeds IEEE f32 range (exact BigInt)");
  ok(r48.dMin / r48.rdx <= -1024n && r48.dMax / r48.rdx >= 1023n, "SBP48 exceeds IEEE f64 range (exact BigInt)");
  ok(r64.dMin / r64.rdx <= -16384n && r64.dMax / r64.rdx >= 16383n, "SBP64 exceeds IEEE f64 range by >22x (exact BigInt)");
}

function verifyCrossBaseConversions(ok, presetNames) {
  const testBases = [sbp.BASES.E, sbp.BASES.TWO, sbp.BASES.TEN, sbp.BASES.PHI, sbp.BASES.ALPHA];
  for (const bFrom of testBases) {
    for (const bTo of [sbp.BASES.E, sbp.BASES.TWO, sbp.BASES.ALPHA]) {
      for (const n1 of presetNames) {
        const f1 = sbp.makeFormat(n1, bFrom);
        const d = f1.one + (f1.rdx > 4n ? 3n : 1n);
        for (const n2 of presetNames) {
          const f2 = sbp.makeFormat(n2, bTo);
          const wOut = sbp.convertFormat(f1, f2, d);
          const mn = Math.min(f1.linBits, f2.linBits);
          const rTo = 1n << BigInt(f2.linBits - mn);
          const rFrom = 1n << BigInt(f1.linBits - mn);
          const dIn = d - f1.one;
          const sNum = absBig(f1.base.scaleNum) * absBig(f2.base.scaleDen);
          const sDen = absBig(f1.base.scaleDen) * absBig(f2.base.scaleNum);
          const dNeg = (dIn < 0n) !== ((f1.base.scaleNum < 0n) !== (f2.base.scaleNum < 0n));
          const mag = sbp.roundHalfAway(absBig(dIn) * rTo * sNum, rFrom * sDen);
          const target = f2.one + (dIn === 0n ? 0n : (dNeg ? -mag : mag));
          const inv = f2.base.scaleNum < 0n;
          const exp = target < f2.smallestPos ? (inv ? f2.posInf : f2.zero) : (target > f2.largestPos ? (inv ? f2.zero : f2.posInf) : target);
          ok(wOut === exp, `convertFormat ${f1.name}/${bFrom.name} -> ${f2.name}/${bTo.name} BigInt exact`);

          const dOff = f1.rdx > 4n ? 3n : 1n;
          const wOffOut = sbp.convertOffsetFormat(f1, f2, f1.msb + dOff);
          const offFlip = (f1.base.scaleNum < 0n) !== (f2.base.scaleNum < 0n);
          const dOffTo = sbp.roundHalfAway(dOff * rTo * sNum, rFrom * sDen);
          const maxDOff = f2.largestPos - f2.msb;
          const expOff = dOffTo > maxDOff ? (offFlip ? f2.negInf : f2.posInf) : (offFlip ? ((f2.msb - 1n) - dOffTo) : (f2.msb + dOffTo));
          ok(wOffOut === expOff, `convertOffsetFormat ${f1.name}/${bFrom.name} -> ${f2.name}/${bTo.name} BigInt exact`);
        }
      }
    }
  }

  for (const b of Object.values(sbp.BASES)) {
    const f64b = sbp.makeFormat("SBP64", b);
    const probes = [f64b.one - (f64b.rdx / 3n), f64b.one + 1234567890123n, f64b.one + (f64b.rdx * 3n) / 7n];
    for (const wRef of probes) {
      for (const n of presetNames) {
        const fP = sbp.makeFormat(n, b);
        const wN = sbp.convertFormat(f64b, fP, wRef);
        if (sbp.classify(fP, wN) === "finite_pos") {
          const wBack = sbp.convertFormat(fP, f64b, wN);
          ok(2n * absBig(wBack - wRef) <= (1n << BigInt(48 - fP.linBits)), `${n}/${b.name} narrow->lift half-ULP BigInt exact`);
        }
      }
    }
  }
}

function verifyPolar64Cylinder(ok) {
  const Hr = 1n << 31n;
  const z1 = sbp.polarPack(32, 32, Hr + 987654321n, 0x12345678n);
  const z2 = sbp.polarPack(32, 32, Hr - 123456789n, 0x87654321n);
  const zOne = sbp.polarPack(32, 32, Hr, 0n);
  ok(sbp.polarDiv(32, 32, sbp.polarMul(32, 32, z1, z2), z2) === z1, "polar64 mul/div inverse");
  ok(sbp.polarMul(32, 32, z1, sbp.polarRecip(32, 32, z1)) === zOne, "polar64 z * recip(z) == (Hr,0)");
  ok(sbp.polarSub(32, 32, sbp.polarAdd(32, 32, z1, z2), z2) === z1, "polar64 add/sub inverse");
  ok(sbp.polarConj(32, 32, sbp.polarConj(32, 32, z1)) === z1, "polar64 conj involutive");
  ok(sbp.cxRecip(32, 32, sbp.cxRecip(32, 32, z1)) === z1, "cx64 recip involutive");
  ok(sbp.cxConj(32, 32, sbp.cxConj(32, 32, z1)) === z1, "cx64 conj involutive");
  ok(sbp.cxRot90(32, 32, sbp.cxRot90(32, 32, z1)) === sbp.cxNeg(32, 32, z1), "cx64 rot90^2 == neg");
}

export function runDynamicRangeSuite() {
  const tracker = createAssertionCounter();
  const presetNames = Object.keys(sbp.PRESETS);
  const rows = presetNames.map((n) => verifyPresetDynamicRangeAndOps(tracker.ok, sbp.makeFormat(n, sbp.BASES.E)));
  verifyCoverageInequalities(tracker.ok, rows);
  verifyCrossBaseConversions(tracker.ok, presetNames);
  verifyPolar64Cylinder(tracker.ok);
  return { checks: tracker.count(), rows };
}

function printDynamicRangeReport(res) {
  const cols = [
    "Preset",
    "Split",
    { header: "min_pos (10^x)", align: "right" },
    { header: "max_pos (10^x)", align: "right" },
    { header: "Span (decades)", align: "right" },
    "Uniform Step Ratio",
  ];
  const tableRows = res.rows.map((r) => [
    r.name,
    r.split,
    fmtScaled100(r.log10MinNum, r.den),
    fmtScaled100(r.log10MaxNum, r.den),
    fmtScaled100(r.log10MaxNum - r.log10MinNum, r.den),
    "one+1 (0 ULP)",
  ]);
  console.log(renderAsciiTable(cols, tableRows));
  console.log(`\nDynamic Range & BigInt SBP-Native Suite: ${res.checks} assertions PASSED (0 floats, all 7 presets, all 13 bases)`);
}

if (isCliMain(import.meta.url)) {
  printDynamicRangeReport(runDynamicRangeSuite());
}
