/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import * as sbp from "./sbp.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));

// 1. Preset widths & 0xC0..0 / 0x3F..F anchors
const expectedOne = {
  SBP4:  0xCn,
  SBP6:  0x30n,
  SBP8:  0xC0n,
  SBP16: 0xC000n,
  SBP32: 0xC0000000n,
  SBP48: 0xC00000000000n,
  SBP64: 0xC000000000000000n,
};

for (const [name, expOne] of Object.entries(expectedOne)) {
  const fmt = sbp.makeFormat(name);
  assert.equal(fmt.one, expOne, `${name} one anchor`);
  assert.equal(sbp.sbpNeg(fmt, fmt.zero), fmt.zero, `${name} neg(0)=0`);
  assert.equal(sbp.sbpNeg(fmt, fmt.nan), fmt.nan, `${name} neg(NaN)=NaN`);
  assert.equal(sbp.sbpNeg(fmt, fmt.one), fmt.negOne, `${name} neg(1)=-1`);
  assert.equal(sbp.sbpNeg(fmt, fmt.negOne), fmt.one, `${name} neg(-1)=1`);
  assert.equal(sbp.classify(fmt, fmt.zero), "zero");
  assert.equal(sbp.classify(fmt, fmt.negInf), "neg_inf");
  assert.equal(sbp.classify(fmt, fmt.posInf), "pos_inf");
  assert.equal(sbp.classify(fmt, fmt.nan), "nan");
  assert.equal(sbp.classify(fmt, fmt.one), "finite_pos");
  assert.equal(sbp.classify(fmt, fmt.negOne), "finite_neg");

  // Signed & auto-rebasing unitMul / unitDiv / unitRecip
  const a = sbp.packWord(fmt, fmt.half + fmt.quarter, 0n); // 1.0
  const b = fmt.one + 1n; // 1.0 + 1 ULP (fits in all presets including SBP4 where largestPos = 13)
  const prod = sbp.unitMul(fmt, a, b);
  assert.equal(prod.word, b, `${name} 1.0 * b = b`);
  assert.equal(prod.rebased, false);
  const quot = sbp.unitDiv(prod.fmt, prod.word, b);
  assert.equal(quot.word, a, `${name} unitMul/unitDiv cancel`);

  // Negative multiplication: (-1.0) * b == -b, (-1.0) * (-1.0) == +1.0
  const negProd = sbp.unitMul(fmt, fmt.negOne, b);
  assert.equal(negProd.word, sbp.sbpNeg(fmt, b), `${name} (-1)*b = -b`);
  const negNeg = sbp.unitMul(fmt, fmt.negOne, fmt.negOne);
  assert.equal(negNeg.word, fmt.one, `${name} (-1)*(-1) = +1`);

  // Sentinel safety on unitMul / unitDiv
  assert.equal(sbp.unitMul(fmt, fmt.zero, b).word, fmt.zero);
  assert.equal(sbp.unitMul(fmt, fmt.zero, fmt.posInf).word, fmt.nan);
  assert.equal(sbp.unitMul(fmt, fmt.negOne, fmt.posInf).word, fmt.negInf);
  assert.equal(sbp.unitDiv(fmt, b, fmt.zero).word, fmt.posInf);
  assert.equal(sbp.unitDiv(fmt, fmt.negOne, fmt.zero).word, fmt.negInf);
  assert.equal(sbp.unitDiv(fmt, fmt.zero, fmt.zero).word, fmt.nan);

  // Virtual sign-mirror logOffsetAdd / logOffsetSub (P00F vadd + auto-rebase)
  const s1 = fmt.msb + 1n;
  const s2 = fmt.msb + 2n;
  const offSum = sbp.logOffsetAdd(fmt, s1, s2);
  if (!offSum.rebased) {
    assert.equal(sbp.logOffsetSub(offSum.fmt, offSum.word, s2).word, s1, `${name} logOffsetAdd/Sub cancel`);
  }
  assert.equal(sbp.logOffsetAdd(fmt, b, sbp.sbpNeg(fmt, b)).word, fmt.zero, `${name} A + (-A) = 0`);
  assert.equal(sbp.logOffsetSub(fmt, b, b).word, fmt.zero, `${name} A - A = 0`);
  assert.equal(sbp.logOffsetNeg(fmt, sbp.logOffsetNeg(fmt, b)), b, `${name} logOffsetNeg involutive`);

  // N01 Klein four-group commutativity & involution
  for (const w of [fmt.msb, fmt.one, fmt.negOne, b]) {
    const ns = sbp.kleinMirror(fmt, w, true, false);
    const nm = sbp.kleinMirror(fmt, w, false, true);
    const nb = sbp.kleinMirror(fmt, w, true, true);
    assert.equal(sbp.kleinMirror(fmt, ns, true, false), w);
    assert.equal(sbp.kleinMirror(fmt, nm, false, true), w);
    assert.equal(sbp.kleinMirror(fmt, ns, false, true), nb);
    assert.equal(sbp.kleinMirror(fmt, nm, true, false), nb);
  }
}

// Playground default bug regression test: SBP8 logOffsetAdd(0xC3, 0xC5) auto-rebases cleanly (never wraps to negative!)
{
  const f8 = sbp.makeFormat("SBP8", sbp.BASES.E);
  const res = sbp.logOffsetAdd(f8, 0xC3n, 0xC5n);
  assert.equal(res.rebased, true);
  assert.equal(res.scaleFactor, 2n);
  assert.equal(res.word, 0xC4n);
  assert.equal(sbp.classify(res.fmt, res.word), "finite_pos");
  assert.equal(sbp.sbpLinearOffset(res.fmt, res.word), sbp.sbpLinearOffset(f8, 0xC3n) + sbp.sbpLinearOffset(f8, 0xC5n));

  // Chained SbpWord auto-rebasing & format alignment
  const wa = new sbp.SbpWord(f8, 0xC3n);
  const wb = new sbp.SbpWord(f8, 0xC5n);
  const wc = new sbp.SbpWord(f8, 0x8An); // +10 codes above MSB
  const wsum = wa.add(wb).add(wc);
  assert.equal(wsum.bits, 0xC9n);
  assert.equal(wsum.fmt.base.scaleNum, 2n);

  const m1 = new sbp.SbpWord(f8, 0xFAn);
  const m2 = new sbp.SbpWord(f8, 0xFAn);
  const mprod = m1.mul(m2);
  assert.equal(sbp.classify(mprod.fmt, mprod.bits), "finite_pos");
  assert.equal(mprod.fmt.base.scaleNum, 2n);
}

// Base ALPHA (< 1, lnBase < 0) regression test
{
  const fAlpha = sbp.makeFormat("SBP8", sbp.BASES.ALPHA);
  assert.equal(sbp.doubleToSbp(fAlpha, 1e300), fAlpha.posInf, "ALPHA huge -> +Inf");
  assert.equal(sbp.doubleToSbp(fAlpha, -1e300), fAlpha.negInf, "ALPHA -huge -> -Inf");
  assert.equal(sbp.doubleToSbp(fAlpha, 1e-300), fAlpha.zero, "ALPHA tiny -> 0");
  const w2 = sbp.doubleToSbp(fAlpha, 2.0);
  const back2 = sbp.sbpToDouble(fAlpha, w2);
  assert.ok(Math.abs(back2 - 2.0) < 0.25, `ALPHA roundtrip 2.0 -> ${back2}`);

  const f64e = sbp.makeFormat("SBP64", sbp.BASES.E);
  const huge64 = sbp.doubleToSbp(f64e, 1e200);
  const tiny64 = sbp.doubleToSbp(f64e, 1e-200);
  assert.equal(sbp.convertFormat(f64e, fAlpha, huge64), fAlpha.posInf, "convert E->ALPHA huge -> +Inf");
  assert.equal(sbp.convertFormat(f64e, fAlpha, tiny64), fAlpha.zero, "convert E->ALPHA tiny -> 0");
}

// SBP64 62-bit exactness test (low lin bits preserved in sbpToDouble even at high idx = 100)
{
  const f64 = sbp.makeFormat("SBP64", sbp.BASES.E);
  const wBase = f64.one + (100n << 48n);
  const v0 = sbp.sbpToDouble(f64, wBase);
  const v1 = sbp.sbpToDouble(f64, wBase + 1n);
  assert.notEqual(v0, v1, "SBP64 preserves 1-LSB lin delta in sbpToDouble at high idx");
  assert.equal(sbp.doubleToSbp(f64, v1), wBase + 1n, "SBP64 roundtrips 1-LSB lin delta at idx=100");
}

// 2. P00E laws & Gray adder
assert.equal(sbp.lineAdd(192n, 195n, 200n), 203n);
assert.equal(sbp.lineSub(192n, 203n, 200n), 195n);
assert.equal(sbp.lineReflect(192n, 200n), 184n);
assert.equal(sbp.lineScale(192n, 3n, 195n), 201n);
assert.equal(sbp.grayDecode(sbp.grayEncode(0x123456789ABCDEF0n)), 0x123456789ABCDEF0n);
assert.equal(sbp.grayDecode(sbp.grayLineAdd(192n, sbp.grayEncode(195n), sbp.grayEncode(200n))), 203n);
assert.equal(sbp.grayDecode(sbp.grayLineSub(192n, sbp.grayEncode(203n), sbp.grayEncode(200n))), 195n);

// 3. Polar & Complex cylinders (P00G code-anchored + N07/P00J 0-carry bitwise group)
{
  const p1 = sbp.polarPack(8, 8, 130n, 40n);
  const p2 = sbp.polarPack(8, 8, 132n, 25n);
  const pm = sbp.polarMul(8, 8, p1, p2);
  assert.equal(sbp.polarDiv(8, 8, pm, p2), p1);
  assert.deepEqual(sbp.polarUnpack(8, 8, pm), { rho: 134n, theta: 65n });
  assert.equal(sbp.polarConj(8, 8, sbp.polarConj(8, 8, p1)), p1);
  assert.equal(sbp.polarRecip(8, 8, sbp.polarRecip(8, 8, p1)), p1);
  // Exact reciprocal identity z * (1/z) == (Hr, 0)
  const id8 = sbp.polarPack(8, 8, 128n, 0n);
  assert.equal(sbp.polarMul(8, 8, p1, sbp.polarRecip(8, 8, p1)), id8, "z * (1/z) == (Hr, 0)");

  // SbpPolar add/sub (M=0) distinct from mul/div (M=Hr)
  const z1 = sbp.SbpPolar.from(16, 16, 100n, 500n);
  const z2 = sbp.SbpPolar.from(16, 16, 200n, 300n);
  const zZero = sbp.SbpPolar.from(16, 16, 0n, 0n);
  const zOne = sbp.SbpPolar.from(16, 16, 0x8000n, 0n);
  assert.ok(z1.add(zZero).equals(z1), "(0,0) is polar additive identity");
  assert.ok(z1.mul(zOne).equals(z1), "(Hr,0) is polar multiplicative identity");
  assert.ok(!z1.add(z2).equals(z1.mul(z2)), "polar add != polar mul");
  assert.ok(z1.add(z2).sub(z2).equals(z1), "polar add/sub cancel");
  assert.ok(z1.mul(z1.recip()).equals(zOne), "SbpPolar z * z.recip() == 1");
}

const rc = sbp.rebaseCylPack(8, 8, 8, 0xABn, 0xCDn, 0xEFn);
assert.deepEqual(sbp.rebaseCylUnpack(8, 8, 8, rc), { rho: 0xABn, theta: 0xCDn, beta: 0xEFn });

// 4. Master Cylinder N09-N33 & P03e
assert.equal(sbp.qleg(7n, 2n), 1n);
assert.equal(sbp.qleg(7n, 3n), -1n);
assert.equal(sbp.qleg(7n, 14n), 0n);
const kg = sbp.kuttakaGcd(252n, 105n);
assert.equal(kg.gcd, 21n);
assert.equal(252n * kg.x + 105n * kg.y, 21n);
assert.equal(sbp.divisorConvQleg(7n, 9n), 1n);
assert.equal(sbp.vonMangoldtBase(27n), 3n);
assert.equal(sbp.vonMangoldtBase(12n), 1n);
assert.equal(sbp.radical(72n), 6n);
assert.equal(sbp.latticeCovolume2(3n, 1n, 2n, 5n), 13n);
assert.equal(sbp.modInverse(3n, 11n), 4n);
assert.equal(sbp.eisensteinNorm(3n, 2n), 7n);
assert.deepEqual(sbp.fwht([1n, 2n, 3n, 4n]), [10n, -2n, -4n, 0n]);
assert.equal(sbp.ideleNormOffset(128n, [130n, 129n, 127n]), 130n);
assert.equal(sbp.rebaseIntegral(100n, [1n, 2n, 3n, 4n]), 110n);
assert.equal(sbp.hyperbolicPair(128n, 135n).sum, 128n);
assert.equal(sbp.ellipticDiscriminant(-1n, 0n), 64n);
assert.deepEqual(sbp.shtukaFrobChar(7n, 2n, 3n, 1n, 5n), { trace: 0n, det: 0n });
assert.equal(sbp.dualReadingStep(128n, 120n, 135n).next, 135n);
assert.deepEqual(sbp.tensor2x2Invariants(5n, 2n, 3n), { trace: 8n, det: 11n, traceFreeDiagDiff: 2n, offDiag: 2n });
assert.equal(sbp.halfSpaceDefect([1n, 2n], [3n, 4n], 10n), 1n);
assert.equal(sbp.polyhedronOk([{ coeffs: [1n, 2n], rhs: 11n }, { coeffs: [-1n, 0n], rhs: 0n }], [3n, 4n]), true);

// 5. Full Rocq 9.1.1 ground-truth vectors.json verification
const vecPath = path.join(__dirname, "..", "vectors.json");
const vecs = JSON.parse(fs.readFileSync(vecPath, "utf8"));
let vecCount = 0;

for (const p of vecs.presets) {
  const f = sbp.makeFormat(p.name);
  assert.equal(f.msb, BigInt(p.msb));
  assert.equal(f.one, BigInt(p.one));
  assert.equal(f.negOne, BigInt(p.negOne));
  assert.equal(f.largestPos, BigInt(p.largestPos));
  assert.equal(f.posInf, BigInt(p.posInf));
  assert.equal(f.nan, BigInt(p.nan));
  vecCount += 6;
}
for (const v of vecs.line_ops) {
  assert.equal(sbp.lineAdd(BigInt(v.M), BigInt(v.p), BigInt(v.q)), BigInt(v.add));
  assert.equal(sbp.lineSub(BigInt(v.M), BigInt(v.p), BigInt(v.q)), BigInt(v.sub));
  assert.equal(sbp.lineReflect(BigInt(v.M), BigInt(v.p)), BigInt(v.reflect));
  assert.equal(sbp.lineScale(BigInt(v.M), BigInt(v.scaleN), BigInt(v.p)), BigInt(v.scale));
  vecCount += 4;
}
for (const v of vecs.klein) {
  const f = sbp.makeFormat(v.preset);
  assert.equal(sbp.kleinMirror(f, BigInt(v.w), true, false), BigInt(v.notSign));
  assert.equal(sbp.kleinMirror(f, BigInt(v.w), false, true), BigInt(v.notMult));
  assert.equal(sbp.kleinMirror(f, BigInt(v.w), true, true), BigInt(v.notMsb));
  vecCount += 3;
}
{
  const f8 = sbp.makeFormat("SBP8", sbp.BASES.E);
  for (const v of vecs.vadd_sbp8) {
    const r = sbp.logOffsetAdd(f8, BigInt(v.a), BigInt(v.b));
    assert.equal(r.word, BigInt(v.word));
    assert.equal(r.scaleFactor, BigInt(v.scaleFactor));
    vecCount += 2;
  }
  for (const v of vecs.unit_ops_sbp8) {
    const r = v.op === "mul" ? sbp.unitMul(f8, BigInt(v.a), BigInt(v.b)) : sbp.unitRecip(f8, BigInt(v.a));
    assert.equal(r.word, BigInt(v.word));
    assert.equal(r.scaleFactor, BigInt(v.scaleFactor));
    vecCount += 2;
  }
}
for (const v of vecs.cx32) {
  const w = BigInt(v.w);
  assert.equal(sbp.cxRecip(16, 16, w), BigInt(v.recip));
  assert.equal(sbp.cxConj(16, 16, w), BigInt(v.conj));
  assert.equal(sbp.cxRad(16, 16, w), BigInt(v.rad));
  assert.equal(sbp.cxNeg(16, 16, w), BigInt(v.neg));
  assert.equal(sbp.cxImag(16, 16, w), BigInt(v.imag));
  assert.equal(sbp.cxRot90(16, 16, w), BigInt(v.rot90));
  vecCount += 6;
}
for (const v of vecs.polar32) {
  const w1 = BigInt(v.w1), w2 = BigInt(v.w2);
  assert.equal(sbp.polarMul(16, 16, w1, w2), BigInt(v.mul));
  assert.equal(sbp.polarDiv(16, 16, w1, w2), BigInt(v.div));
  assert.equal(sbp.polarAdd(16, 16, w1, w2), BigInt(v.add));
  assert.equal(sbp.polarSub(16, 16, w1, w2), BigInt(v.sub));
  assert.equal(sbp.polarConj(16, 16, w1), BigInt(v.conj1));
  assert.equal(sbp.polarRecip(16, 16, w1), BigInt(v.recip1));
  assert.equal(sbp.polarMul(16, 16, w1, sbp.polarRecip(16, 16, w1)), BigInt(v.identity));
  vecCount += 7;
}
{
  const f32 = sbp.makeFormat("SBP32", sbp.BASES.E);
  const one = BigInt(vecs.p96.one32);
  const two = BigInt(vecs.p96.two32);
  assert.equal(sbp.rebaseDominantAdd(f32, one, one).word, BigInt(vecs.p96.onePlusOne));
  assert.equal(sbp.rebaseDominantSub(f32, two, one).word, BigInt(vecs.p96.twoMinusOne));
  assert.equal(sbp.rebaseDominantSub(f32, 0xC1234567n, 0xC1234567n).word, 0n);
  assert.equal(sbp.rebaseDominantAdd(f32, 0xC1234567n, sbp.sbpNeg(f32, 0xC1234567n)).word, 0n);
  vecCount += 4;
  for (const c of vecs.p96.chainSum) {
    assert.equal(sbp.p96ChainSum(BigInt(c.g)), BigInt(c.val));
    vecCount++;
  }
  for (const c of vecs.p96.difSq) {
    assert.equal(sbp.p96DifSq(BigInt(c.g)), BigInt(c.val));
    vecCount++;
  }
}
for (const v of vecs.gray) {
  assert.equal(sbp.grayEncode(BigInt(v.x)), BigInt(v.g));
  assert.equal(sbp.grayDecode(BigInt(v.g)), BigInt(v.x));
  vecCount += 2;
}
for (const v of vecs.qleg) {
  assert.equal(sbp.qleg(BigInt(v.p), BigInt(v.n)), BigInt(v.val));
  vecCount++;
}
for (const v of vecs.div_conv_qleg) {
  assert.equal(sbp.divisorConvQleg(BigInt(v.p), BigInt(v.n)), BigInt(v.val));
  vecCount++;
}
for (const v of vecs.radical) {
  assert.equal(sbp.radical(BigInt(v.n)), BigInt(v.val));
  vecCount++;
}
for (const v of vecs.eisenstein) {
  assert.equal(sbp.eisensteinNorm(BigInt(v.a), BigInt(v.b)), BigInt(v.val));
  vecCount++;
}

console.log(`JS SDK: all unit tests + ${vecCount} Rocq 9.1.1 ground-truth assertions PASSED`);
