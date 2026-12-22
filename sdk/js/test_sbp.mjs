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

// SBP64 uniform step (0-ULP exact, pure BigInt) + 1-LSB IEEE roundtrip at idx = 100
{
  const f64 = sbp.makeFormat("SBP64", sbp.BASES.E);
  assert.equal(sbp.unitDiv(f64, f64.smallestPos + 1n, f64.smallestPos).word, f64.one + 1n, "SBP64 uniform step at min_pos");
  assert.equal(sbp.unitDiv(f64, f64.one + 1n, f64.one).word, f64.one + 1n, "SBP64 uniform step at 1.0");
  assert.equal(sbp.unitDiv(f64, f64.largestPos, f64.largestPos - 1n).word, f64.one + 1n, "SBP64 uniform step at max_pos");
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
for (const v of vecs.vadd) {
  const f = sbp.makeFormat(v.preset, sbp.BASES.E);
  const r = sbp.logOffsetAdd(f, BigInt(v.a), BigInt(v.b));
  assert.equal(r.word, BigInt(v.word), `vadd ${v.preset} word`);
  assert.equal(r.scaleFactor, BigInt(v.scaleFactor), `vadd ${v.preset} sf`);
  vecCount += 2;
}
for (const v of vecs.unit_ops) {
  const f = sbp.makeFormat(v.preset, sbp.BASES.E);
  const r = v.op === "mul" ? sbp.unitMul(f, BigInt(v.a), BigInt(v.b))
          : v.op === "div" ? sbp.unitDiv(f, BigInt(v.a), BigInt(v.b))
          : sbp.unitRecip(f, BigInt(v.a));
  assert.equal(r.word, BigInt(v.word), `unit_ops ${v.preset} ${v.op} word`);
  assert.equal(r.scaleFactor, BigInt(v.scaleFactor), `unit_ops ${v.preset} ${v.op} sf`);
  vecCount += 2;
}
for (const v of vecs.cx) {
  const w = BigInt(v.w);
  assert.equal(sbp.cxRecip(v.wr, v.wt, w), BigInt(v.recip));
  assert.equal(sbp.cxConj(v.wr, v.wt, w), BigInt(v.conj));
  assert.equal(sbp.cxRad(v.wr, v.wt, w), BigInt(v.rad));
  assert.equal(sbp.cxNeg(v.wr, v.wt, w), BigInt(v.neg));
  assert.equal(sbp.cxImag(v.wr, v.wt, w), BigInt(v.imag));
  assert.equal(sbp.cxRot90(v.wr, v.wt, w), BigInt(v.rot90));
  vecCount += 6;
}
for (const v of vecs.polar) {
  const w1 = BigInt(v.w1), w2 = BigInt(v.w2);
  assert.equal(sbp.polarMul(v.wr, v.wt, w1, w2), BigInt(v.mul));
  assert.equal(sbp.polarDiv(v.wr, v.wt, w1, w2), BigInt(v.div));
  assert.equal(sbp.polarAdd(v.wr, v.wt, w1, w2), BigInt(v.add));
  assert.equal(sbp.polarSub(v.wr, v.wt, w1, w2), BigInt(v.sub));
  assert.equal(sbp.polarConj(v.wr, v.wt, w1), BigInt(v.conj1));
  assert.equal(sbp.polarRecip(v.wr, v.wt, w1), BigInt(v.recip1));
  assert.equal(sbp.polarMul(v.wr, v.wt, w1, sbp.polarRecip(v.wr, v.wt, w1)), BigInt(v.identity));
  vecCount += 7;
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

// 6. Differential BigInt-vs-U32 Parity across <32-bit presets, bases (incl. ALPHA), and SbpWordU32
{
  const u32Presets = ["SBP4", "SBP6", "SBP8", "SBP16"];
  const u32Bases = [
    sbp.BASES.E,
    sbp.BASES.TWO,
    sbp.BASES.TEN,
    sbp.BASES.PHI,
    sbp.BASES.AVOGADRO,
    sbp.BASES.INV_ALPHA,
    sbp.BASES.ALPHA,
    sbp.scaleBase(sbp.BASES.TWO, 8),
  ];

  const sampleWords = (f) => {
    if (f.width <= 6) {
      return Array.from({ length: f.full }, (_, i) => i);
    }
    if (f.width === 8) {
      return Array.from({ length: 256 }, (_, i) => i);
    }
    const pts = [
      f.zero, f.negInf, f.largestNeg, f.largestNeg + 1,
      f.negOne - 5, f.negOne - 1, f.negOne, f.negOne + 1, f.negOne + 5,
      f.smallestNeg - 2, f.smallestNeg - 1, f.smallestNeg,
      f.smallestPos, f.smallestPos + 1, f.smallestPos + 2,
      f.one - 5, f.one - 1, f.one, f.one + 1, f.one + 5,
      f.largestPos - 1, f.largestPos, f.posInf, f.nan,
    ];
    for (let i = 1; i < 64; i++) pts.push((i * 1021) & f.mask);
    return [...new Set(pts)];
  };

  let u32ParityCount = 0;

  // 6a. Format descriptors, unary ops, op result shape, and Sat/Rebase ops across presets & bases
  for (const pname of u32Presets) {
    for (const base of u32Bases) {
      const fB = sbp.makeFormat(pname, base);
      const fU = sbp.makeFormatU32(pname, base);
      assert.equal(fU.width, fB.width);
      assert.equal(fU.rdx, Number(fB.rdx));
      assert.equal(fU.msb, Number(fB.msb));
      assert.equal(fU.one, Number(fB.one));
      assert.equal(fU.negOne, Number(fB.negOne));
      assert.equal(fU.largestPos, Number(fB.largestPos));
      assert.equal(fU.posInf, Number(fB.posInf));
      assert.equal(fU.nan, Number(fB.nan));
      assert.equal(fU.base.scaleNum, Number(fB.base.scaleNum));
      assert.equal(fU.base.scaleDen, Number(fB.base.scaleDen));
      u32ParityCount += 10;

      const words = sampleWords(fU);
      for (const a of words) {
        const aB = BigInt(a);
        assert.equal(sbp.classifyU32(fU, a), sbp.classify(fB, aB));
        assert.equal(sbp.sbpNegU32(fU, a), Number(sbp.sbpNeg(fB, aB)));
        assert.equal(sbp.grayEncodeU32(a), Number(sbp.grayEncode(aB) & fB.mask));
        const recB = sbp.unitRecip(fB, aB);
        const recU = sbp.unitRecipU32(fU, a);
        assert.equal(recU.word, Number(recB.word));
        assert.equal(recU.scaleFactor, Number(recB.scaleFactor));
        assert.equal(recU.rebased, recB.rebased);
        assert.equal(recU.base, recU.fmt.base);
        assert.equal(recU.valueOf(), recU.word);
        assert.equal(Number(recU), recU.word);
        assert.equal(sbp.unitRecipSatU32(fU, a), Number(sbp.unitRecipSat(fB, aB)));
        u32ParityCount += 10;
      }
    }
  }

  // 6b. Binary arithmetic parity (unitMul/Div/Sat + logOffsetAdd/Sub/Sat) on SBP4 exhaustive + SBP6/8/16 sampled, incl. ALPHA
  for (const pname of u32Presets) {
    for (const base of [sbp.BASES.E, sbp.BASES.TWO, sbp.BASES.ALPHA]) {
      const fB = sbp.makeFormat(pname, base);
      const fU = sbp.makeFormatU32(pname, base);
      const pts = pname === "SBP4"
        ? Array.from({ length: 16 }, (_, i) => i)
        : [fU.zero, fU.negInf, fU.largestNeg, fU.smallestNeg, fU.smallestPos, fU.one - 2, fU.one, fU.one + 2, fU.largestPos, fU.posInf, fU.nan];
      for (const a of pts) {
        for (const b of pts) {
          const aB = BigInt(a), bB = BigInt(b);
          for (const [fnU, fnB] of [
            [sbp.unitMulU32, sbp.unitMul],
            [sbp.unitDivU32, sbp.unitDiv],
            [sbp.logOffsetAddU32, sbp.logOffsetAdd],
            [sbp.logOffsetSubU32, sbp.logOffsetSub],
          ]) {
            const rU = fnU(fU, a, b);
            const rB = fnB(fB, aB, bB);
            assert.equal(rU.word, Number(rB.word), `${pname}/${base.name} ${fnU.name}(${a},${b}) word`);
            assert.equal(rU.scaleFactor, Number(rB.scaleFactor), `${pname}/${base.name} ${fnU.name}(${a},${b}) sf`);
            assert.equal(rU.rebased, rB.rebased, `${pname}/${base.name} ${fnU.name}(${a},${b}) rebased`);
            assert.equal(rU.base, rU.fmt.base);
            assert.equal(rU.valueOf(), rU.word);
            u32ParityCount += 5;
          }
          assert.equal(sbp.unitMulSatU32(fU, a, b), Number(sbp.unitMulSat(fB, aB, bB)));
          assert.equal(sbp.unitDivSatU32(fU, a, b), Number(sbp.unitDivSat(fB, aB, bB)));
          assert.equal(sbp.logOffsetAddSatU32(fU, a, b), Number(sbp.logOffsetAddSat(fB, aB, bB)));
          assert.equal(sbp.logOffsetSubSatU32(fU, a, b), Number(sbp.logOffsetSubSat(fB, aB, bB)));
          u32ParityCount += 4;
        }
      }
    }
  }

  // 6c. Mutual convertFormatU32 & convertOffsetFormatU32 parity across all <32-bit presets, bases (incl. ALPHA), and rebased formats
  const convBases = [sbp.BASES.E, sbp.BASES.TWO, sbp.BASES.TEN, sbp.BASES.ALPHA];
  const convFormats = [];
  for (const pname of u32Presets) {
    for (const base of convBases) {
      convFormats.push({ fB: sbp.makeFormat(pname, base), fU: sbp.makeFormatU32(pname, base), tag: `${pname}/${base.name}` });
    }
  }
  convFormats.push({
    fB: sbp.scaleFormat(sbp.makeFormat("SBP8", sbp.BASES.E), 3),
    fU: sbp.scaleFormatU32(sbp.makeFormatU32("SBP8", sbp.BASES.E), 3),
    tag: "SBP8/e^3",
  });
  convFormats.push({
    fB: sbp.scaleFormat(sbp.makeFormat("SBP8", sbp.BASES.ALPHA), 2),
    fU: sbp.scaleFormatU32(sbp.makeFormatU32("SBP8", sbp.BASES.ALPHA), 2),
    tag: "SBP8/alpha^2",
  });

  for (const src of convFormats) {
    const words = src.fU.width <= 8 ? Array.from({ length: src.fU.full }, (_, i) => i) : sampleWords(src.fU);
    for (const dst of convFormats) {
      for (const w of words) {
        const wB = BigInt(w);
        assert.equal(
          sbp.convertFormatU32(src.fU, dst.fU, w),
          Number(sbp.convertFormat(src.fB, dst.fB, wB)),
          `convertFormatU32 ${src.tag} -> ${dst.tag} (${w})`
        );
        assert.equal(
          sbp.convertOffsetFormatU32(src.fU, dst.fU, w),
          Number(sbp.convertOffsetFormat(src.fB, dst.fB, wB)),
          `convertOffsetFormatU32 ${src.tag} -> ${dst.tag} (${w})`
        );
        u32ParityCount += 2;
      }
    }
  }

  // 6d. SbpWordU32 vs SbpWord parity (chained ops, cross-width/cross-base alignment, equals, valueOf)
  {
    const f4eU = sbp.makeFormatU32("SBP4", sbp.BASES.E);
    const f4eB = sbp.makeFormat("SBP4", sbp.BASES.E);
    const f8twoU = sbp.makeFormatU32("SBP8", sbp.BASES.TWO);
    const f8twoB = sbp.makeFormat("SBP8", sbp.BASES.TWO);
    const f16aU = sbp.makeFormatU32("SBP16", sbp.BASES.ALPHA);
    const f16aB = sbp.makeFormat("SBP16", sbp.BASES.ALPHA);
    const f8eU = sbp.makeFormatU32("SBP8", sbp.BASES.E);
    const f8eB = sbp.makeFormat("SBP8", sbp.BASES.E);

    const w1U = new sbp.SbpWordU32(f4eU, f4eU.one + 1);
    const w1B = new sbp.SbpWord(f4eB, f4eB.one + 1n);
    const w2U = new sbp.SbpWordU32(f8twoU, f8twoU.one + 7);
    const w2B = new sbp.SbpWord(f8twoB, f8twoB.one + 7n);
    const w3U = new sbp.SbpWordU32(f16aU, f16aU.msb + 42);
    const w3B = new sbp.SbpWord(f16aB, f16aB.msb + 42n);

    const chainU = w1U.mul(w2U).add(w3U).sub(w2U.neg()).div(w1U.recip()).gray();
    const chainB = w1B.mul(w2B).add(w3B).sub(w2B.neg()).div(w1B.recip()).gray();
    assert.equal(chainU.valueOf(), Number(chainB.valueOf()));
    assert.equal(Number(chainU), Number(chainB));
    assert.equal(chainU.fmt.width, chainB.fmt.width);

    // Rebased SbpWordU32 alignment & equals() / valueOf()
    const rebU = new sbp.SbpWordU32(f8eU, 0xC3).add(new sbp.SbpWordU32(f8eU, 0xC5));
    const rebB = new sbp.SbpWord(f8eB, 0xC3n).add(new sbp.SbpWord(f8eB, 0xC5n));
    assert.equal(rebU.bits, Number(rebB.bits));
    assert.equal(rebU.fmt.scaleK, 2);
    assert.equal(rebU.equals(new sbp.SbpWordU32(f8eU, 0xC8)), true);
    assert.equal(rebU.equals(new sbp.SbpWordU32(f8eU, 0xC6)), false);
    assert.equal(rebB.equals(new sbp.SbpWord(f8eB, 0xC8n)), true);
    assert.equal(rebB.equals(new sbp.SbpWord(f8eB, 0xC6n)), false);
    assert.equal(new sbp.SbpWordU32(f4eU, f4eU.one).equals(new sbp.SbpWordU32(f16aU, f16aU.one)), true);
    assert.equal(rebU.equals(0xC4), true);
    assert.equal(rebU.equals(-1), false);
    assert.equal(rebU.equals(f8eU.full), false);
    assert.equal(rebU == 0xC4, true);
    u32ParityCount += 12;
  }

  console.log(`JS SDK: all unit tests + ${vecCount} Rocq 9.1.1 ground-truth + ${u32ParityCount} BigInt-vs-U32 parity assertions PASSED`);
}
