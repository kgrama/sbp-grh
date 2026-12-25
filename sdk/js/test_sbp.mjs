/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import * as sbp from "./sbp.js";
import { isCliMain, createAssertionCounter } from "../test_helpers.mjs";

const EXPECTED_ONE = {
  SBP4:  0xCn,
  SBP6:  0x30n,
  SBP8:  0xC0n,
  SBP16: 0xC000n,
  SBP32: 0xC0000000n,
  SBP48: 0xC00000000000n,
  SBP64: 0xC000000000000000n,
};

function runPresetAndRegressionTests(t) {
  for (const [name, expOne] of Object.entries(EXPECTED_ONE)) {
    const fmt = sbp.makeFormat(name);
    t.eq(fmt.one, expOne, `${name} one anchor`);
    t.eq(sbp.sbpNeg(fmt, fmt.zero), fmt.zero, `${name} neg(0)=0`);
    t.eq(sbp.sbpNeg(fmt, fmt.nan), fmt.nan, `${name} neg(NaN)=NaN`);
    t.eq(sbp.sbpNeg(fmt, fmt.one), fmt.negOne, `${name} neg(1)=-1`);
    t.eq(sbp.sbpNeg(fmt, fmt.negOne), fmt.one, `${name} neg(-1)=1`);
    t.eq(sbp.classify(fmt, fmt.zero), "zero");
    t.eq(sbp.classify(fmt, fmt.negInf), "neg_inf");
    t.eq(sbp.classify(fmt, fmt.posInf), "pos_inf");
    t.eq(sbp.classify(fmt, fmt.nan), "nan");
    t.eq(sbp.classify(fmt, fmt.one), "finite_pos");
    t.eq(sbp.classify(fmt, fmt.negOne), "finite_neg");

    const a = sbp.packWord(fmt, fmt.half + fmt.quarter, 0n);
    const b = fmt.one + 1n;
    const prod = sbp.unitMul(fmt, a, b);
    t.eq(prod.word, b, `${name} 1.0 * b = b`);
    t.eq(prod.rebased, false);
    const quot = sbp.unitDiv(prod.fmt, prod.word, b);
    t.eq(quot.word, a, `${name} unitMul/unitDiv cancel`);

    const negProd = sbp.unitMul(fmt, fmt.negOne, b);
    t.eq(negProd.word, sbp.sbpNeg(fmt, b), `${name} (-1)*b = -b`);
    const negNeg = sbp.unitMul(fmt, fmt.negOne, fmt.negOne);
    t.eq(negNeg.word, fmt.one, `${name} (-1)*(-1) = +1`);

    t.eq(sbp.unitMul(fmt, fmt.zero, b).word, fmt.zero);
    t.eq(sbp.unitMul(fmt, fmt.zero, fmt.posInf).word, fmt.nan);
    t.eq(sbp.unitMul(fmt, fmt.negOne, fmt.posInf).word, fmt.negInf);
    t.eq(sbp.unitDiv(fmt, b, fmt.zero).word, fmt.posInf);
    t.eq(sbp.unitDiv(fmt, fmt.negOne, fmt.zero).word, fmt.negInf);
    t.eq(sbp.unitDiv(fmt, fmt.zero, fmt.zero).word, fmt.nan);

    const s1 = fmt.msb + 1n;
    const s2 = fmt.msb + 2n;
    const offSum = sbp.logOffsetAdd(fmt, s1, s2);
    if (!offSum.rebased) {
      t.eq(sbp.logOffsetSub(offSum.fmt, offSum.word, s2).word, s1, `${name} logOffsetAdd/Sub cancel`);
    }
    t.eq(sbp.logOffsetAdd(fmt, b, sbp.sbpNeg(fmt, b)).word, fmt.zero, `${name} A + (-A) = 0`);
    t.eq(sbp.logOffsetSub(fmt, b, b).word, fmt.zero, `${name} A - A = 0`);
    t.eq(sbp.logOffsetNeg(fmt, sbp.logOffsetNeg(fmt, b)), b, `${name} logOffsetNeg involutive`);

    for (const w of [fmt.msb, fmt.one, fmt.negOne, b]) {
      const ns = sbp.kleinMirror(fmt, w, true, false);
      const nm = sbp.kleinMirror(fmt, w, false, true);
      const nb = sbp.kleinMirror(fmt, w, true, true);
      t.eq(sbp.kleinMirror(fmt, ns, true, false), w);
      t.eq(sbp.kleinMirror(fmt, nm, false, true), w);
      t.eq(sbp.kleinMirror(fmt, ns, false, true), nb);
      t.eq(sbp.kleinMirror(fmt, nm, true, false), nb);
    }
  }

  // Playground default bug regression test: SBP8 logOffsetAdd(0xC3, 0xC5) auto-rebases cleanly
  const f8 = sbp.makeFormat("SBP8", sbp.BASES.E);
  const res = sbp.logOffsetAdd(f8, 0xC3n, 0xC5n);
  t.eq(res.rebased, true);
  t.eq(res.scaleFactor, 2n);
  t.eq(res.word, 0xC4n);
  t.eq(sbp.classify(res.fmt, res.word), "finite_pos");
  t.eq(sbp.sbpLinearOffset(res.fmt, res.word), sbp.sbpLinearOffset(f8, 0xC3n) + sbp.sbpLinearOffset(f8, 0xC5n));

  const wa = new sbp.SbpWord(f8, 0xC3n);
  const wb = new sbp.SbpWord(f8, 0xC5n);
  const wc = new sbp.SbpWord(f8, 0x8An);
  const wsum = wa.add(wb).add(wc);
  t.eq(wsum.bits, 0xC9n);
  t.eq(wsum.fmt.base.scaleNum, 2n);

  const m1 = new sbp.SbpWord(f8, 0xFAn);
  const m2 = new sbp.SbpWord(f8, 0xFAn);
  const mprod = m1.mul(m2);
  t.eq(sbp.classify(mprod.fmt, mprod.bits), "finite_pos");
  t.eq(mprod.fmt.base.scaleNum, 2n);

  // Base ALPHA (< 1, lnBase < 0) regression test
  const fAlpha = sbp.makeFormat("SBP8", sbp.BASES.ALPHA);
  t.eq(sbp.doubleToSbp(fAlpha, 1e300), fAlpha.posInf, "ALPHA huge -> +Inf");
  t.eq(sbp.doubleToSbp(fAlpha, -1e300), fAlpha.negInf, "ALPHA -huge -> -Inf");
  t.eq(sbp.doubleToSbp(fAlpha, 1e-300), fAlpha.zero, "ALPHA tiny -> 0");
  const w2 = sbp.doubleToSbp(fAlpha, 2.0);
  const back2 = sbp.sbpToDouble(fAlpha, w2);
  t.ok(Math.abs(back2 - 2.0) < 0.25, `ALPHA roundtrip 2.0 -> ${back2}`);

  const f64e = sbp.makeFormat("SBP64", sbp.BASES.E);
  const huge64 = sbp.doubleToSbp(f64e, 1e200);
  const tiny64 = sbp.doubleToSbp(f64e, 1e-200);
  t.eq(sbp.convertFormat(f64e, fAlpha, huge64), fAlpha.posInf, "convert E->ALPHA huge -> +Inf");
  t.eq(sbp.convertFormat(f64e, fAlpha, tiny64), fAlpha.zero, "convert E->ALPHA tiny -> 0");

  // SBP64 uniform step (0-ULP exact, pure BigInt) + 1-LSB IEEE roundtrip at idx = 100
  const f64 = sbp.makeFormat("SBP64", sbp.BASES.E);
  t.eq(sbp.unitDiv(f64, f64.smallestPos + 1n, f64.smallestPos).word, f64.one + 1n, "SBP64 uniform step at min_pos");
  t.eq(sbp.unitDiv(f64, f64.one + 1n, f64.one).word, f64.one + 1n, "SBP64 uniform step at 1.0");
  t.eq(sbp.unitDiv(f64, f64.largestPos, f64.largestPos - 1n).word, f64.one + 1n, "SBP64 uniform step at max_pos");
  const wBase = f64.one + (100n << 48n);
  const v0 = sbp.sbpToDouble(f64, wBase);
  const v1 = sbp.sbpToDouble(f64, wBase + 1n);
  t.neq(v0, v1, "SBP64 preserves 1-LSB lin delta in sbpToDouble at high idx");
  t.eq(sbp.doubleToSbp(f64, v1), wBase + 1n, "SBP64 roundtrips 1-LSB lin delta at idx=100");
}

function runCylinderAndAnalyticTests(t) {
  // P00E laws & Gray adder
  t.eq(sbp.lineAdd(192n, 195n, 200n), 203n);
  t.eq(sbp.lineSub(192n, 203n, 200n), 195n);
  t.eq(sbp.lineReflect(192n, 200n), 184n);
  t.eq(sbp.lineScale(192n, 3n, 195n), 201n);
  t.eq(sbp.grayDecode(sbp.grayEncode(0x123456789ABCDEF0n)), 0x123456789ABCDEF0n);
  t.eq(sbp.grayDecode(sbp.grayLineAdd(192n, sbp.grayEncode(195n), sbp.grayEncode(200n))), 203n);
  t.eq(sbp.grayDecode(sbp.grayLineSub(192n, sbp.grayEncode(203n), sbp.grayEncode(200n))), 195n);

  // Polar & Complex cylinders (P00G + N07/P00J)
  const p1 = sbp.polarPack(8, 8, 130n, 40n);
  const p2 = sbp.polarPack(8, 8, 132n, 25n);
  const pm = sbp.polarMul(8, 8, p1, p2);
  t.eq(sbp.polarDiv(8, 8, pm, p2), p1);
  t.deepEq(sbp.polarUnpack(8, 8, pm), { rho: 134n, theta: 65n });
  t.eq(sbp.polarConj(8, 8, sbp.polarConj(8, 8, p1)), p1);
  t.eq(sbp.polarRecip(8, 8, sbp.polarRecip(8, 8, p1)), p1);
  const id8 = sbp.polarPack(8, 8, 128n, 0n);
  t.eq(sbp.polarMul(8, 8, p1, sbp.polarRecip(8, 8, p1)), id8, "z * (1/z) == (Hr, 0)");

  const z1 = sbp.SbpPolar.from(16, 16, 100n, 500n);
  const z2 = sbp.SbpPolar.from(16, 16, 200n, 300n);
  const zZero = sbp.SbpPolar.from(16, 16, 0n, 0n);
  const zOne = sbp.SbpPolar.from(16, 16, 0x8000n, 0n);
  t.ok(z1.add(zZero).equals(z1), "(0,0) is polar additive identity");
  t.ok(z1.mul(zOne).equals(z1), "(Hr,0) is polar multiplicative identity");
  t.ok(!z1.add(z2).equals(z1.mul(z2)), "polar add != polar mul");
  t.ok(z1.add(z2).sub(z2).equals(z1), "polar add/sub cancel");
  t.ok(z1.mul(z1.recip()).equals(zOne), "SbpPolar z * z.recip() == 1");

  const rc = sbp.rebaseCylPack(8, 8, 8, 0xABn, 0xCDn, 0xEFn);
  t.deepEq(sbp.rebaseCylUnpack(8, 8, 8, rc), { rho: 0xABn, theta: 0xCDn, beta: 0xEFn });

  // Master Cylinder N09-N33 & P03e
  t.eq(sbp.qleg(7n, 2n), 1n);
  t.eq(sbp.qleg(7n, 3n), -1n);
  t.eq(sbp.qleg(7n, 14n), 0n);
  const kg = sbp.kuttakaGcd(252n, 105n);
  t.eq(kg.gcd, 21n);
  t.eq(252n * kg.x + 105n * kg.y, 21n);
  t.eq(sbp.divisorConvQleg(7n, 9n), 1n);
  t.eq(sbp.vonMangoldtBase(27n), 3n);
  t.eq(sbp.vonMangoldtBase(12n), 1n);
  t.eq(sbp.radical(72n), 6n);
  t.eq(sbp.latticeCovolume2(3n, 1n, 2n, 5n), 13n);
  t.eq(sbp.modInverse(3n, 11n), 4n);
  t.eq(sbp.eisensteinNorm(3n, 2n), 7n);
  t.deepEq(sbp.fwht([1n, 2n, 3n, 4n]), [10n, -2n, -4n, 0n]);
  t.eq(sbp.ideleNormOffset(128n, [130n, 129n, 127n]), 130n);
  t.eq(sbp.rebaseIntegral(100n, [1n, 2n, 3n, 4n]), 110n);
  t.eq(sbp.hyperbolicPair(128n, 135n).sum, 128n);
  t.eq(sbp.ellipticDiscriminant(-1n, 0n), 64n);
  t.deepEq(sbp.shtukaFrobChar(7n, 2n, 3n, 1n, 5n), { trace: 0n, det: 0n });
  t.eq(sbp.dualReadingStep(128n, 120n, 135n).next, 135n);
  t.deepEq(sbp.tensor2x2Invariants(5n, 2n, 3n), { trace: 8n, det: 11n, traceFreeDiagDiff: 2n, offDiag: 2n });
  t.eq(sbp.halfSpaceDefect([1n, 2n], [3n, 4n], 10n), 1n);
  t.eq(sbp.polyhedronOk([{ coeffs: [1n, 2n], rhs: 11n }, { coeffs: [-1n, 0n], rhs: 0n }], [3n, 4n]), true);
}

/**
 * Pure Rocq 9.1.1 ground-truth vector suite across all 12 proof groups.
 * @param {object} vecs Parsed contents of sdk/vectors.json
 * @returns {{ checks: number, groups: number }}
 */
export function runRocqVectorSuite(vecs) {
  const t = createAssertionCounter();
  for (const p of vecs.presets) {
    const f = sbp.makeFormat(p.name);
    t.eq(f.msb, BigInt(p.msb));
    t.eq(f.one, BigInt(p.one));
    t.eq(f.negOne, BigInt(p.negOne));
    t.eq(f.largestPos, BigInt(p.largestPos));
    t.eq(f.posInf, BigInt(p.posInf));
    t.eq(f.nan, BigInt(p.nan));
  }
  for (const v of vecs.line_ops) {
    t.eq(sbp.lineAdd(BigInt(v.M), BigInt(v.p), BigInt(v.q)), BigInt(v.add));
    t.eq(sbp.lineSub(BigInt(v.M), BigInt(v.p), BigInt(v.q)), BigInt(v.sub));
    t.eq(sbp.lineReflect(BigInt(v.M), BigInt(v.p)), BigInt(v.reflect));
    t.eq(sbp.lineScale(BigInt(v.M), BigInt(v.scaleN), BigInt(v.p)), BigInt(v.scale));
  }
  for (const v of vecs.klein) {
    const f = sbp.makeFormat(v.preset);
    t.eq(sbp.kleinMirror(f, BigInt(v.w), true, false), BigInt(v.notSign));
    t.eq(sbp.kleinMirror(f, BigInt(v.w), false, true), BigInt(v.notMult));
    t.eq(sbp.kleinMirror(f, BigInt(v.w), true, true), BigInt(v.notMsb));
  }
  for (const v of vecs.vadd) {
    const f = sbp.makeFormat(v.preset, sbp.BASES.E);
    const r = sbp.logOffsetAdd(f, BigInt(v.a), BigInt(v.b));
    t.eq(r.word, BigInt(v.word), `vadd ${v.preset} word`);
    t.eq(r.scaleFactor, BigInt(v.scaleFactor), `vadd ${v.preset} sf`);
  }
  for (const v of vecs.unit_ops) {
    const f = sbp.makeFormat(v.preset, sbp.BASES.E);
    const r = v.op === "mul" ? sbp.unitMul(f, BigInt(v.a), BigInt(v.b))
            : v.op === "div" ? sbp.unitDiv(f, BigInt(v.a), BigInt(v.b))
            : sbp.unitRecip(f, BigInt(v.a));
    t.eq(r.word, BigInt(v.word), `unit_ops ${v.preset} ${v.op} word`);
    t.eq(r.scaleFactor, BigInt(v.scaleFactor), `unit_ops ${v.preset} ${v.op} sf`);
  }
  for (const v of vecs.cx) {
    const w = BigInt(v.w);
    t.eq(sbp.cxRecip(v.wr, v.wt, w), BigInt(v.recip));
    t.eq(sbp.cxConj(v.wr, v.wt, w), BigInt(v.conj));
    t.eq(sbp.cxRad(v.wr, v.wt, w), BigInt(v.rad));
    t.eq(sbp.cxNeg(v.wr, v.wt, w), BigInt(v.neg));
    t.eq(sbp.cxImag(v.wr, v.wt, w), BigInt(v.imag));
    t.eq(sbp.cxRot90(v.wr, v.wt, w), BigInt(v.rot90));
  }
  for (const v of vecs.polar) {
    const w1 = BigInt(v.w1), w2 = BigInt(v.w2);
    t.eq(sbp.polarMul(v.wr, v.wt, w1, w2), BigInt(v.mul));
    t.eq(sbp.polarDiv(v.wr, v.wt, w1, w2), BigInt(v.div));
    t.eq(sbp.polarAdd(v.wr, v.wt, w1, w2), BigInt(v.add));
    t.eq(sbp.polarSub(v.wr, v.wt, w1, w2), BigInt(v.sub));
    t.eq(sbp.polarConj(v.wr, v.wt, w1), BigInt(v.conj1));
    t.eq(sbp.polarRecip(v.wr, v.wt, w1), BigInt(v.recip1));
    t.eq(sbp.polarMul(v.wr, v.wt, w1, sbp.polarRecip(v.wr, v.wt, w1)), BigInt(v.identity));
  }
  for (const v of vecs.gray) {
    t.eq(sbp.grayEncode(BigInt(v.x)), BigInt(v.g));
    t.eq(sbp.grayDecode(BigInt(v.g)), BigInt(v.x));
  }
  for (const v of vecs.qleg) t.eq(sbp.qleg(BigInt(v.p), BigInt(v.n)), BigInt(v.val));
  for (const v of vecs.div_conv_qleg) t.eq(sbp.divisorConvQleg(BigInt(v.p), BigInt(v.n)), BigInt(v.val));
  for (const v of vecs.radical) t.eq(sbp.radical(BigInt(v.n)), BigInt(v.val));
  for (const v of vecs.eisenstein) t.eq(sbp.eisensteinNorm(BigInt(v.a), BigInt(v.b)), BigInt(v.val));
  return { checks: t.count(), groups: 12 };
}

function sampleWordsU32(f) {
  if (f.width <= 6) return Array.from({ length: f.full }, (_, i) => i);
  if (f.width === 8) return Array.from({ length: 256 }, (_, i) => i);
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
}

/** Differential BigInt-vs-U32 parity across <32-bit presets, bases (incl. ALPHA), and SbpWordU32. */
export function runU32ParitySuite() {
  const t = createAssertionCounter();
  const u32Presets = ["SBP4", "SBP6", "SBP8", "SBP16"];
  const u32Bases = [
    sbp.BASES.E, sbp.BASES.TWO, sbp.BASES.TEN, sbp.BASES.PHI,
    sbp.BASES.AVOGADRO, sbp.BASES.INV_ALPHA, sbp.BASES.ALPHA,
    sbp.scaleBase(sbp.BASES.TWO, 8),
  ];

  for (const pname of u32Presets) {
    for (const base of u32Bases) {
      const fB = sbp.makeFormat(pname, base);
      const fU = sbp.makeFormatU32(pname, base);
      t.eq(fU.width, fB.width);
      t.eq(fU.rdx, Number(fB.rdx));
      t.eq(fU.msb, Number(fB.msb));
      t.eq(fU.one, Number(fB.one));
      t.eq(fU.negOne, Number(fB.negOne));
      t.eq(fU.largestPos, Number(fB.largestPos));
      t.eq(fU.posInf, Number(fB.posInf));
      t.eq(fU.nan, Number(fB.nan));
      t.eq(fU.base.scaleNum, Number(fB.base.scaleNum));
      t.eq(fU.base.scaleDen, Number(fB.base.scaleDen));

      for (const a of sampleWordsU32(fU)) {
        const aB = BigInt(a);
        t.eq(sbp.classifyU32(fU, a), sbp.classify(fB, aB));
        t.eq(sbp.sbpNegU32(fU, a), Number(sbp.sbpNeg(fB, aB)));
        t.eq(sbp.grayEncodeU32(a), Number(sbp.grayEncode(aB) & fB.mask));
        const recB = sbp.unitRecip(fB, aB);
        const recU = sbp.unitRecipU32(fU, a);
        t.eq(recU.word, Number(recB.word));
        t.eq(recU.scaleFactor, Number(recB.scaleFactor));
        t.eq(recU.rebased, recB.rebased);
        t.eq(recU.base, recU.fmt.base);
        t.eq(recU.valueOf(), recU.word);
        t.eq(Number(recU), recU.word);
        t.eq(sbp.unitRecipSatU32(fU, a), Number(sbp.unitRecipSat(fB, aB)));
      }
    }
  }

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
            t.eq(rU.word, Number(rB.word), `${pname}/${base.name} ${fnU.name}(${a},${b}) word`);
            t.eq(rU.scaleFactor, Number(rB.scaleFactor), `${pname}/${base.name} ${fnU.name}(${a},${b}) sf`);
            t.eq(rU.rebased, rB.rebased, `${pname}/${base.name} ${fnU.name}(${a},${b}) rebased`);
            t.eq(rU.base, rU.fmt.base);
            t.eq(rU.valueOf(), rU.word);
          }
          t.eq(sbp.unitMulSatU32(fU, a, b), Number(sbp.unitMulSat(fB, aB, bB)));
          t.eq(sbp.unitDivSatU32(fU, a, b), Number(sbp.unitDivSat(fB, aB, bB)));
          t.eq(sbp.logOffsetAddSatU32(fU, a, b), Number(sbp.logOffsetAddSat(fB, aB, bB)));
          t.eq(sbp.logOffsetSubSatU32(fU, a, b), Number(sbp.logOffsetSubSat(fB, aB, bB)));
        }
      }
    }
  }

  const convBases = [sbp.BASES.E, sbp.BASES.TWO, sbp.BASES.TEN, sbp.BASES.ALPHA];
  const convFormats = [];
  for (const pname of u32Presets) {
    for (const base of convBases) {
      convFormats.push({ fB: sbp.makeFormat(pname, base), fU: sbp.makeFormatU32(pname, base), tag: `${pname}/${base.name}` });
    }
  }
  convFormats.push(
    { fB: sbp.scaleFormat(sbp.makeFormat("SBP8", sbp.BASES.E), 3), fU: sbp.scaleFormatU32(sbp.makeFormatU32("SBP8", sbp.BASES.E), 3), tag: "SBP8/e^3" },
    { fB: sbp.scaleFormat(sbp.makeFormat("SBP8", sbp.BASES.ALPHA), 2), fU: sbp.scaleFormatU32(sbp.makeFormatU32("SBP8", sbp.BASES.ALPHA), 2), tag: "SBP8/alpha^2" },
  );
  for (const src of convFormats) {
    const words = src.fU.width <= 8 ? Array.from({ length: src.fU.full }, (_, i) => i) : sampleWordsU32(src.fU);
    for (const dst of convFormats) {
      for (const w of words) {
        const wB = BigInt(w);
        t.eq(sbp.convertFormatU32(src.fU, dst.fU, w), Number(sbp.convertFormat(src.fB, dst.fB, wB)), `convertFormatU32 ${src.tag} -> ${dst.tag} (${w})`);
        t.eq(sbp.convertOffsetFormatU32(src.fU, dst.fU, w), Number(sbp.convertOffsetFormat(src.fB, dst.fB, wB)), `convertOffsetFormatU32 ${src.tag} -> ${dst.tag} (${w})`);
      }
    }
  }

  const f4eU = sbp.makeFormatU32("SBP4", sbp.BASES.E), f4eB = sbp.makeFormat("SBP4", sbp.BASES.E);
  const f8twoU = sbp.makeFormatU32("SBP8", sbp.BASES.TWO), f8twoB = sbp.makeFormat("SBP8", sbp.BASES.TWO);
  const f16aU = sbp.makeFormatU32("SBP16", sbp.BASES.ALPHA), f16aB = sbp.makeFormat("SBP16", sbp.BASES.ALPHA);
  const f8eU = sbp.makeFormatU32("SBP8", sbp.BASES.E), f8eB = sbp.makeFormat("SBP8", sbp.BASES.E);

  const w1U = new sbp.SbpWordU32(f4eU, f4eU.one + 1), w1B = new sbp.SbpWord(f4eB, f4eB.one + 1n);
  const w2U = new sbp.SbpWordU32(f8twoU, f8twoU.one + 7), w2B = new sbp.SbpWord(f8twoB, f8twoB.one + 7n);
  const w3U = new sbp.SbpWordU32(f16aU, f16aU.msb + 42), w3B = new sbp.SbpWord(f16aB, f16aB.msb + 42n);

  const chainU = w1U.mul(w2U).add(w3U).sub(w2U.neg()).div(w1U.recip()).gray();
  const chainB = w1B.mul(w2B).add(w3B).sub(w2B.neg()).div(w1B.recip()).gray();
  t.eq(chainU.valueOf(), Number(chainB.valueOf()));
  t.eq(Number(chainU), Number(chainB));
  t.eq(chainU.fmt.width, chainB.fmt.width);

  const rebU = new sbp.SbpWordU32(f8eU, 0xC3).add(new sbp.SbpWordU32(f8eU, 0xC5));
  const rebB = new sbp.SbpWord(f8eB, 0xC3n).add(new sbp.SbpWord(f8eB, 0xC5n));
  t.eq(rebU.bits, Number(rebB.bits));
  t.eq(rebU.fmt.scaleK, 2);
  t.eq(rebU.equals(new sbp.SbpWordU32(f8eU, 0xC8)), true);
  t.eq(rebU.equalsGeo(new sbp.SbpWordU32(f8eU, 0xC8)), true);
  t.eq(rebU.equals(new sbp.SbpWordU32(f8eU, 0xC6)), false);
  t.eq(rebB.equals(new sbp.SbpWord(f8eB, 0xC8n)), true);
  t.eq(rebB.equalsGeo(new sbp.SbpWord(f8eB, 0xC8n)), true);
  t.eq(rebB.equals(new sbp.SbpWord(f8eB, 0xC6n)), false);
  t.eq(new sbp.SbpWordU32(f4eU, f4eU.one).equals(new sbp.SbpWordU32(f16aU, f16aU.one)), true);
  t.eq(rebU.equals(0xC4), true);
  t.eq(rebU.equals(-1), false);
  t.eq(rebU.equals(f8eU.full), false);
  t.eq(rebU == 0xC4, true);

  // Domain-explicit equality (equalsGeo vs equalsOffset) & zero-denominator normalizeBase parity
  const f8e2B = sbp.makeFormat("SBP8", sbp.scaleBase(sbp.BASES.E, 2));
  const f8e2U = sbp.scaleFormatU32(f8eU, 2);
  t.eq(f8e2B.base.name, "e^2");
  t.eq(sbp.scaleBase(sbp.BASES.TWO, 8).name, "2^8");
  t.eq(sbp.scaleBase(sbp.BASES.E, 1).name, "e");
  const badBaseB = sbp.normalizeBase({ name: "bad", scaleNum: 5n, scaleDen: 0n, lnBase: 9.0 });
  t.eq(badBaseB.name, "e");
  t.eq(badBaseB.scaleNum, 1n);
  t.eq(badBaseB.scaleDen, 1n);
  t.eq(badBaseB.lnBase, 1.0);
  t.eq(sbp.normalizeBase({ name: "bad", scaleNum: 5n, scaleDen: null, lnBase: 9.0 }).name, "e");
  const badFmtU = sbp.makeFormatU32("SBP8", { name: "bad", scaleNum: 5, scaleDen: 0, lnBase: 9.0 });
  t.eq(badFmtU.base.name, "e");
  t.eq(badFmtU.base.scaleNum, 1);
  t.eq(badFmtU.base.scaleDen, 1);
  t.eq(badFmtU.base.lnBase, 1.0);

  const wMsb8B = new sbp.SbpWord(f8eB, f8eB.msb), wMsb16B = new sbp.SbpWord(sbp.makeFormat("SBP16", sbp.BASES.E), 0x8000n);
  const wMsb8U = new sbp.SbpWordU32(f8eU, f8eU.msb), wMsb16U = new sbp.SbpWordU32(sbp.makeFormatU32("SBP16", sbp.BASES.E), 0x8000);
  t.eq(wMsb8B.equalsOffset(wMsb16B), true);
  t.eq(wMsb8B.equalsGeo(wMsb16B), false);
  t.eq(wMsb8U.equalsOffset(wMsb16U), true);
  t.eq(wMsb8U.equalsGeo(wMsb16U), false);
  t.eq(new sbp.SbpWord(f8e2B, 0x90n).equalsOffset(new sbp.SbpWord(f8eB, 0xA0n)), true);
  t.eq(new sbp.SbpWord(f8e2B, 0x90n).equalsGeo(new sbp.SbpWord(f8eB, 0xA0n)), false);
  t.eq(new sbp.SbpWordU32(f8e2U, 0x90).equalsOffset(new sbp.SbpWordU32(f8eU, 0xA0)), true);
  t.eq(new sbp.SbpWordU32(f8e2U, 0x90).equalsGeo(new sbp.SbpWordU32(f8eU, 0xA0)), false);

  return t.count();
}

function runPureSbpLinesTests(t) {
  for (const base of [sbp.BASES.E, sbp.BASES.TWO, sbp.BASES.PHI, sbp.BASES.PLASTIC]) {
    const f8 = sbp.makeFormat("SBP8", base);
    const f16 = sbp.makeFormat("SBP16", base);
    const z8 = sbp.sbpWordZero(f8), o8 = sbp.sbpWordOne(f8);
    const z16 = sbp.sbpWordZero(f16), o16 = sbp.sbpWordOne(f16), no16 = sbp.sbpWordNegOne(f16);
    const c8 = sbp.sbpWordMake(f8, 0xC3n);
    t.eq(sbp.n01NotSign(c8).bits, 0x3Cn);
    t.eq(sbp.n01NotMult(c8).bits, 0xBCn);
    t.eq(sbp.n01NotMsb(c8).bits, 0x43n);
    t.eq(sbp.n01QuarterShift(c8).bits, 0x03n);
    t.eq(sbp.n01Chamber2(c8), 3n);
    t.eq(sbp.n01Disp2(sbp.sbpWordFromSteps(f16, 5)).bits, sbp.sbpWordFromSteps(f16, 10).bits);
    t.eq(sbp.n01OfSignedWord(sbp.n01SignedWord(sbp.sbpWordMake(f8, 0x80n))).bits, 0x80n);
    t.eq(sbp.n02IsDisk(sbp.sbpWordMake(f8, f8.one - 4n)), true);
    t.eq(sbp.n02IsExterior(sbp.sbpWordMake(f8, f8.one + 4n)), true);
    t.eq(sbp.n02RadRecip(sbp.sbpWordMake(f8, f8.one + 4n)).bits, f8.one - 4n);
    t.eq(sbp.n02ScalarToRho(sbp.sbpWordMake(f8, 0xC0n)).bits, 0x80n);
    t.eq(sbp.n03PhaseRot90(sbp.sbpWordMake(f8, 0x10n)).bits, 0x50n);
    t.eq(sbp.n03PhaseDisp2(sbp.sbpWordMake(f8, 0xFFn)).bits, 0xFFn);
    const gx = sbp.n04GrayCircleStepXor(sbp.sbpWordMake(f8, 0xFFn)).bits;
    t.ok(gx !== 0n && (gx & (gx - 1n)) === 0n);
    t.eq(sbp.n05Lerp(o16, o16, o16, o16).bits, o16.bits);
    t.eq(sbp.n05MobiusUToR(o16).num.bits, z16.bits);
    const b1 = sbp.sbpWordMake(f8, f8.one + 5n), b2 = sbp.sbpWordMake(f8, f8.one + 3n);
    const bc = sbp.n06RebaseCompose(b1, b2);
    t.eq(bc.bits, f8.one + 8n);
    t.eq(sbp.n06RebaseRatio(bc, b2).bits, b1.bits);
    t.eq(sbp.n07CxSpiralStep(4, 4, 0xFFn), 0n);
    t.eq(sbp.n07CxGrayRecip(4, 4, 0x12n), 0x92n);
    t.eq(sbp.n07CxIsDisk(4, 4, 0x30n), true);
    t.eq(sbp.n07CxIsExterior(4, 4, 0x80n), true);
    t.eq(sbp.n07CxIsSentinel(4, 4, 0x05n), true);
    for (let s = 0n; s < 4n; s++) t.eq(sbp.n08SentProject(sbp.n08SentEmbed(f8, s)), s);
    t.eq(sbp.n08SentProject(o8), null);
    const w8p = sbp.sbpWordMake(f8, f8.one + 8n);
    t.eq(sbp.n09RadialDecay(w8p, sbp.sbpWordFromSteps(f8, 1), sbp.sbpWordFromSteps(f8, 2)).bits, f8.one - 4n);
    t.eq(sbp.n09RadialDecay(w8p, sbp.sbpWordFromSteps(f8, 1), sbp.sbpWordFromSteps(f8, 1)).bits, f8.one - 8n);
    t.eq(sbp.n09RadialDecay(w8p, z8, sbp.sbpWordFromSteps(f8, 3)).bits, f8.one);
    t.eq(sbp.n09RadialDecay(w8p, sbp.sbpWordFromSteps(f8, -3), sbp.sbpWordFromSteps(f8, 3)).bits, w8p.bits);
    t.eq(sbp.n09RadialDecay(z8, sbp.sbpWordFromSteps(f8, 1), sbp.sbpWordFromSteps(f8, 1)).bits, f8.nan);
    t.eq(sbp.sbpWordCmp(sbp.n09aSpf(sbp.sbpWordFromSteps(f16, 91)), sbp.sbpWordFromSteps(f16, 7)), 0);
    t.eq(sbp.n09aIsPrime(sbp.sbpWordFromSteps(f16, 97)), true);
    t.eq(sbp.n09aSieveCoprime([2, 3, 5].map((k) => sbp.sbpWordFromSteps(f16, k)), sbp.sbpWordFromSteps(f16, 49)), true);
    t.eq(sbp.n09bSbpRiemannSum(f8, [sbp.sbpWordMake(f8, 0xC3n), sbp.sbpWordMake(f8, 0xC5n)]).bits, 0xC4n);
    const po = sbp.n10PhaseOscPolar(f16, sbp.sbpWordFromSteps(f16, 8), sbp.sbpWordFromSteps(f16, 1), sbp.sbpWordFromSteps(f16, 2), sbp.sbpWordFromSteps(f16, 1), sbp.sbpWordFromSteps(f16, 4));
    t.eq(po.v1.bits, f16.one - 4n);
    t.eq(sbp.sbpWordCmp(po.v2, sbp.sbpWordFromSteps(f16, -2)), 0);
    t.eq(sbp.n11GaussKernel(sbp.sbpWordFromSteps(f16, 1), sbp.sbpWordFromSteps(f16, 2), z16).bits, f16.one);
    t.eq(sbp.n12QlegNegOne(sbp.sbpWordFromSteps(f16, 5)).bits, o16.bits);
    t.eq(sbp.n12QlegNegOne(sbp.sbpWordFromSteps(f16, 7)).bits, no16.bits);
    t.eq(sbp.sbpWordCmp(sbp.n12Binom(sbp.sbpWordFromSteps(f16, 10), sbp.sbpWordFromSteps(f16, 3)), sbp.sbpWordFromSteps(f16, 120)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n13Sdiv(sbp.sbpWordFromSteps(f16, -5), sbp.sbpWordFromSteps(f16, 3)), sbp.sbpWordFromSteps(f16, -2)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n13Srem(sbp.sbpWordFromSteps(f16, -5), sbp.sbpWordFromSteps(f16, 3)), sbp.sbpWordFromSteps(f16, 1)), 0);
    const km = sbp.n13KuttakaMat(sbp.sbpWordMake(f16, f16.one + 3n));
    t.eq(sbp.n13Mat2Det(km).bits, no16.bits);
    t.eq(sbp.sbpWordCmp(sbp.n13dPadovan(f16, 7), sbp.sbpWordFromSteps(f16, 5)), 0);
    const dt = sbp.n13eDtupleStep([7, 3, 5].map((k) => sbp.sbpWordFromSteps(f16, k)));
    t.eq(sbp.sbpWordCmp(dt[2], sbp.sbpWordFromSteps(f16, 1)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n13fCoprimeLift(sbp.sbpWordFromSteps(f16, 2), sbp.sbpWordFromSteps(f16, 3), sbp.sbpWordFromSteps(f16, 12)), sbp.sbpWordFromSteps(f16, 5)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n14DivisorSum(sbp.sbpWordFromSteps(f16, 12)), sbp.sbpWordFromSteps(f16, 28)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n15ChebyshevLcm(sbp.sbpWordFromSteps(f16, 6)), sbp.sbpWordFromSteps(f16, 60)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n15ChebyshevThetaPrimorial(sbp.sbpWordFromSteps(f16, 7)), sbp.sbpWordFromSteps(f16, 210)), 0);
    const blw = sbp.sbpWordMake(f16, f16.one + 5n);
    t.eq(sbp.n15VonMangoldtSbp(blw, sbp.sbpWordFromSteps(f16, 8)).bits, blw.bits);
    t.eq(sbp.n15VonMangoldtSbp(blw, sbp.sbpWordFromSteps(f16, 6)).bits, o16.bits);
    t.eq(sbp.n16IsSquarefree(sbp.sbpWordFromSteps(f16, 30)), true);
    t.eq(sbp.sbpWordCmp(sbp.n16RadProduct(sbp.sbpWordFromSteps(f16, 4), sbp.sbpWordFromSteps(f16, 9), sbp.sbpWordFromSteps(f16, 6)), sbp.sbpWordFromSteps(f16, 6)), 0);
    const hn = sbp.n17aHeckeNeighbour(sbp.sbpWordMake(f16, f16.one + 5n), z16);
    t.eq(sbp.n13Mat2Mul(hn, sbp.n17aLatAdj(hn)).m12.bits, z16.bits);
    t.eq(sbp.sbpWordCmp(sbp.n19HenselInvStep(sbp.sbpWordFromSteps(f16, 3), sbp.sbpWordFromSteps(f16, 2), sbp.sbpWordFromSteps(f16, 25)), sbp.sbpWordFromSteps(f16, 17)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n19HenselSqrtStep(sbp.sbpWordFromSteps(f16, 2), sbp.sbpWordFromSteps(f16, 3), sbp.sbpWordFromSteps(f16, 6), sbp.sbpWordFromSteps(f16, 49)), sbp.sbpWordFromSteps(f16, 10)), 0);
    t.eq(sbp.sbpWordIsZero(sbp.n20aNormSum(sbp.sbpWordFromSteps(f16, 7), sbp.sbpWordFromSteps(f16, 2), 3)), true);
    t.eq(sbp.sbpWordCmp(sbp.n21SigmaPow(2, sbp.sbpWordFromSteps(f16, 6)), sbp.sbpWordFromSteps(f16, 50)), 0);
    t.eq(sbp.sbpWordCmp(sbp.n21UhpCuspSteps(sbp.sbpWordFromSteps(f16, 7), sbp.sbpWordFromSteps(f16, 3)), sbp.sbpWordFromSteps(f16, 2)), 0);
    const ew = { a: z16, b: o16 };
    t.eq(sbp.n21aEisIsUnit(ew), true);
    t.eq(sbp.n21aEisMul(ew, ew).a.bits, no16.bits);
    t.eq(sbp.n22WalshChar(sbp.sbpWordMake(f8, 3n), sbp.sbpWordMake(f8, 5n)).bits, f8.negOne);
    t.eq(sbp.n23IdeleNorm(sbp.sbpWordMake(f8, f8.one + 7n), [sbp.sbpWordMake(f8, f8.one + 2n), sbp.sbpWordMake(f8, f8.one + 5n)]).bits, o8.bits);
    t.eq(sbp.n24IdeleEven(sbp.sbpWordMake(f8, f8.one + 7n)).bits, z8.bits);
    t.eq(sbp.n25RayNorm2(o16, z16).bits, o16.bits);
    t.eq(sbp.n26Chi5Polar(8, sbp.sbpWordFromSteps(f16, 2)).theta, 64n);
    t.eq(sbp.n26Chi5Polar(8, sbp.sbpWordFromSteps(f16, 5)).isZero, true);
    const ps5 = sbp.n26Chi5PartialSum(sbp.sbpWordFromSteps(f16, 5));
    t.eq(sbp.sbpWordIsZero(ps5.v1), true);
    t.eq(sbp.sbpWordIsZero(ps5.v2), true);
    t.eq(sbp.n27CayleyU(o16, o16).num.bits, z16.bits);
    t.eq(sbp.n28SinhOffset(o8).bits, z8.bits);
    t.eq(sbp.n28PellNorm(sbp.sbpWordMake(f16, f16.one + 2n), o16, z16).bits, o16.bits);
    t.eq(sbp.sbpWordCmp(sbp.n29CurveGenus(sbp.sbpWordFromSteps(f16, 4)), sbp.sbpWordFromSteps(f16, 3)), 0);
    t.eq(sbp.n30EcOnCurve(no16, z16, z16, z16), true);
    const ep3 = sbp.n30EcAddMod(sbp.sbpWordFromSteps(f16, 17), sbp.sbpWordFromSteps(f16, 2),
      { inf: false, x: sbp.sbpWordFromSteps(f16, 5), y: sbp.sbpWordFromSteps(f16, 1) },
      { inf: false, x: sbp.sbpWordFromSteps(f16, 6), y: sbp.sbpWordFromSteps(f16, 3) });
    t.eq(ep3.inf, false);
    t.eq(sbp.sbpWordCmp(ep3.x, sbp.sbpWordFromSteps(f16, 10)), 0);
    t.eq(sbp.sbpWordCmp(ep3.y, sbp.sbpWordFromSteps(f16, 6)), 0);
    t.eq(sbp.n30AgmGeo(sbp.sbpWordMake(f16, f16.one + 4n), sbp.sbpWordMake(f16, f16.one + 12n)).bits, f16.one + 8n);
    t.eq(sbp.n30AgmGeo(z16, o16).bits, f16.nan);
    const sm = { m11: sbp.sbpWordFromSteps(f16, 1), m12: sbp.sbpWordFromSteps(f16, 2), m21: z16, m22: sbp.sbpWordFromSteps(f16, 5) };
    t.eq(sbp.n31Mat2RankMod(sbp.sbpWordFromSteps(f16, 5), sm), 1);
    t.eq(sbp.n32DualReadingStep(sbp.sbpWordMake(f8, 0x85n), sbp.sbpWordMake(f8, 0x8An)).bits, 0x8An);
    t.eq(sbp.n32GeoReadingStep(sbp.sbpWordMake(f8, f8.one + 3n), sbp.sbpWordMake(f8, f8.one + 8n)).bits, f8.one + 8n);
    const gm = { g11: sbp.sbpWordMake(f16, f16.one + 2n), g12: sbp.sbpWordMake(f16, f16.one + 1n), g22: sbp.sbpWordMake(f16, f16.one + 3n) };
    t.eq(sbp.n33M2PosDef(gm), true);
    t.eq(sbp.n33M2Pullback({ m11: z16, m12: o16, m21: o16, m22: z16 }, gm).g11.bits, gm.g22.bits);
    t.eq(sbp.n33Einstein4dTrace(z16, o16).bits, sbp.sbpWordScaleNat(o16, 4n).bits);
  }
}

/** Run the full JS SDK suite (unit tests + Rocq vectors + BigInt-vs-U32 parity). */
export function runSbpSuite(vecs) {
  const unitTracker = createAssertionCounter();
  runPresetAndRegressionTests(unitTracker);
  runCylinderAndAnalyticTests(unitTracker);
  runPureSbpLinesTests(unitTracker);
  const vecRes = runRocqVectorSuite(vecs);
  const u32ParityChecks = runU32ParitySuite();
  const unitChecks = unitTracker.count();
  return {
    unitChecks,
    vecChecks: vecRes.checks,
    vecGroups: vecRes.groups,
    u32ParityChecks,
    totalChecks: unitChecks + vecRes.checks + u32ParityChecks,
  };
}

if (isCliMain(import.meta.url)) {
  const fs = await import("node:fs");
  const path = await import("node:path");
  const { fileURLToPath } = await import("node:url");
  const __dirname = path.dirname(fileURLToPath(import.meta.url));
  const vecs = JSON.parse(fs.readFileSync(path.join(__dirname, "..", "vectors.json"), "utf8"));
  const res = runSbpSuite(vecs);
  console.log(`JS SDK: all unit tests + ${res.vecChecks} Rocq 9.1.1 ground-truth + ${res.u32ParityChecks} BigInt-vs-U32 parity assertions PASSED`);
}
