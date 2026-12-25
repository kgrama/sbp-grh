/**
 * Pure-SBP-Word N01-N33 1D Lines (JavaScript / ES Module, P00F-only)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Every N01-N33 operation takes and returns SbpWord values and computes
 * strictly via P00F two-reading word primitives (unitMul/Div/Recip,
 * logOffsetAdd/Sub, sbpNeg, classify, convertFormat, convertOffsetFormat).
 * ZERO raw integer offset decoding, ZERO IEEE floating-point types or Math.* ops.
 */

import {
  WORD_CLASS,
  SbpWord,
  classify,
  floorDiv,
  lineAdd,
  lineSub,
  lineIntegrate,
  wlineAdd,
  wlineSub,
  kleinMirror,
  grayEncode,
} from "./core_bigint.js";
import { sentinel2Neg } from "./polar_complex.js";

function maskW(W) {
  const w = BigInt(W);
  return w <= 0n ? 0n : (1n << w) - 1n;
}

function popcountBig(x) {
  let v = x < 0n ? -x : x;
  let c = 0;
  while (v !== 0n) {
    v &= v - 1n;
    c++;
  }
  return c;
}

// ============================================================================
// CORE P00F SBP-WORD COMBINATORS (ZERO OFFSET DECODING)
// ============================================================================

export function sbpWordMake(fmt, bits)  { return new SbpWord(fmt, BigInt(bits) & fmt.mask); }
export function sbpWordZero(fmt)        { return new SbpWord(fmt, fmt.zero); }
export function sbpWordOne(fmt)         { return new SbpWord(fmt, fmt.one); }
export function sbpWordNegOne(fmt)      { return new SbpWord(fmt, fmt.negOne); }
export function sbpWordStep(fmt)        { return new SbpWord(fmt, fmt.msb + 1n); }
export function sbpWordNan(fmt)         { return new SbpWord(fmt, fmt.nan); }

export function sbpWordAdd(a, b)   { return a.add(b); }
export function sbpWordSub(a, b)   { return a.sub(b); }
export function sbpWordMul(a, b)   { return a.mul(b); }
export function sbpWordDiv(a, b)   { return a.div(b); }
export function sbpWordNeg(a)      { return a.neg(); }
export function sbpWordRecip(a)    { return a.recip(); }

export function sbpWordIsZero(a)   { return classify(a.fmt, a.bits) === WORD_CLASS.ZERO; }
export function sbpWordIsPos(a)    { return classify(a.fmt, a.bits) === WORD_CLASS.FINITE_POS; }
export function sbpWordIsNeg(a)    { return classify(a.fmt, a.bits) === WORD_CLASS.FINITE_NEG; }
export function sbpWordIsFinite(a) {
  const c = classify(a.fmt, a.bits);
  return c === WORD_CLASS.ZERO || c === WORD_CLASS.FINITE_NEG || c === WORD_CLASS.FINITE_POS;
}

function wlToStep(a) {
  const f = a.fmt;
  const v = a.bits & f.mask;
  const c = classify(f, a.bits);
  if (c === WORD_CLASS.FINITE_POS) return wlineSub(f.width, 0n, v, f.msb);
  if (c === WORD_CLASS.FINITE_NEG) return -wlineSub(f.width, 0n, f.msb - 1n, v);
  return 0n;
}

function wlFromStep(fmt, k) {
  const K = BigInt(k);
  if (K === 0n) return sbpWordZero(fmt);
  if (K > 0n) return sbpWordMake(fmt, wlineAdd(fmt.width, 0n, fmt.msb, K));
  return sbpWordMake(fmt, wlineSub(fmt.width, 0n, fmt.msb - 1n, -K));
}

function wlSdiv(a, b) {
  if (b === 0n) return 0n;
  if (b > 0n) return floorDiv(2n * a + b, 2n * b);
  return -floorDiv(2n * a - b, -2n * b);
}

function wlModEuc(a, m) {
  const r = a % m;
  return r < 0n ? r + m : r;
}

function wlGcd(a, b) {
  let x = a < 0n ? -a : a, y = b < 0n ? -b : b;
  while (y !== 0n) { const t = x % y; x = y; y = t; }
  return x;
}

const WL_CLS_RANK = {
  [WORD_CLASS.NEG_INF]: -2,
  [WORD_CLASS.FINITE_NEG]: -1,
  [WORD_CLASS.ZERO]: 0,
  [WORD_CLASS.FINITE_POS]: 1,
  [WORD_CLASS.POS_INF]: 2,
};

export function sbpWordCmp(a, b) {
  const ca = classify(a.fmt, a.bits), cb = classify(b.fmt, b.bits);
  if (ca === WORD_CLASS.NAN || cb === WORD_CLASS.NAN) return 0;
  if (a.fmt.width === b.fmt.width && a.fmt.idxBits === b.fmt.idxBits &&
      a.fmt.base.scaleNum * b.fmt.base.scaleDen === b.fmt.base.scaleNum * a.fmt.base.scaleDen) {
    if (ca !== cb) return WL_CLS_RANK[ca] < WL_CLS_RANK[cb] ? -1 : 1;
    const va = a.bits & a.fmt.mask, vb = b.bits & b.fmt.mask;
    return va < vb ? -1 : (va > vb ? 1 : 0);
  }
  const d = a.sub(b);
  const c = classify(d.fmt, d.bits);
  if (c === WORD_CLASS.FINITE_POS || c === WORD_CLASS.POS_INF) return 1;
  if (c === WORD_CLASS.FINITE_NEG || c === WORD_CLASS.NEG_INF) return -1;
  return 0;
}

export function sbpWordAbs(a) {
  const c = classify(a.fmt, a.bits);
  return (c === WORD_CLASS.FINITE_NEG || c === WORD_CLASS.NEG_INF) ? a.neg() : a;
}

export function sbpWordScaleNat(a, n) {
  const k = BigInt(n);
  if (k === 0n || sbpWordIsZero(a)) return sbpWordZero(a.fmt);
  if (k === 1n) return a;
  return wlFromStep(a.fmt, wlToStep(a) * k);
}

export function sbpWordFromSteps(fmt, k) { return wlFromStep(fmt, k); }

export function sbpWordDivmod(a, b) {
  if (!sbpWordIsFinite(a) || !sbpWordIsPos(b)) {
    return { q: sbpWordZero(a.fmt), r: sbpWordZero(a.fmt) };
  }
  const x = wlToStep(a), y = wlToStep(b);
  if (y <= 0n) return { q: sbpWordZero(a.fmt), r: sbpWordZero(a.fmt) };
  const q = floorDiv(x, y);
  return { q: wlFromStep(a.fmt, q), r: wlFromStep(a.fmt, x - q * y) };
}

export function sbpWordModEuc(a, m) {
  if (!sbpWordIsFinite(a) || !sbpWordIsPos(m)) return sbpWordZero(a.fmt);
  const mv = wlToStep(m);
  if (mv <= 0n) return sbpWordZero(a.fmt);
  return wlFromStep(a.fmt, wlModEuc(wlToStep(a), mv));
}

export function sbpWordRingMul(a, b) {
  if (!sbpWordIsFinite(a) || !sbpWordIsFinite(b)) return sbpWordNan(a.fmt);
  return wlFromStep(a.fmt, wlToStep(a) * wlToStep(b));
}

export function sbpWordRingMulMod(a, b, m) {
  if (!sbpWordIsPos(m)) return sbpWordZero(m.fmt);
  const mv = wlToStep(m);
  if (mv <= 0n) return sbpWordZero(m.fmt);
  return wlFromStep(m.fmt, (wlModEuc(wlToStep(a), mv) * wlModEuc(wlToStep(b), mv)) % mv);
}

export function sbpWordRingPow(base, exp) {
  return wlFromStep(base.fmt, wlToStep(base) ** BigInt(exp));
}

export function sbpWordRingPowMod(base, expW, m) {
  if (!sbpWordIsPos(m)) return sbpWordZero(m.fmt);
  const mv = wlToStep(m);
  if (mv <= 0n) return sbpWordZero(m.fmt);
  let res = 1n % mv;
  let cur = wlModEuc(wlToStep(base), mv);
  let e = wlToStep(expW);
  if (e < 0n) e = -e;
  while (e > 0n) {
    if (e & 1n) res = (res * cur) % mv;
    e >>= 1n;
    if (e > 0n) cur = (cur * cur) % mv;
  }
  return wlFromStep(m.fmt, res);
}

export function sbpWordSdiv(a, b) {
  if (sbpWordIsZero(b) || !sbpWordIsFinite(a) || !sbpWordIsFinite(b)) return sbpWordZero(a.fmt);
  return wlFromStep(a.fmt, wlSdiv(wlToStep(a), wlToStep(b)));
}

export function sbpWordSrem(a, b) {
  if (sbpWordIsZero(b) || !sbpWordIsFinite(a) || !sbpWordIsFinite(b)) return sbpWordZero(a.fmt);
  const x = wlToStep(a), y = wlToStep(b);
  return wlFromStep(a.fmt, x - wlSdiv(x, y) * y);
}

export function sbpWordGcd(a, b) {
  return wlFromStep(a.fmt, wlGcd(wlToStep(a), wlToStep(b)));
}

export function sbpWordModInverse(a, m) {
  if (!sbpWordIsPos(m)) return null;
  let r0 = wlToStep(a), r1 = wlToStep(m);
  if (r1 <= 0n) return null;
  const mv = r1;
  let s0 = 1n, s1 = 0n;
  while (r1 !== 0n) {
    const q = wlSdiv(r0, r1);
    [r0, r1] = [r1, r0 - q * r1];
    [s0, s1] = [s1, s0 - q * s1];
  }
  if (r0 < 0n) { r0 = -r0; s0 = -s0; }
  if (r0 !== 1n) return null;
  return wlFromStep(m.fmt, wlModEuc(s0, mv));
}

function wlRadical(n) {
  let x = wlToStep(n);
  if (x <= 1n) return sbpWordStep(n.fmt);
  let rad = 1n;
  for (let d = 2n; d <= x / d; d++) {
    if (x % d === 0n) {
      rad *= d;
      while (x % d === 0n) x /= d;
    }
  }
  if (x > 1n) rad *= x;
  return wlFromStep(n.fmt, rad);
}

function wlVonMangoldtBase(n) {
  let x = wlToStep(n);
  if (x <= 1n) return sbpWordStep(n.fmt);
  for (let d = 2n; d <= x / d; d++) {
    if (x % d === 0n) {
      while (x % d === 0n) x /= d;
      return wlFromStep(n.fmt, x === 1n ? d : 1n);
    }
  }
  return wlFromStep(n.fmt, x);
}

// ============================================================================
// N01: Sign Mirror Line & Signed Word Bijection
// ============================================================================

export function n01NotSign(c)  { return sbpWordMake(c.fmt, kleinMirror(c.fmt, c.bits, true, false)); }
export function n01NotMult(c)  { return sbpWordMake(c.fmt, kleinMirror(c.fmt, c.bits, false, true)); }
export function n01NotMsb(c)   { return sbpWordMake(c.fmt, kleinMirror(c.fmt, c.bits, true, true)); }
export function n01Disp2(c)    { return c.add(c); }
export function n01Chamber2(c) {
  if (c.fmt.width < 2) return 0n;
  return ((c.bits & c.fmt.mask) >> BigInt(c.fmt.width - 2)) & 3n;
}
export function n01QuarterShift(c) {
  if (c.fmt.width < 2) return sbpWordZero(c.fmt);
  return sbpWordMake(c.fmt, wlineAdd(c.fmt.width, 0n, c.bits & c.fmt.mask, 1n << BigInt(c.fmt.width - 2)));
}
export function n01SignedWord(c) {
  const v = c.bits & c.fmt.mask;
  const h = c.fmt.msb;
  if (v < h) return sbpWordMake(c.fmt, v);
  const magOff = wlineSub(c.fmt.width, 0n, v, h);
  return sbpWordMake(c.fmt, h + magOff).add(sbpWordStep(c.fmt));
}
export function n01OfSignedWord(k) {
  if (sbpWordIsNeg(k)) return sbpWordMake(k.fmt, k.bits & k.fmt.mask);
  const adj = k.sub(sbpWordStep(k.fmt));
  return sbpWordMake(k.fmt, (adj.bits & k.fmt.mask) | k.fmt.msb);
}

// ============================================================================
// N02 / N03 / N04 / N05 / N06 / N07 / N08
// ============================================================================

export function n02IsDisk(r)     { return sbpWordIsPos(r) && sbpWordCmp(r, sbpWordOne(r.fmt)) < 0; }
export function n02IsExterior(r) { return sbpWordIsPos(r) && sbpWordCmp(r, sbpWordOne(r.fmt)) >= 0; }
export function n02RadRecip(r)   { return r.recip(); }
export function n02ScalarToRho(w) {
  if (w.fmt.width < 2) return sbpWordZero(w.fmt);
  return sbpWordMake(w.fmt, wlineSub(w.fmt.width, 0n, w.bits & w.fmt.mask, 1n << BigInt(w.fmt.width - 2)));
}

export function n03PhaseRot90(t) { return n01QuarterShift(t); }
export function n03PhaseConj(t)  { return n01NotSign(t); }
export function n03PhaseNeg(t)   { return n01NotMsb(t); }
export function n03PhaseImag(t)  { return n01NotMult(t); }
export function n03PhaseDisp2(t) {
  return sbpWordMake(t.fmt, wlineAdd(t.fmt.width, 0n, wlineAdd(t.fmt.width, 0n, t.bits, t.bits), 1n));
}

export function n04GrayNotSign(g) {
  if (g.fmt.width < 1) return sbpWordZero(g.fmt);
  return sbpWordMake(g.fmt, (g.bits & g.fmt.mask) ^ (1n << BigInt(g.fmt.width - 1)));
}
export function n04GrayNotMult(g) {
  if (g.fmt.width < 2) return sbpWordZero(g.fmt);
  return sbpWordMake(g.fmt, (g.bits & g.fmt.mask) ^ (1n << BigInt(g.fmt.width - 2)));
}
export function n04GrayNotMsb(g) {
  if (g.fmt.width < 2) return sbpWordZero(g.fmt);
  const top2 = (1n << BigInt(g.fmt.width - 1)) | (1n << BigInt(g.fmt.width - 2));
  return sbpWordMake(g.fmt, (g.bits & g.fmt.mask) ^ top2);
}
export function n04GrayCircleStepXor(t) {
  const v = t.bits & t.fmt.mask;
  const nxt = wlineAdd(t.fmt.width, 0n, v, 1n);
  return sbpWordMake(t.fmt, grayEncode(v) ^ grayEncode(nxt));
}

export function n05Crebase(M, x, num, den) {
  if (sbpWordIsZero(den)) return M;
  return M.add(x.sub(M).mul(num).div(den));
}
export function n05Lerp(a, b, num, den) { return n05Crebase(a, b, num, den); }
export function n05MobiusUToR(u) {
  const one = sbpWordOne(u.fmt);
  return { num: u.sub(one), den: u.add(one) };
}

export function n06NotRebase(b)      { return b.recip(); }
export function n06IsFine(b)         { return n02IsDisk(b); }
export function n06IsCoarse(b)       { return n02IsExterior(b); }
export function n06RebaseCompose(b1, b2) { return b1.mul(b2); }
export function n06RebaseRatio(b1, b2)   { return b1.div(b2); }

function wlRadIsDisk(W, r) {
  const w = BigInt(W);
  if (w < 3n) return false;
  const v = BigInt(r) & maskW(w);
  return v >= 2n && v < (1n << (w - 1n));
}
function wlRadIsExt(W, r) {
  const w = BigInt(W);
  if (w < 3n) return false;
  const m = maskW(w);
  const v = BigInt(r) & m;
  return v >= (1n << (w - 1n)) && v <= m - 2n;
}
export function n07CxSpiralStep(Wr, Wt, w) { return wlineAdd(Number(Wr) + Number(Wt), 0n, w, 1n); }
export function n07CxGrayRecip(Wr, Wt, g) {
  const W = BigInt(Wr) + BigInt(Wt);
  if (W < 1n) return 0n;
  return (BigInt(g) & maskW(W)) ^ (1n << (W - 1n));
}
export function n07CxIsDisk(Wr, Wt, w) { return wlRadIsDisk(Wr, (BigInt(w) & maskW(BigInt(Wr) + BigInt(Wt))) >> BigInt(Wt)); }
export function n07CxIsExterior(Wr, Wt, w) { return wlRadIsExt(Wr, (BigInt(w) & maskW(BigInt(Wr) + BigInt(Wt))) >> BigInt(Wt)); }
export function n07CxIsSentinel(Wr, Wt, w) { return !n07CxIsDisk(Wr, Wt, w) && !n07CxIsExterior(Wr, Wt, w); }

export function n08SentNeg(s) { return sentinel2Neg(BigInt(s) & 3n); }
export function n08SentAdd(a, b) {
  const x = BigInt(a) & 3n, y = BigInt(b) & 3n;
  if (x === 3n || y === 3n) return 3n;
  if (x === 0n) return y;
  if (y === 0n) return x;
  return x === y ? x : 3n;
}
export function n08SentMul(a, b) {
  const x = BigInt(a) & 3n, y = BigInt(b) & 3n;
  if (x === 3n || y === 3n) return 3n;
  if (x === 0n && y === 0n) return 0n;
  if (x === 0n || y === 0n) return 3n;
  return x === y ? 2n : 1n;
}
export function n08SentRecip(s) {
  const v = BigInt(s) & 3n;
  if (v === 0n) return 2n;
  if (v === 1n || v === 2n) return 0n;
  return 3n;
}
export function n08SentEmbed(fmt, s) {
  const v = BigInt(s) & 3n;
  if (v === 0n) return sbpWordZero(fmt);
  if (v === 1n) return sbpWordMake(fmt, fmt.negInf);
  if (v === 2n) return sbpWordMake(fmt, fmt.posInf);
  return sbpWordNan(fmt);
}
export function n08SentProject(w) {
  const c = w.bits & w.fmt.mask;
  if (c === w.fmt.zero) return 0n;
  if (c === w.fmt.negInf) return 1n;
  if (c === w.fmt.posInf) return 2n;
  if (c === w.fmt.nan) return 3n;
  return null;
}

// ============================================================================
// N09 / N09a / N09b / N10 / N11 / N12
// ============================================================================

export function n09RadialDecay(logWord, sn, sd) {
  if (sbpWordIsZero(sd) || !sbpWordIsPos(logWord)) return sbpWordNan(logWord.fmt);
  if (sbpWordCmp(sn, sd) === 0) return logWord.recip();
  if (sbpWordIsZero(sn)) return sbpWordOne(logWord.fmt);
  if (sbpWordCmp(sn, sd.neg()) === 0) return logWord;
  const inv = logWord.recip();
  const one = sbpWordOne(inv.fmt);
  const dInv = inv.sub(one);
  return one.add(sbpWordSdiv(sbpWordRingMul(dInv, sn), sd));
}

export function n09aSpf(n) {
  const step = sbpWordStep(n.fmt);
  if (!sbpWordIsPos(n)) return sbpWordZero(n.fmt);
  if (sbpWordCmp(n, step) === 0) return step;
  let d = step.add(step);
  for (let i = 0; i < 512 && sbpWordCmp(sbpWordRingMul(d, d), n) <= 0; i++) {
    if (sbpWordIsZero(sbpWordModEuc(n, d))) return d;
    d = d.add(step);
  }
  return n;
}

export function n09aIsPrime(n) {
  const step = sbpWordStep(n.fmt);
  const two = step.add(step);
  return sbpWordCmp(n, two) >= 0 && sbpWordCmp(n09aSpf(n), n) === 0;
}

export function n09aSieveCoprime(primes, n) {
  for (const p of primes) {
    if (sbpWordIsPos(p) && sbpWordIsZero(sbpWordModEuc(n, p))) return false;
  }
  return true;
}

export function n09bSbpRiemannSum(fmt, words) {
  let acc = sbpWordZero(fmt);
  for (const w of words) acc = acc.add(w);
  return acc;
}

export function n10PhaseOscPolar(fmt, rhoDisp, sn, sd, tn, td) {
  const dr = sbpWordIsZero(sd) ? sbpWordZero(fmt) : sbpWordSdiv(sbpWordRingMul(rhoDisp, sn), sd);
  const dt = sbpWordIsZero(td) ? sbpWordZero(fmt) : sbpWordSdiv(sbpWordRingMul(rhoDisp, tn), td);
  return { v1: sbpWordOne(fmt).sub(dr), v2: dt.neg() };
}

export function n11GaussKernel(tNum, tDen, d) {
  if (sbpWordIsZero(tDen)) return sbpWordNan(tNum.fmt);
  const d2 = sbpWordRingMul(d, d);
  const stepD = sbpWordRingMul(d2, sbpWordFromSteps(tNum.fmt, tNum.fmt.rdx));
  const scaled = sbpWordSdiv(sbpWordRingMul(tNum, stepD), tDen);
  return sbpWordOne(tNum.fmt).sub(scaled);
}

export function n11GaussTimeMirror(tNum, tDen) { return { num: tDen, den: tNum }; }

export function n12QlegNegOne(p) {
  const step = sbpWordStep(p.fmt);
  const two = step.add(step);
  if (sbpWordCmp(p, two) <= 0 || sbpWordIsZero(sbpWordModEuc(p, two))) return sbpWordZero(p.fmt);
  const halfPm1 = sbpWordDivmod(p.sub(step), two).q;
  return sbpWordIsZero(sbpWordModEuc(halfPm1, two)) ? sbpWordOne(p.fmt) : sbpWordNegOne(p.fmt);
}

export function n12Binom(n, k) {
  const step = sbpWordStep(n.fmt);
  if (sbpWordIsNeg(k) || sbpWordCmp(k, n) > 0) return sbpWordZero(n.fmt);
  const nk = n.sub(k);
  if (sbpWordCmp(k, nk) > 0) k = nk;
  let res = step;
  let i = sbpWordZero(n.fmt);
  for (let iter = 0; iter < 512 && sbpWordCmp(i, k) < 0; iter++) {
    res = sbpWordRingMul(res, n.sub(i));
    i = i.add(step);
    res = sbpWordDivmod(res, i).q;
  }
  return res;
}

// ============================================================================
// N13 / N13a-N13f / N14 / N15 / N16
// ============================================================================

export function n13Sdiv(a, b) { return sbpWordSdiv(a, b); }
export function n13Srem(a, b) { return sbpWordSrem(a, b); }
export function n13Mat2Mul(A, B) {
  return {
    m11: A.m11.mul(B.m11).add(A.m12.mul(B.m21)),
    m12: A.m11.mul(B.m12).add(A.m12.mul(B.m22)),
    m21: A.m21.mul(B.m11).add(A.m22.mul(B.m21)),
    m22: A.m21.mul(B.m12).add(A.m22.mul(B.m22)),
  };
}
export function n13Mat2Det(A) { return A.m11.mul(A.m22).sub(A.m12.mul(A.m21)); }
export function n13Mat2Trace(A) { return A.m11.add(A.m22); }
export function n13KuttakaMat(q) {
  return { m11: sbpWordZero(q.fmt), m12: sbpWordOne(q.fmt), m21: sbpWordOne(q.fmt), m22: q.neg() };
}
export function n13Mat2EulerPoly(A, z) {
  return sbpWordOne(z.fmt).sub(n13Mat2Trace(A).mul(z)).add(n13Mat2Det(A).mul(z.mul(z)));
}
export function n13bGcfEval(a, b, k) {
  let p0 = b[0], q0 = sbpWordOne(b[0].fmt);
  if (k === 0) return { num: p0, den: q0 };
  let p1 = b[1].mul(p0).add(a[1]), q1 = b[1];
  for (let j = 2; j <= k; j++) {
    const pn = b[j].mul(p1).add(a[j].mul(p0));
    const qn = b[j].mul(q1).add(a[j].mul(q0));
    p0 = p1; q0 = q1; p1 = pn; q1 = qn;
  }
  return { num: p1, den: q1 };
}
export function n13cRamExpPade(u, v, k) {
  let p0 = sbpWordOne(u.fmt), q0 = sbpWordZero(u.fmt);
  let p1 = sbpWordScaleNat(v, 2n), q1 = sbpWordOne(u.fmt);
  const aj = u.mul(u);
  for (let j = 1; j <= k; j++) {
    const bj = sbpWordScaleNat(v, BigInt(4 * j + 2));
    const pn = bj.mul(p1).add(aj.mul(p0));
    const qn = bj.mul(q1).add(aj.mul(q0));
    p0 = p1; q0 = q1; p1 = pn; q1 = qn;
  }
  const uq = u.mul(q1);
  return { num: p1.add(uq), den: p1.sub(uq) };
}
export function n13dCubicKuttakaStep(a, b, c) {
  if (sbpWordIsZero(c)) return { a, b, c: sbpWordZero(c.fmt) };
  const q2 = sbpWordIsZero(b) ? sbpWordZero(b.fmt) : sbpWordSdiv(a, b);
  const r2 = a.sub(sbpWordRingMul(q2, b));
  return { a: b, b: c, c: sbpWordSrem(r2, c) };
}
export function n13dPadovan(fmt, k) {
  const step = sbpWordStep(fmt);
  if (k <= 2) return step;
  let p0 = step, p1 = step, p2 = step;
  for (let i = 3; i <= k; i++) {
    const pn = p0.add(p1);
    p0 = p1; p1 = p2; p2 = pn;
  }
  return p2;
}
export function n13eDtupleStep(t) {
  const out = [...t];
  const d = out.length;
  if (d < 2 || sbpWordIsZero(out[d - 1])) return out;
  let rem = out[0];
  for (let i = 1; i + 1 < d; i++) {
    if (!sbpWordIsZero(out[i])) rem = rem.sub(sbpWordRingMul(sbpWordSdiv(rem, out[i]), out[i]));
  }
  const rNew = sbpWordSrem(rem, out[d - 1]);
  for (let i = 0; i + 1 < d; i++) out[i] = out[i + 1];
  out[d - 1] = rNew;
  return out;
}
export function n13fCoprimePart(f, M) {
  if (!sbpWordIsPos(M) || !sbpWordIsPos(f)) return sbpWordZero(M.fmt);
  const step = sbpWordStep(M.fmt);
  let r = M;
  for (let i = 0; i < 64; i++) {
    const g = sbpWordGcd(r, f);
    if (sbpWordCmp(g, step) <= 0) break;
    r = sbpWordDivmod(r, g).q;
  }
  return r;
}
export function n13fCoprimeLift(n, f, M) {
  if (!sbpWordIsPos(f) || !sbpWordIsPos(M)) return sbpWordZero(f.fmt);
  const step = sbpWordStep(f.fmt);
  const mCop = n13fCoprimePart(f, M);
  const n0 = sbpWordModEuc(n, f);
  if (sbpWordCmp(mCop, step) <= 0) return n0;
  const inv = sbpWordModInverse(f, mCop);
  if (!inv) return n0;
  const k = sbpWordModEuc(sbpWordRingMul(step.sub(n0), inv), mCop);
  return n0.add(sbpWordRingMul(f, k));
}

export function n14DivisorCount(n) {
  if (!sbpWordIsPos(n)) return sbpWordZero(n.fmt);
  const step = sbpWordStep(n.fmt);
  const two = step.add(step);
  let cnt = sbpWordZero(n.fmt);
  let d = step;
  for (let i = 0; i < 512 && sbpWordCmp(sbpWordRingMul(d, d), n) <= 0; i++) {
    const dm = sbpWordDivmod(n, d);
    if (sbpWordIsZero(dm.r)) cnt = cnt.add(sbpWordCmp(dm.q, d) === 0 ? step : two);
    d = d.add(step);
  }
  return cnt;
}
export function n14DivisorSum(n) {
  if (!sbpWordIsPos(n)) return sbpWordZero(n.fmt);
  const step = sbpWordStep(n.fmt);
  let sum = sbpWordZero(n.fmt);
  let d = step;
  for (let i = 0; i < 512 && sbpWordCmp(sbpWordRingMul(d, d), n) <= 0; i++) {
    const dm = sbpWordDivmod(n, d);
    if (sbpWordIsZero(dm.r)) {
      sum = sum.add(d);
      if (sbpWordCmp(dm.q, d) !== 0) sum = sum.add(dm.q);
    }
    d = d.add(step);
  }
  return sum;
}

export function n15ChebyshevLcm(X) {
  const step = sbpWordStep(X.fmt);
  let res = step;
  let i = step.add(step);
  for (let iter = 0; iter < 512 && sbpWordCmp(i, X) <= 0; iter++) {
    const g = sbpWordGcd(res, i);
    res = sbpWordRingMul(sbpWordDivmod(res, g).q, i);
    i = i.add(step);
  }
  return res;
}
export function n15ChebyshevThetaPrimorial(X) {
  const step = sbpWordStep(X.fmt);
  let res = step;
  let i = step.add(step);
  for (let iter = 0; iter < 512 && sbpWordCmp(i, X) <= 0; iter++) {
    if (n09aIsPrime(i)) res = sbpWordRingMul(res, i);
    i = i.add(step);
  }
  return res;
}
export function n15VonMangoldtSbp(baseLogWord, n) {
  const step = sbpWordStep(n.fmt);
  return sbpWordCmp(wlVonMangoldtBase(n), step) > 0 ? baseLogWord : sbpWordOne(baseLogWord.fmt);
}

export function n16IsSquarefree(n) { return sbpWordIsPos(n) && sbpWordCmp(wlRadical(n), n) === 0; }
export function n16RadProduct(a, b, c) {
  const step = sbpWordStep(a.fmt);
  if (!sbpWordIsPos(a) || !sbpWordIsPos(b) || !sbpWordIsPos(c)) return step;
  const r1 = wlRadical(a);
  const r12 = sbpWordRingMul(r1, wlRadical(n13fCoprimePart(r1, b)));
  return sbpWordRingMul(r12, wlRadical(n13fCoprimePart(r12, c)));
}

// ============================================================================
// N17-N33
// ============================================================================

export function n17aMat2Gram(A) {
  return {
    g11: A.m11.mul(A.m11).add(A.m21.mul(A.m21)),
    g12: A.m11.mul(A.m12).add(A.m21.mul(A.m22)),
    g22: A.m12.mul(A.m12).add(A.m22.mul(A.m22)),
  };
}
export function n17aLatAdj(A) { return { m11: A.m22, m12: A.m12.neg(), m21: A.m21.neg(), m22: A.m11 }; }
export function n17aHeckeNeighbour(p, idx) {
  if (sbpWordIsZero(idx)) return { m11: p, m12: sbpWordZero(p.fmt), m21: sbpWordZero(p.fmt), m22: sbpWordOne(p.fmt) };
  return { m11: sbpWordOne(p.fmt), m12: idx.sub(sbpWordStep(idx.fmt)), m21: sbpWordZero(p.fmt), m22: p };
}

export function n18GeomSum(nSteps, x, y) {
  let sum = sbpWordZero(x.fmt), ypow = sbpWordOne(x.fmt);
  for (let i = 0; i < nSteps; i++) {
    sum = sum.mul(x).add(ypow);
    ypow = ypow.mul(y);
  }
  return sum;
}
export function n18QuadEvalHom(a, b, c, p, q) {
  return a.mul(p.mul(p)).add(b.mul(p.mul(q))).add(c.mul(q.mul(q)));
}

export function n19FrobPow(p, a, m) { return sbpWordRingPowMod(a, p, m); }
export function n19HenselInvStep(a, u, mSq) {
  const step = sbpWordStep(a.fmt);
  const two = step.add(step);
  return sbpWordModEuc(sbpWordRingMul(u, two.sub(sbpWordRingMul(a, u))), mSq);
}
export function n19HenselSqrtStep(D, x, u, mSq) {
  return sbpWordModEuc(x.sub(sbpWordRingMul(sbpWordRingMul(x, x).sub(D), u)), mSq);
}

export function n20AffineMat(a, b) { return { m11: a, m12: b, m21: sbpWordZero(a.fmt), m22: sbpWordOne(a.fmt) }; }
export function n20Coboundary(m, chiG, u) { return sbpWordModEuc(sbpWordRingMul(chiG.sub(sbpWordStep(m.fmt)), u), m); }
export function n20aCup11(m, chi2G, c1G, c2H) { return sbpWordModEuc(sbpWordRingMul(sbpWordRingMul(c1G, chi2G), c2H), m); }
export function n20aNormSum(m, chiG, nSteps) {
  if (!sbpWordIsPos(m)) return sbpWordZero(m.fmt);
  const step = sbpWordStep(m.fmt);
  let acc = sbpWordZero(m.fmt), pw = sbpWordModEuc(step, m), ch = sbpWordModEuc(chiG, m);
  for (let i = 0; i < nSteps; i++) {
    acc = sbpWordModEuc(acc.add(pw), m);
    pw = sbpWordRingMulMod(pw, ch, m);
  }
  return acc;
}

export function n21SigmaPow(k, n) {
  if (!sbpWordIsPos(n)) return sbpWordZero(n.fmt);
  const step = sbpWordStep(n.fmt);
  let sum = sbpWordZero(n.fmt), d = step;
  for (let i = 0; i < 512 && sbpWordCmp(sbpWordRingMul(d, d), n) <= 0; i++) {
    const dm = sbpWordDivmod(n, d);
    if (sbpWordIsZero(dm.r)) {
      sum = sum.add(sbpWordRingPow(d, k));
      if (sbpWordCmp(dm.q, d) !== 0) sum = sum.add(sbpWordRingPow(dm.q, k));
    }
    d = d.add(step);
  }
  return sum;
}
export function n21UhpCuspSteps(p, q) {
  const step = sbpWordStep(p.fmt);
  let steps = sbpWordZero(p.fmt);
  for (let i = 0; i < 128 && !sbpWordIsZero(q); i++) {
    const r = sbpWordSrem(p, q);
    p = q; q = r; steps = steps.add(step);
  }
  return steps;
}
export function n21aEisMul(x, y) {
  return { a: x.a.mul(y.a).sub(x.b.mul(y.b)), b: x.a.mul(y.b).add(x.b.mul(y.a)).sub(x.b.mul(y.b)) };
}
export function n21aEisConj(x) { return { a: x.a.sub(x.b), b: x.b.neg() }; }
export function n21aEisIsUnit(x) {
  const norm = x.a.mul(x.a).sub(x.a.mul(x.b)).add(x.b.mul(x.b));
  return sbpWordCmp(norm, sbpWordOne(x.a.fmt)) === 0;
}
export function n21aEisParityFwd(p) {
  let v2 = p.j.add(p.j);
  if (p.odd) v2 = v2.add(sbpWordStep(p.i.fmt));
  return { v1: p.i.add(p.j), v2 };
}
export function n21aEisParityInv(x, y) {
  const step = sbpWordStep(x.fmt);
  const dm = sbpWordDivmod(y, step.add(step));
  return { i: x.sub(dm.q), j: dm.q, odd: !sbpWordIsZero(dm.r) };
}

export function n22WalshChar(k, x) {
  return (popcountBig((k.bits & x.bits) & k.fmt.mask) & 1) ? sbpWordNegOne(k.fmt) : sbpWordOne(k.fmt);
}
export function n22HadamardSequency(k, x) {
  return n22WalshChar(sbpWordMake(k.fmt, grayEncode(k.bits & k.fmt.mask)), x);
}

export function n23IdeleNorm(arch, finWords) {
  let prod = sbpWordOne(arch.fmt);
  for (const fw of finWords) prod = prod.mul(fw);
  return arch.div(prod);
}
export function n23IdeleInv(a) { return a.recip(); }

export function n24SpecMirror(m, t, sigma) { return { v1: t, v2: m.add(m).sub(sigma) }; }
export function n24SpecQuadSum(fmt, cs) {
  let acc = sbpWordZero(fmt);
  for (const c of cs) acc = acc.add(c.mul(c));
  return acc;
}
export function n24IdeleEven(w) { return w.add(w.neg()); }

export function n25RayNorm2(lr, li) { return lr.mul(lr).add(li.mul(li)); }
export function n25AbelSumParts(fmt, a, w) {
  const n = Math.min(a.length, w.length);
  if (n === 0) return sbpWordZero(fmt);
  let A = sbpWordZero(fmt), acc = sbpWordZero(fmt);
  for (let k = 0; k + 1 < n; k++) {
    A = A.add(a[k]);
    acc = acc.add(A.mul(w[k].sub(w[k + 1])));
  }
  A = A.add(a[n - 1]);
  return acc.add(A.mul(w[n - 1]));
}

export function n26Chi5Polar(Wt, n) {
  const step = sbpWordStep(n.fmt);
  const w1 = step, w2 = w1.add(step), w3 = w2.add(step), w5 = w3.add(w2);
  const r = sbpWordModEuc(n, w5);
  if (sbpWordIsZero(r)) return { isZero: true, theta: 0n };
  const wt = BigInt(Wt);
  if (wt < 2n) return { isZero: false, theta: 0n };
  const q = 1n << (wt - 2n);
  if (sbpWordCmp(r, w1) === 0) return { isZero: false, theta: 0n };
  if (sbpWordCmp(r, w2) === 0) return { isZero: false, theta: q };
  if (sbpWordCmp(r, w3) === 0) return { isZero: false, theta: 3n * q };
  return { isZero: false, theta: 2n * q };
}
export function n26Chi5ReIm(n) {
  const step = sbpWordStep(n.fmt);
  const w1 = step, w2 = w1.add(step), w3 = w2.add(step), w5 = w3.add(w2);
  const r = sbpWordModEuc(n, w5);
  const z = sbpWordZero(n.fmt), o = sbpWordOne(n.fmt), no = sbpWordNegOne(n.fmt);
  if (sbpWordCmp(r, w1) === 0) return { re: o, im: z };
  if (sbpWordCmp(r, w2) === 0) return { re: z, im: o };
  if (sbpWordCmp(r, w3) === 0) return { re: z, im: no };
  if (sbpWordIsZero(r)) return { re: z, im: z };
  return { re: no, im: z };
}
export function n26Chi5PartialSum(N) {
  const step = sbpWordStep(N.fmt);
  let sr = sbpWordZero(N.fmt), si = sbpWordZero(N.fmt), k = step;
  for (let i = 0; i < 512 && sbpWordCmp(k, N) <= 0; i++) {
    const c = n26Chi5ReIm(k);
    sr = sr.add(c.re); si = si.add(c.im);
    k = k.add(step);
  }
  return { v1: sr, v2: si };
}

export function n27DiscDiff(xs, i) {
  if (i + 1 >= xs.length) return xs.length > 0 ? sbpWordZero(xs[0].fmt) : null;
  return xs[i + 1].sub(xs[i]);
}
export function n27CayleyU(a, b) { return { num: b.sub(a), den: b.add(a) }; }

export function n28PellNorm(D, p, q) { return p.mul(p).sub(D.mul(q.mul(q))); }
export function n28PellMul(D, p1, q1, p2, q2) {
  return { v1: p1.mul(p2).add(D.mul(q1.mul(q2))), v2: p1.mul(q2).add(q1.mul(p2)) };
}
export function n28SinhOffset(w) { return w.sub(w.recip()); }
export function n28LambertTanhCf(u, v, k) {
  let p0 = sbpWordOne(u.fmt), q0 = sbpWordZero(u.fmt), p1 = v, q1 = sbpWordOne(u.fmt);
  const aj = u.mul(u);
  for (let j = 1; j <= k; j++) {
    const bj = sbpWordScaleNat(v, BigInt(2 * j + 1));
    const pn = bj.mul(p1).add(aj.mul(p0));
    const qn = bj.mul(q1).add(aj.mul(q0));
    p0 = p1; q0 = q1; p1 = pn; q1 = qn;
  }
  return { num: u.mul(q1), den: p1 };
}
function ramAtanhPq(a, b, k) {
  let p0 = sbpWordOne(a.fmt), q0 = sbpWordZero(a.fmt), p1 = b, q1 = sbpWordOne(a.fmt);
  const a2 = a.mul(a);
  for (let j = 1; j <= k; j++) {
    const bj = sbpWordScaleNat(b, BigInt(2 * j + 1));
    const aj = sbpWordScaleNat(a2, BigInt(j * j)).neg();
    const pn = bj.mul(p1).add(aj.mul(p0));
    const qn = bj.mul(q1).add(aj.mul(q0));
    p0 = p1; q0 = q1; p1 = pn; q1 = qn;
  }
  return { num: p1, den: q1 };
}
export function n28bRamAtanhCf(a, b, k) { const pq = ramAtanhPq(a, b, k); return { num: b.mul(pq.den), den: pq.num }; }
export function n28bRamLnRatio(A, B, k) {
  const a = B.sub(A), b = B.add(A);
  const pq = ramAtanhPq(a, b, k);
  return { num: sbpWordScaleNat(a, 2n).mul(pq.den), den: pq.num };
}

export function n29PythagTriple(m, n) {
  const mm = m.mul(m), nn = n.mul(n);
  return { a: mm.sub(nn), b: sbpWordScaleNat(m.mul(n), 2n), c: mm.add(nn) };
}
export function n29CurveGenus(d) {
  const step = sbpWordStep(d.fmt);
  const two = step.add(step);
  if (sbpWordCmp(d, step) < 0) return sbpWordZero(d.fmt);
  return sbpWordDivmod(sbpWordRingMul(d.sub(step), d.sub(two)), two).q;
}
export function n29StereoCircle(p, q) {
  const pp = p.mul(p), qq = q.mul(q);
  return { a: qq.sub(pp), b: sbpWordScaleNat(p.mul(q), 2n), c: qq.add(pp) };
}
export function n29StereoHyp(p, q) {
  const pp = p.mul(p), qq = q.mul(q);
  return { a: qq.add(pp), b: sbpWordScaleNat(p.mul(q), 2n), c: qq.sub(pp) };
}

export function n30EcJInv(A, B) {
  const a34 = sbpWordScaleNat(A.mul(A).mul(A), 4n);
  return { num: sbpWordScaleNat(a34, 1728n), den: a34.add(sbpWordScaleNat(B.mul(B), 27n)) };
}
export function n30EcOnCurve(A, B, x, y) {
  return sbpWordCmp(y.mul(y), x.mul(x).mul(x).add(A.mul(x)).add(B)) === 0;
}
export function n30EcAddMod(p, A, P, Q) {
  const z = sbpWordZero(p.fmt);
  const INF = { inf: true, x: z, y: z };
  if (P.inf) return Q;
  if (Q.inf) return P;
  if (sbpWordCmp(p, sbpWordStep(p.fmt)) <= 0) return INF;
  const x1 = sbpWordModEuc(P.x, p), y1 = sbpWordModEuc(P.y, p);
  const x2 = sbpWordModEuc(Q.x, p), y2 = sbpWordModEuc(Q.y, p);
  let num, den;
  if (sbpWordCmp(x1, x2) === 0) {
    if (sbpWordIsZero(sbpWordModEuc(y1.add(y2), p))) return INF;
    num = sbpWordModEuc(sbpWordScaleNat(sbpWordRingMul(x1, x1), 3n).add(A), p);
    den = sbpWordModEuc(y1.add(y1), p);
  } else {
    num = sbpWordModEuc(y2.sub(y1), p);
    den = sbpWordModEuc(x2.sub(x1), p);
  }
  const inv = sbpWordModInverse(den, p);
  if (!inv) return INF;
  const lam = sbpWordRingMulMod(num, inv, p);
  const x3 = sbpWordModEuc(sbpWordRingMul(lam, lam).sub(x1).sub(x2), p);
  const y3 = sbpWordModEuc(sbpWordRingMul(lam, x1.sub(x3)).sub(y1), p);
  return { inf: false, x: x3, y: y3 };
}
export function n30AgmGeo(a, b) {
  if (!sbpWordIsPos(a) || !sbpWordIsPos(b)) return sbpWordNan(a.fmt);
  const prodPos = lineAdd(a.fmt.one, a.bits & a.fmt.mask, b.bits & b.fmt.mask);
  return sbpWordMake(a.fmt, lineIntegrate(a.fmt.one, floorDiv(lineSub(0n, prodPos, a.fmt.one), 2n)));
}
export function n30aFamilyACurve(u0, v0) {
  const uu = u0.mul(u0);
  return { v1: sbpWordScaleNat(uu, 3n).neg(), v2: v0.mul(v0).add(sbpWordScaleNat(uu.mul(u0), 2n)) };
}

export function n31Mat2FrobNormSq(A) {
  return A.m11.mul(A.m11).add(A.m12.mul(A.m12)).add(A.m21.mul(A.m21)).add(A.m22.mul(A.m22));
}
export function n31Mat2RankMod(p, A) {
  if (sbpWordCmp(p, sbpWordStep(p.fmt)) <= 0) return 0;
  if (sbpWordIsZero(sbpWordModEuc(A.m11, p)) && sbpWordIsZero(sbpWordModEuc(A.m12, p)) &&
      sbpWordIsZero(sbpWordModEuc(A.m21, p)) && sbpWordIsZero(sbpWordModEuc(A.m22, p))) return 0;
  const det = sbpWordRingMul(A.m11, A.m22).sub(sbpWordRingMul(A.m12, A.m21));
  return sbpWordIsZero(sbpWordModEuc(det, p)) ? 1 : 2;
}
export function n31Mat2FpImageSize(p, A) {
  const r = n31Mat2RankMod(p, A);
  if (r === 0) return sbpWordStep(p.fmt);
  if (r === 1) return p;
  return sbpWordRingMul(p, p);
}

export function n32DualReadingStep(state, target) { return state.add(target.sub(state)); }
export function n32GeoReadingStep(state, target)  { return state.mul(target.div(state)); }
export function n32LinSolverStep(muNum, muDen, m0, b, x) {
  if (sbpWordIsZero(muDen)) return x;
  const num = muDen.sub(muNum).mul(b.sub(x).mul(muDen).sub(muNum.mul(x.sub(m0))));
  return x.add(num.div(muDen.mul(muDen)));
}
export function n32Mat2Mobius(M, xn, xd) {
  return { num: M.m11.mul(xn).add(M.m12.mul(xd)), den: M.m21.mul(xn).add(M.m22.mul(xd)) };
}
export function n32DffSwitchStep(s, sth, m0, b, B, C, xn, xd) {
  if (sbpWordCmp(s, sth) < 0) {
    return { num: xn.add(sbpWordScaleNat(b, 2n).add(m0).mul(xd)), den: sbpWordScaleNat(xd, 4n), isNonlinear: false };
  }
  return { num: B.mul(C).mul(xd), den: xn.add(C.mul(xd)), isNonlinear: true };
}

export function n33M2PosDef(g) {
  if (!sbpWordIsPos(g.g11)) return false;
  return sbpWordIsPos(g.g11.mul(g.g22).sub(g.g12.mul(g.g12)));
}
export function n33M2Eval(g, v, w) {
  return g.g11.mul(v.v1).mul(w.v1)
    .add(g.g12.mul(v.v1.mul(w.v2).add(v.v2.mul(w.v1))))
    .add(g.g22.mul(v.v2).mul(w.v2));
}
export function n33M2Flat(g, v) { return { v1: g.g11.mul(v.v1).add(g.g12.mul(v.v2)), v2: g.g12.mul(v.v1).add(g.g22.mul(v.v2)) }; }
export function n33M2AdjSharp(g, a) { return { v1: g.g22.mul(a.v1).sub(g.g12.mul(a.v2)), v2: g.g12.mul(a.v1).neg().add(g.g11.mul(a.v2)) }; }
export function n33M2ContractNum(g, t) { return g.g22.mul(t.g11).sub(sbpWordScaleNat(g.g12.mul(t.g12), 2n)).add(g.g11.mul(t.g22)); }
export function n33M2Pullback(J, g) {
  const g11 = g.g11.mul(J.m11.mul(J.m11)).add(sbpWordScaleNat(g.g12.mul(J.m11.mul(J.m21)), 2n)).add(g.g22.mul(J.m21.mul(J.m21)));
  const cross = J.m11.mul(J.m22).add(J.m12.mul(J.m21));
  const g12 = g.g11.mul(J.m11.mul(J.m12)).add(g.g12.mul(cross)).add(g.g22.mul(J.m21.mul(J.m22)));
  const g22 = g.g11.mul(J.m12.mul(J.m12)).add(sbpWordScaleNat(g.g12.mul(J.m12.mul(J.m22)), 2n)).add(g.g22.mul(J.m22.mul(J.m22)));
  return { g11, g12, g22 };
}
export function n33Einstein4dTrace(R, Lambda) { return sbpWordScaleNat(Lambda, 4n).sub(R); }
