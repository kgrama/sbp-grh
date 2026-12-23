/**
 * Pure 32-bit Integer API for Widths < 32 (SBP4, SBP6, SBP8, SBP16)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Zero BigInt, zero IEEE floats inside SBP arithmetic (exact Coq P00F).
 */

import {
  PRESETS,
  BASES,
  WORD_CLASS,
  mapSentinel,
  lineAddU32,
  lineSubU32,
  lineReflectU32,
} from "./core_bigint.js";

const U24_BASE = 16777216; // 2^24 exact integer limb base (all limb products < 2^48 < 2^53)
const _polarFmtU32Fast = new Array(1024);
const _polarFmtU32Cache = new Map();

function gcdU53(a, b) {
  let x = a < 0 ? -a : a;
  let y = b < 0 ? -b : b;
  while (y !== 0) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x === 0 ? 1 : x;
}

// Canonical zero/null-denominator fallback matches normalizeBase -> Base E (with JS number fields).
function normalizeBaseU32(base = BASES.E) {
  if (!base || base.scaleDen === null) {
    return Object.freeze({ name: "e", scaleNum: 1, scaleDen: 1, lnBase: 1.0 });
  }
  let num = Number(base.scaleNum ?? 1);
  let den = Number(base.scaleDen ?? 1);
  if (den === 0 || !Number.isFinite(den)) {
    return Object.freeze({ name: "e", scaleNum: 1, scaleDen: 1, lnBase: 1.0 });
  }
  if (den < 0) { num = -num; den = -den; }
  const g = gcdU53(num, den);
  num /= g;
  den /= g;
  const lnBase = typeof base.lnBase === "number" ? base.lnBase : num / den;
  return Object.freeze({
    name: base.name ?? "generic",
    scaleNum: num,
    scaleDen: den,
    lnBase,
  });
}

function u24Trim(a) {
  let len = a.length;
  while (len > 1 && a[len - 1] === 0) len--;
  a.length = len;
  return a;
}

function u24FromInt(n) {
  let x = n < 0 ? -n : n;
  if (x === 0) return [0];
  const out = [];
  while (x > 0) {
    const q = Math.floor(x / U24_BASE);
    out.push(x - q * U24_BASE);
    x = q;
  }
  return out;
}

function u24Mul(a, b) {
  if ((a.length === 1 && a[0] === 0) || (b.length === 1 && b[0] === 0)) return [0];
  const out = new Array(a.length + b.length).fill(0);
  for (let i = 0; i < a.length; i++) {
    const ai = a[i];
    if (ai === 0) continue;
    let carry = 0;
    for (let j = 0; j < b.length; j++) {
      const sum = out[i + j] + ai * b[j] + carry;
      const hi = Math.floor(sum / U24_BASE);
      out[i + j] = sum - hi * U24_BASE;
      carry = hi;
    }
    let k = i + b.length;
    while (carry > 0) {
      const sum = out[k] + carry;
      const hi = Math.floor(sum / U24_BASE);
      out[k] = sum - hi * U24_BASE;
      carry = hi;
      k++;
    }
  }
  return u24Trim(out);
}

function u24Cmp(a, b) {
  if (a.length !== b.length) return a.length < b.length ? -1 : 1;
  for (let i = a.length - 1; i >= 0; i--) {
    if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
  }
  return 0;
}

function u24Sub(a, b) {
  const out = a.slice();
  let borrow = 0;
  for (let i = 0; i < out.length; i++) {
    const bi = i < b.length ? b[i] : 0;
    let diff = out[i] - bi - borrow;
    if (diff < 0) {
      diff += U24_BASE;
      borrow = 1;
    } else {
      borrow = 0;
    }
    out[i] = diff;
  }
  return u24Trim(out);
}

function u24Shl(a, s) {
  if (a.length === 1 && a[0] === 0) return [0];
  const limbShift = Math.floor(s / 24);
  const bitShift = s - limbShift * 24;
  const out = new Array(limbShift).fill(0);
  if (bitShift === 0) {
    for (let i = 0; i < a.length; i++) out.push(a[i]);
    return out;
  }
  let carry = 0;
  const mask = U24_BASE - 1;
  for (let i = 0; i < a.length; i++) {
    const v = a[i];
    out.push(((v << bitShift) | carry) & mask);
    carry = v >>> (24 - bitShift);
  }
  if (carry > 0) out.push(carry);
  return out;
}

function mulU24Factors(factors) {
  let acc = [1];
  for (let i = 0; i < factors.length; i++) {
    const f = factors[i];
    if (f === 0) return [0];
    if (f !== 1) acc = u24Mul(acc, u24FromInt(f));
  }
  return acc;
}

function roundHalfAwayU24Cap(num, den, maxQ) {
  if (den.length === 1 && den[0] === 0) throw new RangeError("division by zero");
  if (num.length === 1 && num[0] === 0) return 0;
  if (u24Cmp(u24Shl(num, 1), u24Mul(u24FromInt(2 * maxQ + 1), den)) >= 0) {
    return maxQ + 1;
  }
  if (u24Cmp(den, num) > 0) {
    return u24Cmp(u24Shl(num, 1), den) >= 0 ? 1 : 0;
  }
  let b = 0;
  while (u24Cmp(u24Shl(den, b + 1), num) <= 0) b++;
  let rem = num;
  let q = 0;
  for (let bit = b; bit >= 0; bit--) {
    const shifted = u24Shl(den, bit);
    if (u24Cmp(rem, shifted) >= 0) {
      rem = u24Sub(rem, shifted);
      q += (1 << bit);
    }
  }
  if (u24Cmp(u24Shl(rem, 1), den) >= 0) q += 1;
  return q;
}

function makeOpResultU32(fmt, word, scaleFactor = 1) {
  const w = (word & fmt.mask) >>> 0;
  const sf = scaleFactor | 0;
  return Object.freeze({
    fmt,
    base: fmt.base,
    word: w,
    scaleFactor: sf,
    rebased: sf > 1,
    valueOf() { return w; },
  });
}

function ceilDivU32(num, den) {
  return num === 0 ? 0 : Math.trunc((num + den - 1) / den);
}

function roundHalfAwayU32(num, den) {
  if (num === 0) return 0;
  const a = num < 0 ? -num : num;
  const q = Math.trunc((2 * a + den) / (2 * den));
  return num < 0 ? -q : q;
}

export function grayEncodeU32(x) {
  return (x ^ (x >>> 1)) >>> 0;
}

export function makeFormatU32(presetName, base = BASES.E) {
  const p = typeof presetName === "string" ? PRESETS[presetName] : presetName;
  if (!p || typeof p.width !== "number") throw new Error(`Unknown SBP preset: ${presetName}`);
  if (p.width >= 32) throw new RangeError(`makeFormatU32 supports width < 32 only (got ${p.width})`);
  const W = p.width | 0;
  const I = p.idxBits | 0;
  const L = p.linBits | 0;
  const rdx = 1 << L;
  const half = 1 << (I - 1);
  const quarter = 1 << (I - 2);
  const full = (1 << W) >>> 0;
  const mask = full - 1;
  const msb = (1 << (W - 1)) >>> 0;
  const one = msb + quarter * rdx;
  const normBase = normalizeBaseU32(base);
  const invBase = normBase.lnBase < 0 || normBase.scaleNum < 0;
  return Object.freeze({
    name: p.name ?? `SBP${W}`,
    width: W,
    idxBits: I,
    linBits: L,
    rdx,
    half,
    quarter,
    full,
    mask,
    msb,
    one,
    negOne: mask - one,
    zero: 0,
    negInf: 1,
    largestNeg: 2,
    smallestNeg: msb - 1,
    smallestPos: msb,
    largestPos: mask - 2,
    posInf: mask - 1,
    nan: mask,
    scaleK: 1,
    invBase,
    lnBase: normBase.lnBase,
    baseName: normBase.name,
    base: normBase,
  });
}

export function scaleFormatU32(fmt, k) {
  const K = k | 0;
  if (K <= 1) return fmt;
  const newK = fmt.scaleK * K;
  return Object.freeze({
    ...fmt,
    scaleK: newK,
    lnBase: fmt.lnBase * K,
    baseName: `${fmt.baseName}^${K}`,
  });
}

export function classifyU32(fmt, w) {
  const c = w & fmt.mask;
  if (c === fmt.zero) return WORD_CLASS.ZERO;
  if (c === fmt.negInf) return WORD_CLASS.NEG_INF;
  if (c === fmt.posInf) return WORD_CLASS.POS_INF;
  if (c === fmt.nan) return WORD_CLASS.NAN;
  return c >= fmt.msb ? WORD_CLASS.FINITE_POS : WORD_CLASS.FINITE_NEG;
}

export function sbpNegU32(fmt, w) {
  const c = w & fmt.mask;
  return (c === fmt.zero || c === fmt.nan) ? c : ((~c) & fmt.mask);
}

function clampPosRailU32(fmt, target, resNeg) {
  let posOut;
  if (target < fmt.smallestPos) posOut = fmt.invBase ? fmt.posInf : fmt.zero;
  else if (target > fmt.largestPos) posOut = fmt.invBase ? fmt.zero : fmt.posInf;
  else posOut = target;
  return resNeg ? sbpNegU32(fmt, posOut) : posOut;
}

function recoverPosDispU32(fmt, d, resNeg) {
  const rawPos = fmt.one + d;
  if (rawPos >= fmt.smallestPos && rawPos <= fmt.largestPos) {
    return makeOpResultU32(fmt, resNeg ? sbpNegU32(fmt, rawPos) : rawPos, 1);
  }
  const absD = d < 0 ? -d : d;
  const maxD = d > 0 ? (fmt.largestPos - fmt.one) : (fmt.one - fmt.smallestPos);
  const k = ceilDivU32(absD, maxD);
  const dReb = roundHalfAwayU32(d, k);
  const outFmt = scaleFormatU32(fmt, k);
  const posWord = outFmt.one + dReb;
  return makeOpResultU32(outFmt, resNeg ? sbpNegU32(outFmt, posWord) : posWord, k);
}

function resolveGeoMulSentinelU32(fmt, A, B) {
  if (A === fmt.nan || B === fmt.nan) return fmt.nan;
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  const aZero = A === fmt.zero;
  const bZero = B === fmt.zero;
  if ((aZero && bInf) || (aInf && bZero)) return fmt.nan;
  if (aZero || bZero) return fmt.zero;
  if (aInf || bInf) return (A < fmt.msb) !== (B < fmt.msb) ? fmt.negInf : fmt.posInf;
  return -1;
}

function resolveGeoDivSentinelU32(fmt, A, B) {
  if (A === fmt.nan || B === fmt.nan) return fmt.nan;
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  const aZero = A === fmt.zero;
  const bZero = B === fmt.zero;
  if ((aZero && bZero) || (aInf && bInf)) return fmt.nan;
  if (bZero) return A < fmt.msb ? fmt.negInf : fmt.posInf;
  if (aZero || bInf) return fmt.zero;
  if (aInf) return (A < fmt.msb) !== (B < fmt.msb) ? fmt.negInf : fmt.posInf;
  return -1;
}

const returnWordU32 = (_fmt, w) => w;
const makeUnitOpResultU32 = (fmt, w) => makeOpResultU32(fmt, w, 1);
const clampGeoSatU32 = (fmt, disp, resNeg) => clampPosRailU32(fmt, fmt.one + disp, resNeg);

function applyGeoMulU32(fmt, a, b, onSentinel, onFinite) {
  const A = a & fmt.mask;
  const B = b & fmt.mask;
  const sent = resolveGeoMulSentinelU32(fmt, A, B);
  if (sent !== -1) return onSentinel(fmt, sent);
  const negA = A < fmt.msb;
  const negB = B < fmt.msb;
  const posA = negA ? sbpNegU32(fmt, A) : A;
  const posB = negB ? sbpNegU32(fmt, B) : B;
  return onFinite(fmt, (posA - fmt.one) + (posB - fmt.one), negA !== negB);
}

function applyGeoDivU32(fmt, a, b, onSentinel, onFinite) {
  const A = a & fmt.mask;
  const B = b & fmt.mask;
  const sent = resolveGeoDivSentinelU32(fmt, A, B);
  if (sent !== -1) return onSentinel(fmt, sent);
  const negA = A < fmt.msb;
  const negB = B < fmt.msb;
  const posA = negA ? sbpNegU32(fmt, A) : A;
  const posB = negB ? sbpNegU32(fmt, B) : B;
  return onFinite(fmt, (posA - fmt.one) - (posB - fmt.one), negA !== negB);
}

export function unitMulSatU32(fmt, a, b) { return applyGeoMulU32(fmt, a, b, returnWordU32, clampGeoSatU32); }
export function unitDivSatU32(fmt, a, b) { return applyGeoDivU32(fmt, a, b, returnWordU32, clampGeoSatU32); }
export function unitRecipSatU32(fmt, a)  { return unitDivSatU32(fmt, fmt.one, a); }
export function unitMulU32(fmt, a, b)    { return applyGeoMulU32(fmt, a, b, makeUnitOpResultU32, recoverPosDispU32); }
export function unitDivU32(fmt, a, b)    { return applyGeoDivU32(fmt, a, b, makeUnitOpResultU32, recoverPosDispU32); }
export function unitRecipU32(fmt, a)     { return unitDivU32(fmt, fmt.one, a); }

function resolveOffsetSentinelU32(fmt, A, B) {
  if (A === fmt.nan || B === fmt.nan) return fmt.nan;
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  if (aInf && bInf) return A === B ? A : fmt.nan;
  if (aInf) return A;
  if (bInf) return B;
  if (A === fmt.zero) return B;
  if (B === fmt.zero) return A;
  return -1;
}

function recoverOffsetOverflowU32(fmt, raw) {
  const mpPos = fmt.msb;
  const mpNeg = fmt.msb - 1;
  const resNeg = raw < fmt.largestNeg;
  const dRes = resNeg ? (mpNeg - raw) : (raw - mpPos);
  const maxD = fmt.largestPos - mpPos;
  const k = ceilDivU32(dRes, maxD);
  const dReb = roundHalfAwayU32(dRes, k);
  const outFmt = scaleFormatU32(fmt, k);
  return makeOpResultU32(outFmt, resNeg ? (mpNeg - dReb) : (mpPos + dReb), k);
}

const saturateOffsetOverflowU32 = (fmt, raw) => (raw < fmt.largestNeg ? fmt.negInf : fmt.posInf);

// Exact Coq P00F.vadd on plain JS integers (no BigInt, no floats):
//   raw = sum - msb + (sameSign ^ carry)
function applyLogOffsetAddU32(fmt, a, b, onInRange, onOverflow) {
  const A = a & fmt.mask;
  const B = b & fmt.mask;
  const sent = resolveOffsetSentinelU32(fmt, A, B);
  if (sent !== -1) return onInRange(fmt, sent);
  const sum = A + B;
  if (sum === fmt.mask) return onInRange(fmt, fmt.zero);
  const mpPos = fmt.msb;
  const sameSign = ((A ^ B) & mpPos) === 0 ? 1 : 0;
  const carry = sum > fmt.mask ? 1 : 0;
  const raw = sum - mpPos + (sameSign ^ carry);
  if (raw >= fmt.largestNeg && raw <= fmt.largestPos) return onInRange(fmt, raw);
  return onOverflow(fmt, raw);
}

export function logOffsetAddSatU32(fmt, a, b) {
  return applyLogOffsetAddU32(fmt, a, b, returnWordU32, saturateOffsetOverflowU32);
}
export function logOffsetSubSatU32(fmt, a, b) { return logOffsetAddSatU32(fmt, a, sbpNegU32(fmt, b)); }
export function logOffsetAddU32(fmt, a, b) {
  return applyLogOffsetAddU32(fmt, a, b, makeUnitOpResultU32, recoverOffsetOverflowU32);
}
export function logOffsetSubU32(fmt, a, b) { return logOffsetAddU32(fmt, a, sbpNegU32(fmt, b)); }

function formatScalePartsU32(fmt) {
  const b = fmt.base ?? { scaleNum: 1, scaleDen: 1 };
  const sNum = b.scaleNum < 0 ? -b.scaleNum : b.scaleNum;
  const inv = b.scaleNum < 0 || !!fmt.invBase;
  return { sNum, sDen: b.scaleDen, k: fmt.scaleK ?? 1, inv };
}

function scaleRatioRoundU32(absD, fromFmt, toFmt, p1, p2, maxQ) {
  if (absD === 0) return 0;
  if (p1.sNum === p2.sNum && p1.sDen === p2.sDen &&
      fromFmt.width <= 16 && toFmt.width <= 16 && p1.k < 65536 && p2.k < 65536) {
    return roundHalfAwayU32(absD * toFmt.rdx * p1.k, fromFmt.rdx * p2.k);
  }
  const num = mulU24Factors([absD, toFmt.rdx, p1.sNum, p1.k, p2.sDen]);
  const den = mulU24Factors([fromFmt.rdx, p1.sDen, p2.sNum, p2.k]);
  return roundHalfAwayU24Cap(num, den, maxQ);
}

export function convertFormatU32(fromFmt, toFmt, w) {
  const c = w & fromFmt.mask;
  const cls = classifyU32(fromFmt, c);
  const sent = mapSentinel(cls, toFmt);
  if (sent !== null) return sent;
  const isNeg = cls === WORD_CLASS.FINITE_NEG;
  const posW = isNeg ? sbpNegU32(fromFmt, c) : c;
  const dFrom = posW - fromFmt.one;
  if (dFrom === 0) return clampPosRailU32(toFmt, toFmt.one, isNeg);
  const p1 = formatScalePartsU32(fromFmt);
  const p2 = formatScalePartsU32(toFmt);
  const dNeg = (dFrom < 0) !== (p1.inv !== p2.inv);
  const absD = dFrom < 0 ? -dFrom : dFrom;
  const maxQ = dNeg ? (toFmt.one - toFmt.smallestPos) : (toFmt.largestPos - toFmt.one);
  const mag = scaleRatioRoundU32(absD, fromFmt, toFmt, p1, p2, maxQ);
  const target = dNeg ? (toFmt.one - mag) : (toFmt.one + mag);
  return clampPosRailU32(toFmt, target, isNeg);
}

export function convertOffsetFormatU32(fromFmt, toFmt, w) {
  const c = w & fromFmt.mask;
  const cls = classifyU32(fromFmt, c);
  const sent = mapSentinel(cls, toFmt);
  if (sent !== null) return sent;
  let neg = cls === WORD_CLASS.FINITE_NEG;
  const dFrom = neg ? ((fromFmt.msb - 1) - c) : (c - fromFmt.msb);
  const p1 = formatScalePartsU32(fromFmt);
  const p2 = formatScalePartsU32(toFmt);
  if (p1.inv !== p2.inv) neg = !neg;
  const maxD = toFmt.largestPos - toFmt.msb;
  const dTo = scaleRatioRoundU32(dFrom, fromFmt, toFmt, p1, p2, maxD);
  if (dTo > maxD) return neg ? toFmt.negInf : toFmt.posInf;
  return neg ? ((toFmt.msb - 1) - dTo) : (toFmt.msb + dTo);
}

/** Reporting-boundary helper only (maps <32-bit SBP word to JS Number). */
export function sbpToDoubleU32(fmt, w) {
  const cls = classifyU32(fmt, w);
  if (cls === WORD_CLASS.ZERO) return 0.0;
  if (cls === WORD_CLASS.NEG_INF) return -Infinity;
  if (cls === WORD_CLASS.POS_INF) return Infinity;
  if (cls === WORD_CLASS.NAN) return NaN;
  const isNeg = cls === WORD_CLASS.FINITE_NEG;
  const posW = isNeg ? sbpNegU32(fmt, w) : (w & fmt.mask);
  const v = Math.exp(((posW - fmt.one) / fmt.rdx) * fmt.lnBase);
  return isNeg ? -v : v;
}

function sameFormatScaleU32(f1, f2) {
  if (f1 === f2) return true;
  if (f1.width !== f2.width || f1.idxBits !== f2.idxBits) return false;
  const p1 = formatScalePartsU32(f1);
  const p2 = formatScalePartsU32(f2);
  if (p1.inv !== p2.inv) return false;
  if (p1.sNum === p2.sNum && p1.sDen === p2.sDen) return p1.k === p2.k;
  return u24Cmp(mulU24Factors([p1.sNum, p1.k, p2.sDen]), mulU24Factors([p2.sNum, p2.k, p1.sDen])) === 0;
}

function chooseWiderU32(f1, f2) {
  if (f1.width !== f2.width) return f1.width > f2.width ? f1 : f2;
  const p1 = formatScalePartsU32(f1);
  const p2 = formatScalePartsU32(f2);
  if (p1.sNum === p2.sNum && p1.sDen === p2.sDen && p1.k < 65536 && p2.k < 65536) {
    return p1.k * f1.quarter >= p2.k * f2.quarter ? f1 : f2;
  }
  const span1 = mulU24Factors([p1.sNum, p1.k, p2.sDen, f1.quarter]);
  const span2 = mulU24Factors([p2.sNum, p2.k, p1.sDen, f2.quarter]);
  return u24Cmp(span1, span2) >= 0 ? f1 : f2;
}

/** Fluent pure-integer SBP value for widths < 32 (zero BigInt, zero floats). */
export class SbpWordU32 {
  constructor(fmt, bits) {
    this.fmt = fmt;
    this.bits = (bits & fmt.mask) >>> 0;
  }
  static _align(lhs, rhs, conv) {
    if (!(rhs instanceof SbpWordU32)) return [lhs.fmt, lhs.bits, (rhs & lhs.fmt.mask) >>> 0];
    if (sameFormatScaleU32(lhs.fmt, rhs.fmt)) return [lhs.fmt, lhs.bits, rhs.bits];
    const common = chooseWiderU32(lhs.fmt, rhs.fmt);
    const a = sameFormatScaleU32(lhs.fmt, common) ? lhs.bits : conv(lhs.fmt, common, lhs.bits);
    const b = sameFormatScaleU32(rhs.fmt, common) ? rhs.bits : conv(rhs.fmt, common, rhs.bits);
    return [common, a, b];
  }
  add(rhs) {
    const [f, a, b] = SbpWordU32._align(this, rhs, convertOffsetFormatU32);
    const r = logOffsetAddU32(f, a, b);
    return new SbpWordU32(r.fmt, r.word);
  }
  sub(rhs) {
    const [f, a, b] = SbpWordU32._align(this, rhs, convertOffsetFormatU32);
    const r = logOffsetSubU32(f, a, b);
    return new SbpWordU32(r.fmt, r.word);
  }
  mul(rhs) {
    const [f, a, b] = SbpWordU32._align(this, rhs, convertFormatU32);
    const r = unitMulU32(f, a, b);
    return new SbpWordU32(r.fmt, r.word);
  }
  div(rhs) {
    const [f, a, b] = SbpWordU32._align(this, rhs, convertFormatU32);
    const r = unitDivU32(f, a, b);
    return new SbpWordU32(r.fmt, r.word);
  }
  neg()      { return new SbpWordU32(this.fmt, sbpNegU32(this.fmt, this.bits)); }
  recip()    { const r = unitRecipU32(this.fmt, this.bits); return new SbpWordU32(r.fmt, r.word); }
  gray()     { return new SbpWordU32(this.fmt, grayEncodeU32(this.bits)); }
  toDouble() { return sbpToDoubleU32(this.fmt, this.bits); }
  _equalsWith(o, conv) {
    if (!(o instanceof SbpWordU32)) return this.bits === o;
    const [, a, b] = SbpWordU32._align(this, o, conv);
    return a === b;
  }
  /** Geometric-domain equality (aligns via convertFormatU32 around 1.0). */
  equalsGeo(o)    { return this._equalsWith(o, convertFormatU32); }
  /** Virtual sign-mirror offset equality (aligns via convertOffsetFormatU32 around MSB). */
  equalsOffset(o) { return this._equalsWith(o, convertOffsetFormatU32); }
  /** Alias for equalsGeo(o) (geometric-domain equality). */
  equals(o)       { return this.equalsGeo(o); }
  valueOf() { return this.bits; }
}

/** Cached frozen descriptor for pure 32-bit integer Polar / Complex formats (Wr + Wt < 32). */
export function PolarFormatU32(Wr, Wt) {
  const key = (Wr << 5) | Wt;
  if (Wr >= 0 && Wr < 32 && Wt >= 0 && Wt < 32) {
    const fast = _polarFmtU32Fast[key];
    if (fast) return fast;
  } else {
    const cached = _polarFmtU32Cache.get((Wr << 8) | Wt);
    if (cached) return cached;
  }
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  const pf = Object.freeze({
    Wr,
    Wt,
    maskR,
    maskT,
    maskW: ((1 << (Wr + Wt)) - 1) >>> 0,
    hr: Wr >= 1 ? (1 << (Wr - 1)) : 0,
    halfTurn: Wt >= 1 ? (1 << (Wt - 1)) : 0,
    quarterTurn: Wt >= 2 ? (1 << (Wt - 2)) : 0,
    maskHi: (maskR << Wt) >>> 0,
    maskTm1: Wt >= 1 ? ((1 << (Wt - 1)) - 1) : 0,
  });
  if (Wr >= 0 && Wr < 32 && Wt >= 0 && Wt < 32) _polarFmtU32Fast[key] = pf;
  else _polarFmtU32Cache.set((Wr << 8) | Wt, pf);
  return pf;
}

// Pure 32-bit integer Polar / Complex Cylinder (Wr + Wt < 32, zero BigInt, zero floats)
export function polarPackU32(Wr, Wt, rho, theta) {
  const pf = PolarFormatU32(Wr, Wt);
  return (((rho & pf.maskR) << Wt) | (theta & pf.maskT)) >>> 0;
}

export function polarUnpackU32(Wr, Wt, w) {
  const pf = PolarFormatU32(Wr, Wt);
  return { rho: (w >>> Wt) & pf.maskR, theta: w & pf.maskT };
}

export function polarMulU32(Wr, Wt, w1, w2) {
  const pf = PolarFormatU32(Wr, Wt);
  const r = lineAddU32(pf.hr, pf.maskR, (w1 >>> Wt) & pf.maskR, (w2 >>> Wt) & pf.maskR);
  const t = lineAddU32(0, pf.maskT, w1 & pf.maskT, w2 & pf.maskT);
  return ((r << Wt) | t) >>> 0;
}

export function polarDivU32(Wr, Wt, w1, w2) {
  const pf = PolarFormatU32(Wr, Wt);
  const r = lineSubU32(pf.hr, pf.maskR, (w1 >>> Wt) & pf.maskR, (w2 >>> Wt) & pf.maskR);
  const t = lineSubU32(0, pf.maskT, w1 & pf.maskT, w2 & pf.maskT);
  return ((r << Wt) | t) >>> 0;
}

export function polarConjU32(Wr, Wt, w) {
  const pf = PolarFormatU32(Wr, Wt);
  return polarPackU32(Wr, Wt, (w >>> Wt) & pf.maskR, lineReflectU32(0, pf.maskT, w & pf.maskT));
}

export function polarRecipU32(Wr, Wt, w) {
  const pf = PolarFormatU32(Wr, Wt);
  return polarPackU32(Wr, Wt, lineReflectU32(pf.hr, pf.maskR, (w >>> Wt) & pf.maskR), lineReflectU32(0, pf.maskT, w & pf.maskT));
}

export function polarNegU32(Wr, Wt, w) {
  const pf = PolarFormatU32(Wr, Wt);
  return ((w & pf.maskW) ^ pf.halfTurn) >>> 0;
}

export function polarRot90U32(Wr, Wt, w) {
  const pf = PolarFormatU32(Wr, Wt);
  return polarPackU32(Wr, Wt, (w >>> Wt) & pf.maskR, lineAddU32(0, pf.maskT, w & pf.maskT, pf.quarterTurn));
}

/** Auto-rebasing pure-u32 polar multiply (exact phase mod 2^Wt; w1 at scaleK1, w2 at scaleK2). */
export function polarMulRebaseU32(Wr, Wt, scaleK1, w1, w2, scaleK2 = scaleK1) {
  const pf = PolarFormatU32(Wr, Wt);
  const d1 = ((w1 >>> Wt) & pf.maskR) - pf.hr;
  const d2 = ((w2 >>> Wt) & pf.maskR) - pf.hr;
  const theta = ((w1 & pf.maskT) + (w2 & pf.maskT)) & pf.maskT;
  const baseK = scaleK1 >= scaleK2 ? scaleK1 : scaleK2;
  const dTotal = d1 * scaleK1 + d2 * scaleK2;
  const absTotal = dTotal < 0 ? -dTotal : dTotal;
  const maxD = dTotal > 0 ? (pf.hr - 1) : pf.hr;
  if (absTotal <= maxD * baseK) {
    const dOut = roundHalfAwayU32(dTotal, baseK);
    return { word: (((pf.hr + dOut) << Wt) | theta) >>> 0, scaleK: baseK };
  }
  const k = ceilDivU32(absTotal, maxD);
  const dReb = roundHalfAwayU32(dTotal, k);
  return { word: (((pf.hr + dReb) << Wt) | theta) >>> 0, scaleK: k };
}

/** N07 / P00J single-instruction 0-carry (Z2)^3 symmetry group (Wr + Wt < 32, zero BigInt). */
export function cxRecipU32(Wr, Wt, w) { const pf = PolarFormatU32(Wr, Wt); return ((w & pf.maskW) ^ pf.maskW) >>> 0; }
export function cxConjU32(Wr, Wt, w)  { const pf = PolarFormatU32(Wr, Wt); return ((w & pf.maskW) ^ pf.maskT) >>> 0; }
export function cxRadU32(Wr, Wt, w)   { const pf = PolarFormatU32(Wr, Wt); return ((w & pf.maskW) ^ pf.maskHi) >>> 0; }
export function cxNegU32(Wr, Wt, w)   { const pf = PolarFormatU32(Wr, Wt); return ((w & pf.maskW) ^ pf.halfTurn) >>> 0; }
export function cxImagU32(Wr, Wt, w)  { const pf = PolarFormatU32(Wr, Wt); return ((w & pf.maskW) ^ pf.maskTm1) >>> 0; }
