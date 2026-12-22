/**
 * IEEE 754 binary64/binary32 & Base-Exponent/Log10 Bridge (ES Module)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Reporting-boundary and IEEE interchange conversions (sbpToDouble, doubleToSbp,
 * sbpToFloat, floatToSbp, sbpLog10, sbpLinearOffset).
 */

import { WORD_CLASS, classify, sbpNeg, clampPosRail } from "./core_bigint.js";

const _f64Buf = new ArrayBuffer(8);
const _f64View = new DataView(_f64Buf);
const LN2_HI = 0.6931471803691238;
const LN2_LO = 1.9082149292705877e-10;
const DEKKER_SPLIT = 134217729.0; // 2^27 + 1
const EXP_OVERFLOW_LIMIT = 710.0;
const EXP_UNDERFLOW_LIMIT = -746.0;
const SUBNORMAL_SCALE = 18014398509481984.0; // 2^54
const DEKKER_SHIFT32 = 4294967296.0; // 2^32

function roundHalfAwayF64(v) {
  return v < 0 ? -Math.floor(-v + 0.5) : Math.floor(v + 0.5);
}

function dekkerTwoProd(a, b) {
  const p = a * b;
  const ca = DEKKER_SPLIT * a;
  const ah = ca - (ca - a);
  const al = a - ah;
  const cb = DEKKER_SPLIT * b;
  const bh = cb - (cb - b);
  const bl = b - bh;
  return [p, ((ah * bh - p) + ah * bl + al * bh) + al * bl];
}

function ldexpF64(m, k) {
  if (k > 1024) return Infinity;
  if (k < -1075) return 0.0;
  if (k > 1023) return (m * Math.pow(2, 1023)) * Math.pow(2, k - 1023);
  if (k < -1022) return (m * Math.pow(2, -512)) * Math.pow(2, k + 512);
  return m * Math.pow(2, k);
}

function frexpF64(absX) {
  let v = absX;
  let expAdj = 0;
  if (v < 2.2250738585072014e-308) {
    v *= SUBNORMAL_SCALE;
    expAdj = -54;
  }
  _f64View.setFloat64(0, v, false);
  const hi = _f64View.getUint32(0, false);
  const lo = _f64View.getUint32(4, false);
  const rawExp = (hi >>> 20) & 0x7FF;
  const e = rawExp - 1023 + expAdj;
  _f64View.setUint32(0, (hi & 0x000FFFFF) | 0x3FF00000, false);
  _f64View.setUint32(4, lo, false);
  return { m: _f64View.getFloat64(0, false), e };
}

function sentinelToSignedF64(cls) {
  switch (cls) {
    case WORD_CLASS.ZERO: return 0.0;
    case WORD_CLASS.NEG_INF: return -Infinity;
    case WORD_CLASS.POS_INF: return Infinity;
    case WORD_CLASS.NAN: return NaN;
    default: return null;
  }
}

/**
 * Exact base-exponent (d / 2^L) & log10(|val|) reader without IEEE f64 exp() overflow.
 * Works across SBP4..SBP64 and AVOGADRO (spans up to >10^388,000).
 */
export function sbpLog10(fmt, w, lnBase = fmt.base.lnBase) {
  const cls = classify(fmt, w);
  if (cls === WORD_CLASS.ZERO) return -Infinity;
  if (cls === WORD_CLASS.NAN) return NaN;
  if (cls === WORD_CLASS.POS_INF || cls === WORD_CLASS.NEG_INF) return Infinity;
  const neg = cls === WORD_CLASS.FINITE_NEG;
  const posW = neg ? sbpNeg(fmt, w) : (BigInt(w) & fmt.mask);
  const d = posW - fmt.one;
  // Exact 62-bit split d = qIdx * rdx + rLin so zero bits are lost in f64 even on SBP64 (16:48)
  const qIdx = d / fmt.rdx;
  const rLin = d - qIdx * fmt.rdx;
  const baseExp = Number(qIdx) + Number(rLin) / Number(fmt.rdx);
  return (lnBase * baseExp) / Math.LN10;
}

export function sbpLinearOffset(fmt, w, lnBase = fmt.base.lnBase) {
  const cls = classify(fmt, w);
  const sent = sentinelToSignedF64(cls);
  if (sent !== null) return sent;
  const c = BigInt(w) & fmt.mask;
  const neg = c < fmt.msb;
  const d = neg ? ((fmt.msb - 1n) - c) : (c - fmt.msb);
  const qIdx = d / fmt.rdx;
  const rLin = d - qIdx * fmt.rdx;
  const mag = lnBase * (Number(qIdx) + Number(rLin) / Number(fmt.rdx));
  return neg ? -mag : mag;
}

/**
 * IEEE 754 binary64 (JS Number) <- SBP conversion (62-bit exact SBP64, lnBase < 0 safe).
 */
export function sbpToDouble(fmt, w, lnBase = fmt.base.lnBase) {
  const cls = classify(fmt, w);
  const sent = sentinelToSignedF64(cls);
  if (sent !== null) return sent;
  const neg = cls === WORD_CLASS.FINITE_NEG;
  const posW = neg ? sbpNeg(fmt, w) : (BigInt(w) & fmt.mask);
  const d = posW - fmt.one;
  const qIdx = d / fmt.rdx;
  const rLin = d - qIdx * fmt.rdx;
  const qD = Number(qIdx);
  const fracD = Number(rLin) / Number(fmt.rdx);
  const approx = lnBase * (qD + fracD);
  if (approx > EXP_OVERFLOW_LIMIT) return neg ? -Infinity : Infinity;
  if (approx < EXP_UNDERFLOW_LIMIT) return 0.0;
  let val;
  if (Math.abs(lnBase - Math.LN2) < 1e-16) {
    val = ldexpF64(Math.exp(fracD * Math.LN2), qD);
  } else {
    const [pHi, pLo] = dekkerTwoProd(qD, lnBase);
    const b = lnBase * fracD;
    const total = pHi + (pLo + b);
    const kF = Math.floor(total / Math.LN2 + 0.5);
    const rem = ((pHi - kF * LN2_HI) + (pLo - kF * LN2_LO)) + b;
    val = ldexpF64(Math.exp(rem), kF);
  }
  return neg ? -val : val;
}

/**
 * IEEE 754 binary64 (JS Number) -> SBP conversion (symmetric roundHalfAway, 62-bit exact SBP64, lnBase < 0 safe).
 */
export function doubleToSbp(fmt, x, lnBase = fmt.base.lnBase) {
  if (Number.isNaN(x)) return fmt.nan;
  if (x === 0) return fmt.zero;
  if (x === Infinity) return fmt.posInf;
  if (x === -Infinity) return fmt.negInf;
  if (lnBase === 0) throw new RangeError("lnBase cannot be 0");
  const neg = x < 0;
  const { m, e } = frexpF64(Math.abs(x));
  const rdxNum = Number(fmt.rdx);
  let d;
  if (lnBase === 1.0 && fmt.linBits >= 32) {
    // 106-bit Dekker split: e * LN2_HI has <= 43 significant bits, so * 2^32 is an exact integer
    const hiShift = BigInt(Math.round(e * LN2_HI * DEKKER_SHIFT32)) << BigInt(fmt.linBits - 32);
    const loPart = (e * LN2_LO + Math.log(m)) * rdxNum;
    d = hiShift + BigInt(Math.trunc(roundHalfAwayF64(loPart)));
  } else if (Math.abs(lnBase - Math.LN2) < 1e-16) {
    const loPart = (Math.log(m) / Math.LN2) * rdxNum;
    d = BigInt(e) * fmt.rdx + BigInt(Math.trunc(roundHalfAwayF64(loPart)));
  } else {
    const lnHi = e * LN2_HI;
    const lnLo = e * LN2_LO + Math.log(m);
    const q = Math.trunc((lnHi + lnLo) / lnBase);
    if (!Number.isFinite(q) || Math.abs(q) > 1e18) return neg ? fmt.negInf : fmt.posInf;
    const [pHi, pLo] = dekkerTwoProd(q, lnBase);
    const rem = ((lnHi - pHi) + lnLo) - pLo;
    const rawRem = (rem / lnBase) * rdxNum;
    if (!Number.isFinite(rawRem)) return neg ? fmt.negInf : fmt.posInf;
    d = BigInt(q) * fmt.rdx + BigInt(Math.trunc(roundHalfAwayF64(rawRem)));
  }
  return clampPosRail(fmt, fmt.one + d, neg, lnBase < 0);
}

export function sbpToFloat(fmt, w, lnBase = fmt.base.lnBase) {
  return Math.fround(sbpToDouble(fmt, w, lnBase));
}

export function floatToSbp(fmt, x, lnBase = fmt.base.lnBase) {
  return doubleToSbp(fmt, Math.fround(x), lnBase);
}
