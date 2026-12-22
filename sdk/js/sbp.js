/**
 * SBP 4-to-64-bit Number System SDK (JavaScript / ES Module)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e, P06, P85, P88), derived from the Rocq/Coq 9.1.1 engine.
 *
 * Zero dependencies. Works in Node.js (v18+) and modern browsers.
 * Uses BigInt for exact 4..64-bit unsigned words and overflow-free unit-offset intermediates.
 */

// ============================================================================
// 1. FIXED PRESET FORMATS & CANONICAL BASES (P74, P00A, P00, P06)
// ============================================================================

export const PRESETS = Object.freeze({
  SBP4:  Object.freeze({ name: "SBP4",  width: 4,  idxBits: 2,  linBits: 2  }),
  SBP6:  Object.freeze({ name: "SBP6",  width: 6,  idxBits: 2,  linBits: 4  }),
  SBP8:  Object.freeze({ name: "SBP8",  width: 8,  idxBits: 3,  linBits: 5  }),
  SBP16: Object.freeze({ name: "SBP16", width: 16, idxBits: 5,  linBits: 11 }),
  SBP32: Object.freeze({ name: "SBP32", width: 32, idxBits: 9,  linBits: 23 }),
  SBP48: Object.freeze({ name: "SBP48", width: 48, idxBits: 12, linBits: 36 }),
  SBP64: Object.freeze({ name: "SBP64", width: 64, idxBits: 16, linBits: 48 }),
});

const LN_SILVER     = Math.log(1 + Math.SQRT2);
const LN_PLASTIC    = Math.log(1.32471795724474602596);
const LN_TRIBONACCI = Math.log(1.83928675521416113255);
const LN_LIGHT_MS   = Math.log(299792.458);
const LN_AVOGADRO   = Math.log(6.02214076e23);
const LN_INV_ALPHA  = Math.log(137.035999177);

export const BASES = Object.freeze({
  E:          Object.freeze({ name: "e",          scaleNum: 1n,                scaleDen: 1n,               lnBase: 1.0 }),
  TWO:        Object.freeze({ name: "2",          scaleNum: 693147180559945n,  scaleDen: 1000000000000000n, lnBase: Math.LN2 }),
  TEN:        Object.freeze({ name: "10",         scaleNum: 2302585092994046n, scaleDen: 1000000000000000n, lnBase: Math.LN10 }),
  PI:         Object.freeze({ name: "pi",         scaleNum: 1144729885849400n, scaleDen: 1000000000000000n, lnBase: Math.log(Math.PI) }),
  PHI:        Object.freeze({ name: "phi",        scaleNum: 481211825059603n,  scaleDen: 1000000000000000n, lnBase: Math.log((1 + Math.sqrt(5)) / 2) }),
  SQRT2:      Object.freeze({ name: "sqrt2",      scaleNum: 346573590279973n,  scaleDen: 1000000000000000n, lnBase: Math.LN2 / 2 }),
  SILVER:     Object.freeze({ name: "silver",     scaleNum: 881373587019543n,  scaleDen: 1000000000000000n, lnBase: LN_SILVER }),
  PLASTIC:    Object.freeze({ name: "plastic",    scaleNum: 281199574322962n,  scaleDen: 1000000000000000n, lnBase: LN_PLASTIC }),
  TRIBONACCI: Object.freeze({ name: "tribonacci", scaleNum: 609377863435976n,  scaleDen: 1000000000000000n, lnBase: LN_TRIBONACCI }),
  LIGHT_MS:   Object.freeze({ name: "light_ms",   scaleNum: 1261084567063196n, scaleDen: 100000000000000n,  lnBase: LN_LIGHT_MS }),
  AVOGADRO:   Object.freeze({ name: "avogadro",   scaleNum: 5475479100511505n, scaleDen: 100000000000000n,  lnBase: LN_AVOGADRO }),
  INV_ALPHA:  Object.freeze({ name: "inv_alpha",  scaleNum: 4920243658572688n, scaleDen: 1000000000000000n, lnBase: LN_INV_ALPHA }),
  ALPHA:      Object.freeze({ name: "alpha",      scaleNum: -4920243658572688n, scaleDen: 1000000000000000n, lnBase: -LN_INV_ALPHA }),
});

function absBig(x) { return x < 0n ? -x : x; }

function gcdBig(a, b) {
  let x = absBig(a), y = absBig(b);
  while (y !== 0n) { const t = x % y; x = y; y = t; }
  return x === 0n ? 1n : x;
}

export function normalizeBase(base = BASES.E) {
  let num = BigInt(base.scaleNum ?? 1n);
  let den = BigInt(base.scaleDen ?? 1n);
  if (den === 0n) throw new RangeError("SBP base scaleDen cannot be zero");
  if (den < 0n) { num = -num; den = -den; }
  const g = gcdBig(num, den);
  num /= g;
  den /= g;
  const lnBase = typeof base.lnBase === "number" ? base.lnBase : Number(num) / Number(den);
  return Object.freeze({
    name: base.name ?? "generic",
    scaleNum: num,
    scaleDen: den,
    lnBase,
  });
}

export function scaleBase(base, k) {
  const K = BigInt(k);
  if (K === 1n) return normalizeBase(base);
  const b = normalizeBase(base);
  return normalizeBase({
    name: `${b.name}^${K}`,
    scaleNum: b.scaleNum * K,
    scaleDen: b.scaleDen,
    lnBase: b.lnBase * Number(K),
  });
}

/**
 * Create a base-agnostic SBP format descriptor from a preset name or object.
 * @param {string|object} presetName - One of SBP4, SBP6, SBP8, SBP16, SBP32, SBP48, SBP64
 * @param {object} [base] - Base descriptor { name, scaleNum, scaleDen, lnBase }
 */
export function makeFormat(presetName, base = BASES.E) {
  const p = typeof presetName === "string" ? PRESETS[presetName] : presetName;
  if (!p || typeof p.width !== "number") throw new Error(`Unknown SBP preset: ${presetName}`);
  const W = BigInt(p.width);
  const I = BigInt(p.idxBits);
  const L = BigInt(p.linBits);
  const rdx = 1n << L;
  const half = 1n << (I - 1n);
  const quarter = 1n << (I - 2n);
  const span = 1n << I;
  const full = 1n << W;
  const mask = full - 1n;
  const msb = 1n << (W - 1n);
  const one = (half + quarter) * rdx; // 0xC0..0 at every width
  const negOne = full - 1n - one;     // 0x3F..F at every width
  return Object.freeze({
    name: p.name,
    width: p.width,
    idxBits: p.idxBits,
    linBits: p.linBits,
    W, I, L,
    rdx, half, quarter, span, full, mask, msb,
    zero: 0n,
    negInf: 1n,
    largestNeg: 2n,
    smallestNeg: msb - 1n,
    smallestPos: msb,
    largestPos: full - 3n,
    posInf: full - 2n,
    nan: full - 1n,
    one,
    negOne,
    base: normalizeBase(base),
  });
}

export function scaleFormat(fmt, k) {
  const K = BigInt(k);
  if (K === 1n) return fmt;
  return makeFormat(fmt, scaleBase(fmt.base, K));
}

export function packWord(fmt, idx, lin) {
  return ((BigInt(idx) << fmt.L) | (BigInt(lin) & (fmt.rdx - 1n))) & fmt.mask;
}

export function wordIdx(fmt, w) {
  return (BigInt(w) & fmt.mask) >> fmt.L;
}

export function wordLin(fmt, w) {
  return BigInt(w) & (fmt.rdx - 1n);
}

export function classify(fmt, w) {
  const c = BigInt(w) & fmt.mask;
  if (c === fmt.zero) return "zero";
  if (c === fmt.negInf) return "neg_inf";
  if (c === fmt.posInf) return "pos_inf";
  if (c === fmt.nan) return "nan";
  return c >= fmt.msb ? "finite_pos" : "finite_neg";
}

export function isSentinel(fmt, w) {
  const k = classify(fmt, w);
  return k === "zero" || k === "neg_inf" || k === "pos_inf" || k === "nan";
}

export function signByPosition(fmt, w) {
  return (BigInt(w) & fmt.mask) >= fmt.msb;
}

/** P00_NumberLine.sbp_neg: sentinel-safe one's complement across virtual sign mirror. */
export function sbpNeg(fmt, w) {
  const c = BigInt(w) & fmt.mask;
  if (c === fmt.zero || c === fmt.nan) return c;
  return fmt.full - 1n - c;
}

/** Euclidean modulo returning [0, N). */
export function modEuc(a, n) {
  const A = BigInt(a), N = BigInt(n);
  const r = A % N;
  return r < 0n ? r + N : r;
}

/** Exact Rocq Z.div floor division (toward -infinity), used by P06/P88 rebase ladders. */
export function floorDiv(num, den) {
  let n = BigInt(num), d = BigInt(den);
  if (d === 0n) throw new RangeError("division by zero");
  if (d < 0n) { n = -n; d = -d; }
  if (n >= 0n) return n / d;
  return -(((-n) + d - 1n) / d);
}

/** Symmetric round-half-away-from-zero rational rounding (preserves op(1/x) == 1/op(x)). */
export function roundHalfAway(num, den) {
  let n = BigInt(num), d = BigInt(den);
  if (d === 0n) throw new RangeError("division by zero");
  if (d < 0n) { n = -n; d = -d; }
  const neg = n < 0n;
  const an = neg ? -n : n;
  const q = an / d;
  const r = an % d;
  const res = 2n * r >= d ? q + 1n : q;
  return neg ? -res : res;
}

function roundHalfAwayF64(v) {
  return v < 0 ? -Math.floor(-v + 0.5) : Math.floor(v + 0.5);
}

function makeOpResult(fmt, word, scaleFactor = 1n) {
  const w = BigInt(word) & fmt.mask;
  const sf = BigInt(scaleFactor);
  return Object.freeze({
    fmt,
    base: fmt.base,
    word: w,
    scaleFactor: sf,
    rebased: sf > 1n,
    valueOf() { return w; },
  });
}

// ============================================================================
// 2. CORE UNIT-OFFSET PRIMITIVES (P00E_NumberLineOps & P00F_TwoReadings)
// ============================================================================

/** P00E.line_add M p q = p + q - M */
export function lineAdd(M, p, q) {
  return BigInt(p) + BigInt(q) - BigInt(M);
}

/** P00E.line_sub M p q = p - q + M */
export function lineSub(M, p, q) {
  return BigInt(p) - BigInt(q) + BigInt(M);
}

/** P00E.line_reflect M p = 2*M - p */
export function lineReflect(M, p) {
  return 2n * BigInt(M) - BigInt(p);
}

/** P00E.line_scale M n p = n*p - (n - 1)*M */
export function lineScale(M, n, p) {
  const N = BigInt(n);
  return N * BigInt(p) - (N - 1n) * BigInt(M);
}

/** P00E.line_remap M f p = M + f(p - M) */
export function lineRemap(M, f, p) {
  const m = BigInt(M);
  return m + BigInt(f(BigInt(p) - m));
}

/** P00E.line_integrate p k = p + k */
export function lineIntegrate(p, k) {
  return BigInt(p) + BigInt(k);
}

/** P00E.line_sum ds = sum(ds) */
export function lineSum(ds) {
  let acc = 0n;
  for (const d of ds) acc += BigInt(d);
  return acc;
}

/** Modular wrapped P00E ops on a ring of size N. */
export function lineAddMod(M, N, p, q) {
  return modEuc(lineAdd(M, p, q), N);
}

export function lineSubMod(M, N, p, q) {
  return modEuc(lineSub(M, p, q), N);
}

export function lineReflectMod(M, N, p) {
  return modEuc(lineReflect(M, p), N);
}

/** Width-tiered raw modular ring kernels. */
export function lineAddU32(M, mask, p, q)  { return ((p + q - M) & mask) >>> 0; }
export function lineSubU32(M, mask, p, q)  { return ((p - q + M) & mask) >>> 0; }
export function lineReflectU32(M, mask, p) { return ((2 * M - p) & mask) >>> 0; }
export function lineAddU64(M, mask, p, q)  { return BigInt.asUintN(64, p + q - M) & mask; }
export function lineSubU64(M, mask, p, q)  { return BigInt.asUintN(64, p - q + M) & mask; }
export function lineReflectU64(M, mask, p) { return BigInt.asUintN(64, 2n * M - p) & mask; }

const mask32 = (bits) => (bits >= 32 ? 0xFFFFFFFF : ((1 << bits) >>> 0) - 1);

export function wlineAdd(bits, M, a, b) {
  bits = Number(bits);
  if (bits < 32) return BigInt(lineAddU32(Number(M), mask32(bits), Number(a), Number(b)));
  if (bits < 64) return lineAddU64(BigInt(M), (1n << BigInt(bits)) - 1n, BigInt(a), BigInt(b));
  return lineAddMod(M, 1n << 64n, a, b);
}
export function wlineSub(bits, M, a, b) {
  bits = Number(bits);
  if (bits < 32) return BigInt(lineSubU32(Number(M), mask32(bits), Number(a), Number(b)));
  if (bits < 64) return lineSubU64(BigInt(M), (1n << BigInt(bits)) - 1n, BigInt(a), BigInt(b));
  return lineSubMod(M, 1n << 64n, a, b);
}
export function wlineReflect(bits, M, a) {
  bits = Number(bits);
  if (bits < 32) return BigInt(lineReflectU32(Number(M), mask32(bits), Number(a)));
  if (bits < 64) return lineReflectU64(BigInt(M), (1n << BigInt(bits)) - 1n, BigInt(a));
  return lineReflectMod(M, 1n << 64n, a);
}

/** Array forms: Uint32Array words for widths below 32, BigUint64Array words for widths 32 and 48. */
export function lineAddU32N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; return out; }
export function lineSubU32N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; return out; }
export function lineAddU64N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; return out; }
export function lineSubU64N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; return out; }

/** P00E.het_prod: two-lane offset product. */
export function hetProd(Ma, Mb, a1, b1, a2, b2) {
  return [lineAdd(Ma, a1, a2), lineAdd(Mb, b1, b2)];
}

/** P00E.het_sum: offset sum with remap. */
export function hetSum(M, remap, a, b) {
  return lineAdd(M, a, lineRemap(M, remap, b));
}

function ceilDivBig(num, den) {
  return num === 0n ? 0n : (num + den - 1n) / den;
}

function clampPosRail(fmt, target, resNeg, invBase = fmt.base.scaleNum < 0n) {
  let posOut;
  if (target < fmt.smallestPos) {
    posOut = invBase ? fmt.posInf : fmt.zero;
  } else if (target > fmt.largestPos) {
    posOut = invBase ? fmt.zero : fmt.posInf;
  } else {
    posOut = target;
  }
  return resNeg ? sbpNeg(fmt, posOut) : posOut;
}

function recoverPosDisp(fmt, d, resNeg) {
  const rawPos = fmt.one + d;
  if (rawPos >= fmt.smallestPos && rawPos <= fmt.largestPos) {
    const out = resNeg ? sbpNeg(fmt, rawPos) : rawPos;
    return makeOpResult(fmt, out, 1n);
  }
  const maxD = d > 0n ? (fmt.largestPos - fmt.one) : (fmt.one - fmt.smallestPos);
  const k = ceilDivBig(absBig(d), maxD);
  const dReb = roundHalfAway(d, k);
  const outFmt = scaleFormat(fmt, k);
  const posWord = outFmt.one + dReb;
  const outWord = resNeg ? sbpNeg(outFmt, posWord) : posWord;
  return makeOpResult(outFmt, outWord, k);
}

function unitGeoCore(fmt, a, b, isDiv, autoRebase) {
  const A = BigInt(a) & fmt.mask;
  const B = BigInt(b) & fmt.mask;
  if (A === fmt.nan || B === fmt.nan) return makeOpResult(fmt, fmt.nan, 1n);
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  const aZero = A === fmt.zero;
  const bZero = B === fmt.zero;
  if (isDiv) {
    if ((aZero && bZero) || (aInf && bInf)) return makeOpResult(fmt, fmt.nan, 1n);
    if (bZero) return makeOpResult(fmt, A < fmt.msb ? fmt.negInf : fmt.posInf, 1n);
    if (aZero || bInf) return makeOpResult(fmt, fmt.zero, 1n);
  } else {
    if ((aZero && bInf) || (aInf && bZero)) return makeOpResult(fmt, fmt.nan, 1n);
    if (aZero || bZero) return makeOpResult(fmt, fmt.zero, 1n);
  }
  const negA = A < fmt.msb;
  const negB = B < fmt.msb;
  const resNeg = negA !== negB;
  if (aInf || bInf) return makeOpResult(fmt, resNeg ? fmt.negInf : fmt.posInf, 1n);
  const posA = negA ? sbpNeg(fmt, A) : A;
  const posB = negB ? sbpNeg(fmt, B) : B;
  const da = posA - fmt.one;
  const db = posB - fmt.one;
  const disp = isDiv ? (da - db) : (da + db);
  if (autoRebase) return recoverPosDisp(fmt, disp, resNeg);
  return makeOpResult(fmt, clampPosRail(fmt, fmt.one + disp, resNeg), 1n);
}

/**
 * Signed, sentinel-aware geometric unit-offset multiplication & division (mirror = fmt.one, P00 & P00F):
 * - unitMul / unitDiv: auto-rebase (B -> B^k) on out-of-range carries.
 * - unitMulSat / unitDivSat: fixed-base saturating variants returning a bare BigInt word.
 */
export function unitMul(fmt, a, b)    { return unitGeoCore(fmt, a, b, false, true); }
export function unitMulSat(fmt, a, b) { return unitGeoCore(fmt, a, b, false, false).word; }
export function unitDiv(fmt, a, b)    { return unitGeoCore(fmt, a, b, true, true); }
export function unitDivSat(fmt, a, b) { return unitGeoCore(fmt, a, b, true, false).word; }

/** Signed, sentinel-aware geometric reciprocal 1/a (auto-rebases extreme sub-unit codes [MSB..MSB+2]). */
export function unitRecip(fmt, a)    { return unitDiv(fmt, fmt.one, a); }
export function unitRecipSat(fmt, a) { return unitDivSat(fmt, fmt.one, a); }

// Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (sameSign ^ carry)
function logOffsetAddCore(fmt, a, b, autoRebase) {
  const A = BigInt(a) & fmt.mask;
  const B = BigInt(b) & fmt.mask;
  if (A === fmt.nan || B === fmt.nan) return makeOpResult(fmt, fmt.nan, 1n);
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  if (aInf && bInf) return makeOpResult(fmt, A === B ? A : fmt.nan, 1n);
  if (aInf) return makeOpResult(fmt, A, 1n);
  if (bInf) return makeOpResult(fmt, B, 1n);
  if (A === fmt.zero) return makeOpResult(fmt, B, 1n);
  if (B === fmt.zero) return makeOpResult(fmt, A, 1n);

  const sum = A + B;
  if (sum === fmt.mask) return makeOpResult(fmt, fmt.zero, 1n);
  const mpPos = fmt.msb;
  const mpNeg = fmt.msb - 1n;
  const sameSign = ((A ^ B) & mpPos) === 0n;
  const carry = sum > fmt.mask;
  const raw = sum - mpPos + (sameSign !== carry ? 1n : 0n);

  if (raw >= fmt.largestNeg && raw <= fmt.largestPos) {
    return makeOpResult(fmt, raw, 1n);
  }
  const resNeg = raw < fmt.largestNeg;
  if (!autoRebase) {
    return makeOpResult(fmt, resNeg ? fmt.negInf : fmt.posInf, 1n);
  }
  const dRes = resNeg ? (mpNeg - raw) : (raw - mpPos);
  const maxD = fmt.largestPos - mpPos;
  const k = ceilDivBig(dRes, maxD);
  const dReb = roundHalfAway(dRes, k);
  const outFmt = scaleFormat(fmt, k);
  const w = resNeg ? (mpNeg - dReb) : (mpPos + dReb);
  return makeOpResult(outFmt, w, k);
}

/**
 * Virtual sign-mirror offset sum & difference (P00F.virtual_sign_mirror_four_cases, flanks mp_pos=MSB, mp_neg=MSB-1):
 * - Exact O(1) opposite-sign cancellation to 0 (A + sbpNeg(A) = 0, A - A = 0)
 * - Sentinel propagation & automatic overflow-recovery rebase (B -> B^k) when da + db > largestPos - MSB
 */
export function logOffsetAdd(fmt, a, b)    { return logOffsetAddCore(fmt, a, b, true); }
export function logOffsetAddSat(fmt, a, b) { return logOffsetAddCore(fmt, a, b, false).word; }

export function logOffsetNeg(fmt, a) {
  return sbpNeg(fmt, a);
}

export function logOffsetSub(fmt, a, b) {
  return logOffsetAdd(fmt, a, sbpNeg(fmt, b));
}

export function logOffsetSubSat(fmt, a, b) {
  return logOffsetAddSat(fmt, a, sbpNeg(fmt, b));
}

// ============================================================================
// 2b. FLUENT SBP WORD VALUE TYPE (AUTO-REBASING & FORMAT-ALIGNING)
// ============================================================================

function sameFormatScale(f1, f2) {
  return f1.width === f2.width &&
    f1.idxBits === f2.idxBits &&
    f1.base.scaleNum * f2.base.scaleDen === f2.base.scaleNum * f1.base.scaleDen;
}

function chooseWiderFormat(f1, f2) {
  if (f1.width !== f2.width) return f1.width > f2.width ? f1 : f2;
  const span1 = absBig(f1.base.scaleNum) * f2.base.scaleDen * f1.quarter;
  const span2 = absBig(f2.base.scaleNum) * f1.base.scaleDen * f2.quarter;
  return span1 >= span2 ? f1 : f2;
}

/**
 * Fluent SBP Word value type carrying its active (fmt, bits) across auto-rebases:
 *   a.add(b) / a.sub(b) -> P00F virtual sign-mirror offset sum / diff (auto-rebasing)
 *   a.mul(b) / a.div(b) -> P00F geometric 1.0-mirror product / quotient (auto-rebasing)
 *   a.neg()             -> sentinel-safe sign-mirror negation (sbpNeg)
 *   a.recip()           -> geometric reciprocal (auto-rebasing)
 */
export class SbpWord {
  constructor(fmt, bits) {
    this.fmt = fmt;
    this.bits = BigInt(bits) & fmt.mask;
  }
  static _alignWith(lhs, rhs, convert) {
    if (!(rhs instanceof SbpWord)) return [lhs.fmt, lhs.bits, BigInt(rhs) & lhs.fmt.mask];
    if (sameFormatScale(lhs.fmt, rhs.fmt)) return [lhs.fmt, lhs.bits, rhs.bits];
    const common = chooseWiderFormat(lhs.fmt, rhs.fmt);
    const a = sameFormatScale(lhs.fmt, common) ? lhs.bits : convert(lhs.fmt, common, lhs.bits);
    const b = sameFormatScale(rhs.fmt, common) ? rhs.bits : convert(rhs.fmt, common, rhs.bits);
    return [common, a, b];
  }
  static _alignGeo(lhs, rhs) { return SbpWord._alignWith(lhs, rhs, convertFormat); }
  static _alignOff(lhs, rhs) { return SbpWord._alignWith(lhs, rhs, convertOffsetFormat); }
  add(rhs) {
    const [f, a, b] = SbpWord._alignOff(this, rhs);
    const r = logOffsetAdd(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  sub(rhs) {
    const [f, a, b] = SbpWord._alignOff(this, rhs);
    const r = logOffsetSub(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  mul(rhs) {
    const [f, a, b] = SbpWord._alignGeo(this, rhs);
    const r = unitMul(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  div(rhs) {
    const [f, a, b] = SbpWord._alignGeo(this, rhs);
    const r = unitDiv(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  neg()     { return new SbpWord(this.fmt, sbpNeg(this.fmt, this.bits)); }
  recip()   { const r = unitRecip(this.fmt, this.bits); return new SbpWord(r.fmt, r.word); }
  gray()    { return new SbpWord(this.fmt, grayEncode(this.bits)); }
  toDouble(){ return sbpToDouble(this.fmt, this.bits, this.fmt.base.lnBase); }
  equals(o) {
    if (o instanceof SbpWord) {
      const [, a, b] = SbpWord._alignGeo(this, o);
      return a === b;
    }
    return this.bits === BigInt(o);
  }
  valueOf() { return this.bits; }
}

/** Rebase transport between bases (P00M / N06 / P06 / P88): exact Rocq Z.div floor scaling about mirror M. */
export function rebaseWord(M, p, fromBase, toBase) {
  const num = BigInt(fromBase.scaleNum) * BigInt(toBase.scaleDen);
  const den = BigInt(fromBase.scaleDen) * BigInt(toBase.scaleNum);
  return lineRemap(M, (d) => floorDiv(d * num, den), p);
}

/**
 * Overflow Recovery Rebase: computes raw line op around mirror M and, if outside [lo, hi],
 * scales the base by the minimal integer k >= 2 (or power-of-2 / exact factor) so M + roundHalfAway(raw - M, k) fits cleanly.
 */
export function overflowRecoverOp(fmt, M, raw, lo = fmt.largestNeg, hi = fmt.largestPos) {
  const m = BigInt(M);
  const r = BigInt(raw);
  if (r >= lo && r <= hi) {
    return makeOpResult(fmt, r, 1n);
  }
  const d = r - m;
  const maxD = d > 0n ? (hi - m) : (m - lo);
  const ad = absBig(d);
  const k = (ad + maxD - 1n) / maxD;
  const w = m + roundHalfAway(d, k);
  const outFmt = scaleFormat(fmt, k);
  return makeOpResult(outFmt, w, k);
}

export function overflowRecoverAdd(fmt, M, a, b) {
  const lo = BigInt(M) >= fmt.msb ? fmt.smallestPos : fmt.largestNeg;
  return overflowRecoverOp(fmt, M, lineAdd(M, a, b), lo, fmt.largestPos);
}

export function overflowRecoverSub(fmt, M, a, b) {
  const lo = BigInt(M) >= fmt.msb ? fmt.smallestPos : fmt.largestNeg;
  return overflowRecoverOp(fmt, M, lineSub(M, a, b), lo, fmt.largestPos);
}

// ============================================================================
// 3. LAYER 1: POLAR, GRAY, REBASE & COMPLEX CYLINDERS (N01-N08, P00C-P00M, P01)
// ============================================================================

/** N04 / P00C / P00D: Gray code bijection & Gray offset adder. */
export function grayEncode(x) {
  const v = BigInt(x);
  return v ^ (v >> 1n);
}

export function grayDecode(g) {
  let v = BigInt(g);
  let x = v;
  while ((v >>= 1n) > 0n) x ^= v;
  return x;
}

export function grayLineAdd(M, ga, gb) {
  return grayEncode(lineAdd(M, grayDecode(ga), grayDecode(gb)));
}

export function grayLineSub(M, ga, gb) {
  return grayEncode(lineSub(M, grayDecode(ga), grayDecode(gb)));
}

/**
 * N01_SignMirrorLine.sbp_not_klein_four_group: commuting (Z2 x Z2) bitwise NOT Klein four-group:
 * - flipSign -> not_sign W (XOR all W bits [W-1:0])
 * - flipUnit -> not_mult W (XOR sub-MSB bits [W-2:0], preserving MSB)
 * - both     -> not_msb  W (XOR MSB [W-1] only)
 */
export function kleinMirror(fmt, w, flipSign, flipUnit) {
  let c = BigInt(w) & fmt.mask;
  if (flipSign) c ^= fmt.mask;
  if (flipUnit) c ^= (fmt.msb - 1n);
  return c;
}

/** N02 / N03 / P00G / P00J: Code-Anchored Polar Cylinder (L_rho x S^1_theta). */
export function polarPack(Wr, Wt, rho, theta) {
  const wt = BigInt(Wt);
  const maskR = (1n << BigInt(Wr)) - 1n;
  const maskT = (1n << wt) - 1n;
  return ((BigInt(rho) & maskR) << wt) | (BigInt(theta) & maskT);
}

export function polarUnpack(Wr, Wt, w) {
  const wt = BigInt(Wt);
  const maskR = (1n << BigInt(Wr)) - 1n;
  const maskT = (1n << wt) - 1n;
  const v = BigInt(w);
  return { rho: (v >> wt) & maskR, theta: v & maskT };
}

/** P00G code-anchored polar multiply: radial mirror Hr = 2^(Wr-1), phase mirror 0. */
export function polarMul(Wr, Wt, w1, w2) {
  const mr = 1n << (BigInt(Wr) - 1n);
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineAdd(Wr, mr, a.rho, b.rho), wlineAdd(Wt, 0n, a.theta, b.theta));
}

export function polarDiv(Wr, Wt, w1, w2) {
  const mr = 1n << (BigInt(Wr) - 1n);
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineSub(Wr, mr, a.rho, b.rho), wlineSub(Wt, 0n, a.theta, b.theta));
}

/** Componentwise offset sum / diff on (rho, theta) with additive radial mirror M = 0 ((0,0) is additive identity). */
export function polarAdd(Wr, Wt, w1, w2) {
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineAdd(Wr, 0n, a.rho, b.rho), wlineAdd(Wt, 0n, a.theta, b.theta));
}

export function polarSub(Wr, Wt, w1, w2) {
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineSub(Wr, 0n, a.rho, b.rho), wlineSub(Wt, 0n, a.theta, b.theta));
}

export function polarConj(Wr, Wt, w) {
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, wlineReflect(Wt, 0n, a.theta));
}

/** P00G / P00J Section 4 code-anchored reciprocal: (2*Hr - rho) mod 2^Wr, (-theta) mod 2^Wt so z * (1/z) == (Hr, 0). */
export function polarRecip(Wr, Wt, w) {
  const mr = 1n << (BigInt(Wr) - 1n);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, wlineReflect(Wr, mr, a.rho), wlineReflect(Wt, 0n, a.theta));
}

export function polarNeg(Wr, Wt, w) {
  const halfTurn = 1n << (BigInt(Wt) - 1n);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, a.theta ^ halfTurn);
}

export function polarRot90(Wr, Wt, w) {
  const quarterTurn = 1n << (BigInt(Wt) - 2n);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, wlineAdd(Wt, 0n, a.theta, quarterTurn));
}

/**
 * N07_ComplexLine / P00J_PolarMirrorCylinder: 0-carry single-word bitwise complex symmetry group (Z2)^3
 * on the virtual-mirror 1D complex line L_C (|z|=1 between Hr-1 and Hr; real axis between 2^Wt-1 and 0).
 */
export function cxRecip(Wr, Wt, w) {
  const mask = (1n << BigInt(Wr + Wt)) - 1n;
  return (BigInt(w) & mask) ^ mask;
}

export function cxConj(Wr, Wt, w) {
  const maskW = (1n << BigInt(Wr + Wt)) - 1n;
  const maskT = (1n << BigInt(Wt)) - 1n;
  return (BigInt(w) & maskW) ^ maskT;
}

export function cxRad(Wr, Wt, w) {
  const wt = BigInt(Wt);
  const maskW = (1n << (BigInt(Wr) + wt)) - 1n;
  const maskHi = ((1n << BigInt(Wr)) - 1n) << wt;
  return (BigInt(w) & maskW) ^ maskHi;
}

export function cxNeg(Wr, Wt, w) {
  const maskW = (1n << BigInt(Wr + Wt)) - 1n;
  return (BigInt(w) & maskW) ^ (1n << (BigInt(Wt) - 1n));
}

export function cxImag(Wr, Wt, w) {
  const maskW = (1n << BigInt(Wr + Wt)) - 1n;
  const maskTm1 = (1n << (BigInt(Wt) - 1n)) - 1n;
  return (BigInt(w) & maskW) ^ maskTm1;
}

export function cxRot90(Wr, Wt, w) {
  return polarRot90(Wr, Wt, w);
}

/**
 * Fluent Polar / Complex SBP Word (L_rho x S^1_theta):
 *   z1.mul(z2) / z1.div(z2) -> polarMul / polarDiv (radial mirror Hr = 2^(Wr-1))
 *   z1.add(z2) / z1.sub(z2) -> polarAdd / polarSub (componentwise offset sum / diff, radial mirror 0)
 *   z.neg() / z.rot90()     -> half-turn negation (-z) / quarter-turn (+90 deg, i*z)
 *   z.conj() / z.recip()    -> code-anchored conjugate & exact inverse (z * z.recip() == 1)
 */
export class SbpPolar {
  constructor(Wr, Wt, bits) {
    this.Wr = Wr;
    this.Wt = Wt;
    this.mask = (1n << BigInt(Wr + Wt)) - 1n;
    this.bits = BigInt(bits) & this.mask;
  }
  static from(Wr, Wt, rho, theta) { return new SbpPolar(Wr, Wt, polarPack(Wr, Wt, rho, theta)); }
  unpack()   { return polarUnpack(this.Wr, this.Wt, this.bits); }
  mul(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarMul(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  div(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarDiv(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  add(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarAdd(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  sub(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarSub(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  neg()      { return new SbpPolar(this.Wr, this.Wt, polarNeg(this.Wr, this.Wt, this.bits)); }
  rot90()    { return new SbpPolar(this.Wr, this.Wt, polarRot90(this.Wr, this.Wt, this.bits)); }
  conj()     { return new SbpPolar(this.Wr, this.Wt, polarConj(this.Wr, this.Wt, this.bits)); }
  recip()    { return new SbpPolar(this.Wr, this.Wt, polarRecip(this.Wr, this.Wt, this.bits)); }
  equals(o)  { return this.bits === (o.bits ?? BigInt(o)); }
  valueOf()  { return this.bits; }
}

function mapSentinel(cls, toFmt) {
  if (cls === "zero") return toFmt.zero;
  if (cls === "neg_inf") return toFmt.negInf;
  if (cls === "pos_inf") return toFmt.posInf;
  if (cls === "nan") return toFmt.nan;
  return null;
}

/**
 * Mutual SBP-to-SBP geometric format conversion (around 1.0 mirror, symmetric roundHalfAway, handles lnBase < 0).
 */
export function convertFormat(fromFmt, toFmt, w) {
  const cls = classify(fromFmt, w);
  const sent = mapSentinel(cls, toFmt);
  if (sent !== null) return sent;
  const neg = cls === "finite_neg";
  const posW = neg ? sbpNeg(fromFmt, w) : (BigInt(w) & fromFmt.mask);
  const d = posW - fromFmt.one;
  const num = d * toFmt.rdx * fromFmt.base.scaleNum * toFmt.base.scaleDen;
  const den = fromFmt.rdx * fromFmt.base.scaleDen * toFmt.base.scaleNum;
  const dTo = roundHalfAway(num, den);
  const target = toFmt.one + dTo;
  return clampPosRail(toFmt, target, neg);
}

/**
 * Mutual SBP-to-SBP linear/offset-reading format conversion (around virtual sign-mirror flanks mp_pos=MSB, mp_neg=MSB-1).
 */
export function convertOffsetFormat(fromFmt, toFmt, w) {
  const cls = classify(fromFmt, w);
  const sent = mapSentinel(cls, toFmt);
  if (sent !== null) return sent;
  let neg = cls === "finite_neg";
  const c = BigInt(w) & fromFmt.mask;
  const d = neg ? ((fromFmt.msb - 1n) - c) : (c - fromFmt.msb);
  if ((fromFmt.base.scaleNum < 0n) !== (toFmt.base.scaleNum < 0n)) neg = !neg;
  const num = d * toFmt.rdx * absBig(fromFmt.base.scaleNum) * toFmt.base.scaleDen;
  const den = fromFmt.rdx * fromFmt.base.scaleDen * absBig(toFmt.base.scaleNum);
  const dTo = roundHalfAway(num, den);
  const maxD = toFmt.largestPos - toFmt.msb;
  if (dTo > maxD) return neg ? toFmt.negInf : toFmt.posInf;
  return neg ? ((toFmt.msb - 1n) - dTo) : (toFmt.msb + dTo);
}

/**
 * Exact base-exponent (d / 2^L) & log10(|val|) reader without IEEE f64 exp() overflow.
 * Works across SBP4..SBP64 and AVOGADRO (spans up to >10^388,000).
 */
export function sbpLog10(fmt, w, lnBase = fmt.base.lnBase) {
  const cls = classify(fmt, w);
  if (cls === "zero") return -Infinity;
  if (cls === "nan") return NaN;
  if (cls === "pos_inf" || cls === "neg_inf") return Infinity;
  const neg = cls === "finite_neg";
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
  if (cls === "zero") return 0.0;
  if (cls === "neg_inf") return -Infinity;
  if (cls === "pos_inf") return Infinity;
  if (cls === "nan") return NaN;
  const c = BigInt(w) & fmt.mask;
  const neg = c < fmt.msb;
  const d = neg ? ((fmt.msb - 1n) - c) : (c - fmt.msb);
  const qIdx = d / fmt.rdx;
  const rLin = d - qIdx * fmt.rdx;
  const mag = lnBase * (Number(qIdx) + Number(rLin) / Number(fmt.rdx));
  return neg ? -mag : mag;
}

/**
 * IEEE 754 binary64 (JS Number) & binary32 <-> SBP conversion (symmetric roundHalfAway, 62-bit exact SBP64, lnBase < 0 safe).
 */
const _f64Buf = new ArrayBuffer(8);
const _f64View = new DataView(_f64Buf);
const LN2_HI = 0.6931471803691238;
const LN2_LO = 1.9082149292705877e-10;
const DEKKER_SPLIT = 134217729.0; // 2^27 + 1
const EXP_OVERFLOW_LIMIT = 710.0;
const EXP_UNDERFLOW_LIMIT = -746.0;
const SUBNORMAL_SCALE = 18014398509481984.0; // 2^54
const DEKKER_SHIFT32 = 4294967296.0; // 2^32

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

export function sbpToDouble(fmt, w, lnBase = fmt.base.lnBase) {
  const cls = classify(fmt, w);
  if (cls === "zero") return 0.0;
  if (cls === "neg_inf") return -Infinity;
  if (cls === "pos_inf") return Infinity;
  if (cls === "nan") return NaN;
  const neg = cls === "finite_neg";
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

/** N06 / P00M / P01: 3-Lane Rebase Cylinder (L_rho x S^1_theta x L_beta). */
export function rebaseCylPack(Wr, Wt, Wb, rho, theta, beta) {
  const wt = BigInt(Wt), wb = BigInt(Wb);
  const mr = (1n << BigInt(Wr)) - 1n;
  const mt = (1n << wt) - 1n;
  const mb = (1n << wb) - 1n;
  return ((((BigInt(rho) & mr) << wt) | (BigInt(theta) & mt)) << wb) | (BigInt(beta) & mb);
}

export function rebaseCylUnpack(Wr, Wt, Wb, q) {
  const wt = BigInt(Wt), wb = BigInt(Wb);
  const v = BigInt(q);
  return {
    rho: (v >> (wt + wb)) & ((1n << BigInt(Wr)) - 1n),
    theta: (v >> wb) & ((1n << wt) - 1n),
    beta: v & ((1n << wb) - 1n),
  };
}

/** N08: Minimal 2-bit sentinel line (0=zero, 1=-inf, 2=+inf, 3=NaN). */
export function sentinel2Neg(s) {
  const v = BigInt(s) & 3n;
  return (v === 0n || v === 3n) ? v : (3n - v);
}

// ============================================================================
// 4. LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26, P02)
// ============================================================================

/** N09 / N10: Discrete radial-decay & phase-oscillation offset step on cylinder. */
export function decayOscStep(Mrho, Nrho, Ntheta, rho, theta, dRho, dTheta) {
  return {
    rho: lineSubMod(Mrho, Nrho, rho, dRho),
    theta: lineAddMod(0n, Ntheta, theta, dTheta),
  };
}

/** N11: Discrete Gaussian radial defect (offset-squared about mirror M). */
export function gaussRadialDefect(M, x) {
  const d = BigInt(x) - BigInt(M);
  return d * d;
}

/** N12: Computable modular exponentiation & Legendre quadratic character qleg(p, n) in {-1, 0, 1}. */
export function zpowMod(a, k, p) {
  let base = modEuc(a, p);
  let exp = BigInt(k);
  const mod = BigInt(p);
  let res = modEuc(1n, mod);
  while (exp > 0n) {
    if (exp & 1n) res = (res * base) % mod;
    base = (base * base) % mod;
    exp >>= 1n;
  }
  return res;
}

export function qleg(p, n) {
  const P = BigInt(p);
  const r = modEuc(n, P);
  if (r === 0n) return 0n;
  const e = zpowMod(r, (P - 1n) / 2n, P);
  return e === 1n ? 1n : -1n;
}

/** N13: Aryabhata Kuttaka (signed least-absolute-remainder extended GCD & SL2(Z) step). */
export function kuttakaGcd(a, b) {
  let r0 = BigInt(a), r1 = BigInt(b);
  let s0 = 1n, s1 = 0n;
  let t0 = 0n, t1 = 1n;
  while (r1 !== 0n) {
    const q = (2n * r0 + (r0 >= 0n ? r1 : -r1)) / (2n * r1);
    const r2 = r0 - q * r1;
    const s2 = s0 - q * s1;
    const t2 = t0 - q * t1;
    r0 = r1; r1 = r2;
    s0 = s1; s1 = s2;
    t0 = t1; t1 = t2;
  }
  if (r0 < 0n) { r0 = -r0; s0 = -s0; t0 = -t0; }
  return { gcd: r0, x: s0, y: t0 };
}

/** N14: Divisor convolution (1 * qleg_p)(n) = sum_{d | n} qleg(p, d). */
export function divisorConvQleg(p, n) {
  const N = BigInt(n);
  let sum = 0n;
  for (let d = 1n; d * d <= N; d++) {
    if (N % d === 0n) {
      sum += qleg(p, d);
      const q = N / d;
      if (q !== d) sum += qleg(p, q);
    }
  }
  return sum;
}

/** N15: Von Mangoldt prime-power detector: returns p if n = p^k (k >= 1), else 1. */
export function vonMangoldtBase(n) {
  let x = BigInt(n);
  if (x <= 1n) return 1n;
  for (let d = 2n; d * d <= x; d++) {
    if (x % d === 0n) {
      const p = d;
      while (x % d === 0n) x /= d;
      return x === 1n ? p : 1n;
    }
  }
  return x;
}

/** N16: Radical rad(n) = product of distinct prime factors of n. */
export function radical(n) {
  let x = BigInt(n);
  if (x <= 1n) return 1n;
  let rad = 1n;
  for (let d = 2n; d * d <= x; d++) {
    if (x % d === 0n) {
      rad *= d;
      while (x % d === 0n) x /= d;
    }
  }
  if (x > 1n) rad *= x;
  return rad;
}

/** N17-N20: Lattice 2x2 determinant (covolume), residue unit inverse, affine 1-cocycle. */
export function latticeCovolume2(a, b, c, d) {
  const det = BigInt(a) * BigInt(d) - BigInt(b) * BigInt(c);
  return det < 0n ? -det : det;
}

export function modInverse(a, m) {
  const { gcd, x } = kuttakaGcd(a, m);
  if (gcd !== 1n) return null;
  return modEuc(x, m);
}

export function affineCocycle(M, shift, p) {
  return lineAdd(M, p, shift);
}

/** N21: Eisenstein norm N(a + b*omega) = a^2 - a*b + b^2. */
export function eisensteinNorm(a, b) {
  const A = BigInt(a), B = BigInt(b);
  return A * A - A * B + B * B;
}

/** N22: Exact integer Fast Walsh-Hadamard Transform (FWHT). */
export function fwht(arr) {
  const a = arr.map((x) => BigInt(x));
  const n = a.length;
  for (let len = 1; len < n; len <<= 1) {
    for (let i = 0; i < n; i += len << 1) {
      for (let j = 0; j < len; j++) {
        const u = a[i + j];
        const v = a[i + j + len];
        a[i + j] = u + v;
        a[i + j + len] = u - v;
      }
    }
  }
  return a;
}

/** N23-N26: Idele-norm product of local valuations (offset sum in log-valuation). */
export function ideleNormOffset(M, localVals) {
  let acc = BigInt(M);
  for (const v of localVals) acc = lineAdd(M, acc, v);
  return acc;
}

// ============================================================================
// 5. LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
// ============================================================================

/** N27 / N28: Discrete rebase integral accumulator & hyperbolic mirror pair (cosh/sinh offset). */
export function rebaseIntegral(p0, drives) {
  return lineIntegrate(p0, lineSum(drives));
}

export function hyperbolicPair(M, p) {
  const ref = lineReflect(M, p);
  return { pos: BigInt(p), mirror: ref, sum: lineAdd(M, p, ref) };
}

/** N29 / N30: Elliptic curve discriminant Delta = -16(4a^3 + 27b^2) (exact Z). */
export function ellipticDiscriminant(a, b) {
  const A = BigInt(a), B = BigInt(b);
  return -16n * (4n * A * A * A + 27n * B * B);
}

/** N31: Shtuka rank-2 Frobenius trace/det invariant over Z/pZ. */
export function shtukaFrobChar(p, a, b, c, d) {
  const P = BigInt(p);
  return {
    trace: modEuc(BigInt(a) + BigInt(d), P),
    det: modEuc(BigInt(a) * BigInt(d) - BigInt(b) * BigInt(c), P),
  };
}

/** N32: Dual-reading linear solver step (unit-offset residual update). */
export function dualReadingStep(M, state, target) {
  const residual = lineSub(M, target, state);
  return { next: lineAdd(M, state, residual), residual };
}

/** N33 / P00X: 2x2 symmetric metric tensor trace, determinant, and trace-free split (exact integer). */
export function tensor2x2Invariants(g11, g12, g22) {
  const a = BigInt(g11), b = BigInt(g12), c = BigInt(g22);
  return {
    trace: a + c,
    det: a * c - b * b,
    traceFreeDiagDiff: a - c,
    offDiag: b,
  };
}

/** P03e: Half-space defect max(0, a.x - b) for exact integer half-spaces. */
export function halfSpaceDefect(coeffs, x, rhs) {
  let dot = 0n;
  for (let i = 0; i < coeffs.length; i++) dot += BigInt(coeffs[i]) * BigInt(x[i]);
  const diff = dot - BigInt(rhs);
  return diff > 0n ? diff : 0n;
}

export function polyhedronOk(halfSpaces, x) {
  return halfSpaces.every(({ coeffs, rhs }) => halfSpaceDefect(coeffs, x, rhs) === 0n);
}

// ============================================================================
// 11. PURE 32-BIT INTEGER API FOR WIDTHS < 32 (SBP4, SBP6, SBP8, SBP16)
//     Zero BigInt, zero IEEE floats inside SBP arithmetic (exact Coq P00F).
// ============================================================================

const U24_BASE = 16777216; // 2^24 exact integer limb base (all limb products < 2^48 < 2^53)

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

function normalizeBaseU32(base = BASES.E) {
  let num = Number(base.scaleNum ?? 1);
  let den = Number(base.scaleDen ?? 1);
  if (den === 0) throw new RangeError("SBP base scaleDen cannot be zero");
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
  if (c === fmt.zero) return "zero";
  if (c === fmt.negInf) return "neg_inf";
  if (c === fmt.posInf) return "pos_inf";
  if (c === fmt.nan) return "nan";
  return c >= fmt.msb ? "finite_pos" : "finite_neg";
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

function unitGeoCoreU32(fmt, a, b, isDiv, autoRebase) {
  const A = a & fmt.mask;
  const B = b & fmt.mask;
  if (A === fmt.nan || B === fmt.nan) return makeOpResultU32(fmt, fmt.nan, 1);
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  const aZero = A === fmt.zero;
  const bZero = B === fmt.zero;
  if (isDiv) {
    if ((aZero && bZero) || (aInf && bInf)) return makeOpResultU32(fmt, fmt.nan, 1);
    if (bZero) return makeOpResultU32(fmt, A < fmt.msb ? fmt.negInf : fmt.posInf, 1);
    if (aZero || bInf) return makeOpResultU32(fmt, fmt.zero, 1);
  } else {
    if ((aZero && bInf) || (aInf && bZero)) return makeOpResultU32(fmt, fmt.nan, 1);
    if (aZero || bZero) return makeOpResultU32(fmt, fmt.zero, 1);
  }
  const negA = A < fmt.msb;
  const negB = B < fmt.msb;
  const resNeg = negA !== negB;
  if (aInf || bInf) return makeOpResultU32(fmt, resNeg ? fmt.negInf : fmt.posInf, 1);
  const posA = negA ? sbpNegU32(fmt, A) : A;
  const posB = negB ? sbpNegU32(fmt, B) : B;
  const disp = isDiv ? ((posA - fmt.one) - (posB - fmt.one)) : ((posA - fmt.one) + (posB - fmt.one));
  if (autoRebase) return recoverPosDispU32(fmt, disp, resNeg);
  return makeOpResultU32(fmt, clampPosRailU32(fmt, fmt.one + disp, resNeg), 1);
}

export function unitMulSatU32(fmt, a, b) { return unitGeoCoreU32(fmt, a, b, false, false).word; }
export function unitDivSatU32(fmt, a, b) { return unitGeoCoreU32(fmt, a, b, true, false).word; }
export function unitRecipSatU32(fmt, a)  { return unitDivSatU32(fmt, fmt.one, a); }
export function unitMulU32(fmt, a, b)    { return unitGeoCoreU32(fmt, a, b, false, true); }
export function unitDivU32(fmt, a, b)    { return unitGeoCoreU32(fmt, a, b, true, true); }
export function unitRecipU32(fmt, a)     { return unitDivU32(fmt, fmt.one, a); }

// Exact Coq P00F.vadd on plain JS integers (no BigInt, no floats):
//   raw = sum - msb + (sameSign ^ carry)
function logOffsetAddCoreU32(fmt, a, b, autoRebase) {
  const A = a & fmt.mask;
  const B = b & fmt.mask;
  if (A === fmt.nan || B === fmt.nan) return makeOpResultU32(fmt, fmt.nan, 1);
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  if (aInf && bInf) return makeOpResultU32(fmt, A === B ? A : fmt.nan, 1);
  if (aInf) return makeOpResultU32(fmt, A, 1);
  if (bInf) return makeOpResultU32(fmt, B, 1);
  if (A === fmt.zero) return makeOpResultU32(fmt, B, 1);
  if (B === fmt.zero) return makeOpResultU32(fmt, A, 1);

  const sum = A + B;
  if (sum === fmt.mask) return makeOpResultU32(fmt, fmt.zero, 1);
  const mpPos = fmt.msb;
  const mpNeg = fmt.msb - 1;
  const sameSign = ((A ^ B) & mpPos) === 0 ? 1 : 0;
  const carry = sum > fmt.mask ? 1 : 0;
  const raw = sum - mpPos + (sameSign ^ carry);

  if (raw >= fmt.largestNeg && raw <= fmt.largestPos) {
    return makeOpResultU32(fmt, raw, 1);
  }
  const resNeg = raw < fmt.largestNeg;
  if (!autoRebase) {
    return makeOpResultU32(fmt, resNeg ? fmt.negInf : fmt.posInf, 1);
  }
  const dRes = resNeg ? (mpNeg - raw) : (raw - mpPos);
  const maxD = fmt.largestPos - mpPos;
  const k = ceilDivU32(dRes, maxD);
  const dReb = roundHalfAwayU32(dRes, k);
  const outFmt = scaleFormatU32(fmt, k);
  return makeOpResultU32(outFmt, resNeg ? (mpNeg - dReb) : (mpPos + dReb), k);
}

export function logOffsetAddSatU32(fmt, a, b) { return logOffsetAddCoreU32(fmt, a, b, false).word; }
export function logOffsetSubSatU32(fmt, a, b) { return logOffsetAddSatU32(fmt, a, sbpNegU32(fmt, b)); }
export function logOffsetAddU32(fmt, a, b)    { return logOffsetAddCoreU32(fmt, a, b, true); }
export function logOffsetSubU32(fmt, a, b)    { return logOffsetAddU32(fmt, a, sbpNegU32(fmt, b)); }

function formatScalePartsU32(fmt) {
  const b = fmt.base ?? { scaleNum: 1, scaleDen: 1 };
  const sNum = b.scaleNum < 0 ? -b.scaleNum : b.scaleNum;
  const inv = b.scaleNum < 0 || !!fmt.invBase;
  return { sNum, sDen: b.scaleDen, k: fmt.scaleK ?? 1, inv };
}

function mapSentinelU32(cls, toFmt) {
  if (cls === "zero") return toFmt.zero;
  if (cls === "neg_inf") return toFmt.negInf;
  if (cls === "pos_inf") return toFmt.posInf;
  if (cls === "nan") return toFmt.nan;
  return null;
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
  const sent = mapSentinelU32(cls, toFmt);
  if (sent !== null) return sent;
  const isNeg = cls === "finite_neg";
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
  const sent = mapSentinelU32(cls, toFmt);
  if (sent !== null) return sent;
  let neg = cls === "finite_neg";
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
  if (cls === "zero") return 0.0;
  if (cls === "neg_inf") return -Infinity;
  if (cls === "pos_inf") return Infinity;
  if (cls === "nan") return NaN;
  const isNeg = cls === "finite_neg";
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
  equals(o) {
    if (o instanceof SbpWordU32) {
      const [, a, b] = SbpWordU32._align(this, o, convertFormatU32);
      return a === b;
    }
    return this.bits === o;
  }
  valueOf() { return this.bits; }
}

// Pure 32-bit integer Polar / Complex Cylinder (Wr + Wt < 32, zero BigInt, zero floats)
export function polarPackU32(Wr, Wt, rho, theta) {
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  return (((rho & maskR) << Wt) | (theta & maskT)) >>> 0;
}

export function polarUnpackU32(Wr, Wt, w) {
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  return { rho: (w >>> Wt) & maskR, theta: w & maskT };
}

export function polarMulU32(Wr, Wt, w1, w2) {
  const mr = 1 << (Wr - 1);
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  const r1 = (w1 >>> Wt) & maskR, t1 = w1 & maskT;
  const r2 = (w2 >>> Wt) & maskR, t2 = w2 & maskT;
  return polarPackU32(Wr, Wt, lineAddU32(mr, maskR, r1, r2), lineAddU32(0, maskT, t1, t2));
}

export function polarDivU32(Wr, Wt, w1, w2) {
  const mr = 1 << (Wr - 1);
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  const r1 = (w1 >>> Wt) & maskR, t1 = w1 & maskT;
  const r2 = (w2 >>> Wt) & maskR, t2 = w2 & maskT;
  return polarPackU32(Wr, Wt, lineSubU32(mr, maskR, r1, r2), lineSubU32(0, maskT, t1, t2));
}

export function polarConjU32(Wr, Wt, w) {
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  return polarPackU32(Wr, Wt, (w >>> Wt) & maskR, lineReflectU32(0, maskT, w & maskT));
}

export function polarRecipU32(Wr, Wt, w) {
  const mr = 1 << (Wr - 1);
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  return polarPackU32(Wr, Wt, lineReflectU32(mr, maskR, (w >>> Wt) & maskR), lineReflectU32(0, maskT, w & maskT));
}

export function polarNegU32(Wr, Wt, w) {
  const maskW = (1 << (Wr + Wt)) - 1;
  return ((w & maskW) ^ (1 << (Wt - 1))) >>> 0;
}

export function polarRot90U32(Wr, Wt, w) {
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  const qTurn = 1 << (Wt - 2);
  return polarPackU32(Wr, Wt, (w >>> Wt) & maskR, lineAddU32(0, maskT, w & maskT, qTurn));
}

/** Auto-rebasing pure-u32 polar multiply (exact phase mod 2^Wt; w1 at scaleK1, w2 at scaleK2). */
export function polarMulRebaseU32(Wr, Wt, scaleK1, w1, w2, scaleK2 = scaleK1) {
  const hr = 1 << (Wr - 1);
  const maskR = (1 << Wr) - 1;
  const maskT = (1 << Wt) - 1;
  const d1 = ((w1 >>> Wt) & maskR) - hr;
  const d2 = ((w2 >>> Wt) & maskR) - hr;
  const theta = ((w1 & maskT) + (w2 & maskT)) & maskT;
  const baseK = scaleK1 >= scaleK2 ? scaleK1 : scaleK2;
  const dTotal = d1 * scaleK1 + d2 * scaleK2;
  const absTotal = dTotal < 0 ? -dTotal : dTotal;
  const maxD = dTotal > 0 ? (hr - 1) : hr;
  if (absTotal <= maxD * baseK) {
    const dOut = roundHalfAwayU32(dTotal, baseK);
    return { word: (((hr + dOut) << Wt) | theta) >>> 0, scaleK: baseK };
  }
  const k = ceilDivU32(absTotal, maxD);
  const dReb = roundHalfAwayU32(dTotal, k);
  return { word: (((hr + dReb) << Wt) | theta) >>> 0, scaleK: k };
}

/** N07 / P00J single-instruction 0-carry (Z2)^3 symmetry group (Wr + Wt < 32, zero BigInt). */
export function cxRecipU32(Wr, Wt, w) { const m = (1 << (Wr + Wt)) - 1; return ((w & m) ^ m) >>> 0; }
export function cxConjU32(Wr, Wt, w)  { const mW = (1 << (Wr + Wt)) - 1; const mT = (1 << Wt) - 1; return ((w & mW) ^ mT) >>> 0; }
export function cxRadU32(Wr, Wt, w)   { const mW = (1 << (Wr + Wt)) - 1; const mH = ((1 << Wr) - 1) << Wt; return ((w & mW) ^ mH) >>> 0; }
export function cxNegU32(Wr, Wt, w)   { const mW = (1 << (Wr + Wt)) - 1; return ((w & mW) ^ (1 << (Wt - 1))) >>> 0; }
export function cxImagU32(Wr, Wt, w)  { const mW = (1 << (Wr + Wt)) - 1; const mTm1 = (1 << (Wt - 1)) - 1; return ((w & mW) ^ mTm1) >>> 0; }
