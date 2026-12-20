/**
 * SBP 4-to-64-bit Number System SDK (JavaScript / ES Module)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e), derived from the Rocq/Coq 9.1.1 formal proof engine.
 *
 * Zero dependencies. Works in Node.js (v18+) and modern browsers.
 * Uses BigInt for exact 4..64-bit unsigned words and overflow-free unit-offset intermediates.
 */

// ============================================================================
// 1. FIXED PRESET FORMATS (P74_Widths, P00A_WordStructure, P00_NumberLine)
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

export const BASES = Object.freeze({
  E:     Object.freeze({ name: "e",     scaleNum: 1n,        scaleDen: 1n,        lnBase: 1.0 }),
  TWO:   Object.freeze({ name: "2",     scaleNum: 693147n,   scaleDen: 1000000n,  lnBase: Math.LN2 }),
  TEN:   Object.freeze({ name: "10",    scaleNum: 2302585n,  scaleDen: 1000000n,  lnBase: Math.LN10 }),
  PI:    Object.freeze({ name: "pi",    scaleNum: 1144730n,  scaleDen: 1000000n,  lnBase: Math.log(Math.PI) }),
  PHI:       Object.freeze({ name: "phi",       scaleNum: 481212n,    scaleDen: 1000000n, lnBase: Math.log((1 + Math.sqrt(5)) / 2) }),
  SQRT2:     Object.freeze({ name: "sqrt2",     scaleNum: 346574n,    scaleDen: 1000000n, lnBase: Math.LN2 / 2 }),
  AVOGADRO:  Object.freeze({ name: "avogadro",  scaleNum: 54754791n,  scaleDen: 1000000n, lnBase: Math.log(6.02214076e23) }),
  INV_ALPHA: Object.freeze({ name: "inv_alpha", scaleNum: 4920244n,   scaleDen: 1000000n, lnBase: Math.log(137.035999177) }),
  ALPHA:     Object.freeze({ name: "alpha",     scaleNum: -4920244n,  scaleDen: 1000000n, lnBase: -Math.log(137.035999177) }),
});

/**
 * Create a base-agnostic SBP format descriptor from a preset name or object.
 * @param {string|object} presetName - One of SBP4, SBP6, SBP8, SBP16, SBP32, SBP48, SBP64
 * @param {object} [base] - Arbitrary base descriptor { name, unitMirrorOffset, scaleNum, scaleDen }
 */
export function makeFormat(presetName, base = { name: "generic", scaleNum: 1n, scaleDen: 1n }) {
  const p = typeof presetName === "string" ? PRESETS[presetName] : presetName;
  if (!p) throw new Error(`Unknown SBP preset: ${presetName}`);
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
    base: Object.freeze({
      name: base.name ?? "generic",
      scaleNum: BigInt(base.scaleNum ?? 1n),
      scaleDen: BigInt(base.scaleDen ?? 1n),
    }),
  });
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

/**
 * Width-tiered kernels (mirror reads reduced mod 2^bits by a mask).
 *   bits < 32     : unsigned 32-bit arithmetic (Number / Uint32Array)
 *   bits 32..63   : unsigned 64-bit arithmetic (BigInt.asUintN(64) / BigUint64Array) — SBP32, SBP48
 *   bits == 64    : wide intermediates (lineAddMod / lineSubMod / lineReflectMod)
 * Results are identical to the wide line*Mod path.
 */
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

/** P00E.het_sum: offset sum with remap (used for log-format offset sum/diff). */
export function hetSum(M, remap, a, b) {
  return lineAdd(M, a, lineRemap(M, remap, b));
}

/**
 * Format-level unit-offset operations (P00F Two-Readings):
 * - Geometric reading (mirror = fmt.one): add -> product, sub -> quotient, reflect -> reciprocal.
 * - Offset reading (mirror = fmt.msb):    add -> log-format offset sum, sub -> log-format offset diff, reflect -> offset negation.
 * All pure integer unit-offset ops, wrapped to [0, full).
 */
export function unitMul(fmt, a, b) { return wlineAdd(fmt.width, fmt.one, a, b); }
export function unitDiv(fmt, a, b) { return wlineSub(fmt.width, fmt.one, a, b); }
export function unitRecip(fmt, a)  { return wlineReflect(fmt.width, fmt.one, a); }

/** Log-format offset sum & difference using the unit-offset mechanism about the sign mirror (fmt.msb). */
export function logOffsetAdd(fmt, a, b) { return wlineAdd(fmt.width, fmt.msb, a, b); }
export function logOffsetSub(fmt, a, b) { return wlineSub(fmt.width, fmt.msb, a, b); }
export function logOffsetNeg(fmt, a)    { return wlineReflect(fmt.width, fmt.msb, a); }

/**
 * Fluent SBP Word value type (JS does not support custom operator overloading):
 *   a.add(b) / a.sub(b) -> log-format offset sum / difference (mirror = MSB)
 *   a.mul(b) / a.div(b) -> geometric unit-offset product / quotient (mirror = 1.0)
 *   a.neg()             -> sentinel-safe sign-mirror negation (sbpNeg)
 *   a.recip()           -> geometric unit-offset reciprocal (mirror = 1.0)
 */
export class SbpWord {
  constructor(fmt, bits) {
    this.fmt = fmt;
    this.bits = BigInt(bits) & fmt.mask;
  }
  add(rhs)   { return new SbpWord(this.fmt, logOffsetAdd(this.fmt, this.bits, rhs.bits ?? rhs)); }
  sub(rhs)   { return new SbpWord(this.fmt, logOffsetSub(this.fmt, this.bits, rhs.bits ?? rhs)); }
  mul(rhs)   { return new SbpWord(this.fmt, unitMul(this.fmt, this.bits, rhs.bits ?? rhs)); }
  div(rhs)   { return new SbpWord(this.fmt, unitDiv(this.fmt, this.bits, rhs.bits ?? rhs)); }
  neg()      { return new SbpWord(this.fmt, sbpNeg(this.fmt, this.bits)); }
  recip()    { return new SbpWord(this.fmt, unitRecip(this.fmt, this.bits)); }
  gray()     { return new SbpWord(this.fmt, grayEncode(this.bits)); }
  equals(o)  { return this.bits === (o.bits ?? BigInt(o)); }
  valueOf()  { return this.bits; }
}

/** Rebase transport between bases (P00M / N06 / P01): exact integer rational scaling of displacement about mirror M. */
export function rebaseWord(M, p, fromBase, toBase) {
  const num = fromBase.scaleNum * toBase.scaleDen;
  const den = fromBase.scaleDen * toBase.scaleNum;
  return lineRemap(M, (d) => (d * num) / den, p);
}

/**
 * Overflow Recovery Rebase: computes lineAdd(M, a, b) (or lineSub) and, if the
 * result exceeds [lo, hi], automatically scales the base by the minimal power of 2
 * k = 2^s so M + (raw - M) / k fits cleanly without saturating or wrapping.
 */
export function overflowRecoverOp(fmt, M, raw, lo = fmt.largestNeg, hi = fmt.largestPos) {
  const m = BigInt(M);
  if (raw >= lo && raw <= hi) {
    return { word: raw, base: fmt.base, scaleFactor: 1n, rebased: false };
  }
  const d = raw - m;
  let k = 2n;
  while (true) {
    const w = m + d / k;
    if (w >= lo && w <= hi) {
      const newBase = Object.freeze({
        name: `${fmt.base.name}^${k}`,
        scaleNum: fmt.base.scaleNum * k,
        scaleDen: fmt.base.scaleDen,
        lnBase: (fmt.base.lnBase ?? 1.0) * Number(k),
      });
      return { word: w, base: newBase, scaleFactor: k, rebased: true };
    }
    k <<= 1n;
  }
}

export function overflowRecoverAdd(fmt, M, a, b) {
  const lo = BigInt(M) === fmt.one ? fmt.smallestPos : fmt.largestNeg;
  return overflowRecoverOp(fmt, M, lineAdd(M, a, b), lo, fmt.largestPos);
}

export function overflowRecoverSub(fmt, M, a, b) {
  const lo = BigInt(M) === fmt.one ? fmt.smallestPos : fmt.largestNeg;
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

/** N01 Klein four-group of mirror involutions on a W-bit word. */
export function kleinMirror(fmt, w, flipSign, flipUnit) {
  let c = BigInt(w) & fmt.mask;
  if (flipSign) c = fmt.full - 1n - c;
  if (flipUnit) c = wlineReflect(fmt.width, fmt.one, c);
  return c;
}

/** N02 / N03 / N07 / P00J: Polar & Complex Cylinder (L_rho x S^1_theta). */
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

export function polarMul(Wr, Wt, w1, w2) {
  const mr = 1n << (BigInt(Wr) - 1n);
  const nr = 1n << BigInt(Wr);
  const nt = 1n << BigInt(Wt);
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  const rho = wlineAdd(Wr, mr, a.rho, b.rho);
  const theta = wlineAdd(Wt, 0n, a.theta, b.theta);
  return polarPack(Wr, Wt, rho, theta);
}

export function polarDiv(Wr, Wt, w1, w2) {
  const mr = 1n << (BigInt(Wr) - 1n);
  const nr = 1n << BigInt(Wr);
  const nt = 1n << BigInt(Wt);
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  const rho = wlineSub(Wr, mr, a.rho, b.rho);
  const theta = wlineSub(Wt, 0n, a.theta, b.theta);
  return polarPack(Wr, Wt, rho, theta);
}

export function polarConj(Wr, Wt, w) {
  const nt = 1n << BigInt(Wt);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, wlineReflect(Wt, 0n, a.theta));
}

export function polarRecip(Wr, Wt, w) {
  const nr = 1n << BigInt(Wr);
  const nt = 1n << BigInt(Wt);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, nr - 1n - a.rho, wlineReflect(Wt, 0n, a.theta));
}

export function polarNeg(Wr, Wt, w) {
  const nt = 1n << BigInt(Wt);
  const halfTurn = 1n << (BigInt(Wt) - 1n);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, wlineAdd(Wt, 0n, a.theta, halfTurn));
}

/**
 * Fluent Polar / Complex SBP Word (L_rho x S^1_theta):
 *   z1.mul(z2) / z1.div(z2) -> polarMul / polarDiv
 *   z1.add(z2) / z1.sub(z2) -> componentwise offset sum / diff on (rho, theta)
 *   z.neg()                 -> half-turn phase negation (multiply by -1)
 *   z.conj() / z.recip()    -> complex conjugate / reciprocal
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
  add(rhs)   { return this.mul(rhs); }
  sub(rhs)   { return this.div(rhs); }
  neg()      { return new SbpPolar(this.Wr, this.Wt, polarNeg(this.Wr, this.Wt, this.bits)); }
  conj()     { return new SbpPolar(this.Wr, this.Wt, polarConj(this.Wr, this.Wt, this.bits)); }
  recip()    { return new SbpPolar(this.Wr, this.Wt, polarRecip(this.Wr, this.Wt, this.bits)); }
  equals(o)  { return this.bits === (o.bits ?? BigInt(o)); }
  valueOf()  { return this.bits; }
}

/**
 * Mutual SBP-to-SBP format conversion (exact integer displacement rescaling across any 4..64-bit presets & bases).
 */
export function convertFormat(fromFmt, toFmt, w) {
  const cls = classify(fromFmt, w);
  if (cls === "zero") return toFmt.zero;
  if (cls === "neg_inf") return toFmt.negInf;
  if (cls === "pos_inf") return toFmt.posInf;
  if (cls === "nan") return toFmt.nan;
  const neg = cls === "finite_neg";
  const posW = neg ? sbpNeg(fromFmt, w) : (BigInt(w) & fromFmt.mask);
  const d = posW - fromFmt.one;
  const num = d * toFmt.rdx * fromFmt.base.scaleNum * toFmt.base.scaleDen;
  const den = fromFmt.rdx * fromFmt.base.scaleDen * toFmt.base.scaleNum;
  const dTo = num / den;
  const target = toFmt.one + dTo;
  let out;
  if (target < toFmt.smallestPos) out = toFmt.zero;
  else if (target > toFmt.largestPos) out = toFmt.posInf;
  else out = target;
  return neg ? sbpNeg(toFmt, out) : out;
}

/**
 * IEEE 754 binary64 (JS Number) <-> SBP conversion.
 * @param {number} [lnBase=1.0] - ln(B), default 1.0 for base e (use Math.LN2 for base 2, Math.LN10 for base 10)
 */
export function sbpToDouble(fmt, w, lnBase = 1.0) {
  const cls = classify(fmt, w);
  if (cls === "zero") return 0.0;
  if (cls === "neg_inf") return -Infinity;
  if (cls === "pos_inf") return Infinity;
  if (cls === "nan") return NaN;
  const neg = cls === "finite_neg";
  const posW = neg ? sbpNeg(fmt, w) : (BigInt(w) & fmt.mask);
  const d = Number(posW - fmt.one);
  const val = Math.exp(lnBase * (d / Number(fmt.rdx)));
  return neg ? -val : val;
}

export function doubleToSbp(fmt, x, lnBase = 1.0) {
  if (Number.isNaN(x)) return fmt.nan;
  if (x === 0) return fmt.zero;
  if (x === Infinity) return fmt.posInf;
  if (x === -Infinity) return fmt.negInf;
  const neg = x < 0;
  const d = Math.round((Math.log(Math.abs(x)) / lnBase) * Number(fmt.rdx));
  if (!Number.isFinite(d)) return neg ? fmt.negInf : fmt.posInf;
  const target = fmt.one + BigInt(d);
  let out;
  if (target < fmt.smallestPos) out = fmt.zero;
  else if (target > fmt.largestPos) out = fmt.posInf;
  else out = target;
  return neg ? sbpNeg(fmt, out) : out;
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
    // Least-absolute-remainder quotient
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
  let p = 0n;
  for (let d = 2n; d * d <= x; d++) {
    if (x % d === 0n) {
      p = d;
      while (x % d === 0n) x /= d;
      return x === 1n ? p : 1n;
    }
  }
  return x; // x is prime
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

/** N22: Exact integer Fast Walsh-Hadamard Transform (FWHT) in-place copy. */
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
