/**
 * Layers 2 & 3: Analytic, Arithmetic, Kuttaka, Geometry, Solvers, Tensor & Polyhedron Cylinders
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Covers axes N09-N33, P02, P00X, P03e.
 */

import {
  modEuc,
  lineAdd,
  lineSub,
  lineReflect,
  lineIntegrate,
  lineSum,
  lineAddMod,
  lineSubMod,
} from "./core_bigint.js";

// ============================================================================
// LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26, P02)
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
// LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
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
