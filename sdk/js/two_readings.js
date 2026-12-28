// two_readings.js — Core P00F_TwoReadings & P00J_PolarMirrorCylinder API (ES module).
// Zero float, zero double, zero hardcoded bit widths.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).

export const emod = (a, n) => { if (n <= 0) return 0; const r = a % n; return r < 0 ? r + n : r; };
export const msb = (I, L) => 1 << (I + L - 1);
export const one = (I, L) => msb(I, L) + (1 << (I + L - 2));
export const mirrorGap = (I, L) => one(I, L) - msb(I, L);

export const sadd = (I, L, a, b) => a + b - msb(I, L);
export const ssub = (I, L, a, b) => a - b + msb(I, L);
export const linNeg = (I, L, a) => 2 * msb(I, L) - a;
export const madd = (I, L, a, b) => a + b - one(I, L);
export const msub = (I, L, a, b) => a - b + one(I, L);
export const geoRec = (I, L, a) => 2 * one(I, L) - a;
export const vadd = (I, L, a, bEff, cin) => a + bEff - msb(I, L) + cin;
export const geoHalveK = (I, L, a, k) => { const o = one(I, L); return o + ((a - o) >> k); };
export const geoSquareK = (I, L, a, k) => { const o = one(I, L); return o + ((a - o) << k); };
export const saddHS = (I, L, a, b, k) => geoSquareK(I, L, madd(I, L, geoHalveK(I, L, a, k), geoHalveK(I, L, b, k)), k);

export const ft = (Wt) => 1 << Wt;
export const qt = (Wt) => 1 << (Wt - 2);
export const fr = (Wr) => 1 << Wr;
export const polarTurn = (Wt, dth, p) => ({ rho: p.rho, theta: emod(p.theta + dth, ft(Wt)) });
export const polarRot90 = (Wt, p) => polarTurn(Wt, qt(Wt), p);
export const polarConj = (Wt, p) => ({ rho: p.rho, theta: (ft(Wt) - 1) - p.theta });
export const polarNeg = (Wt, p) => ({ rho: p.rho, theta: p.theta ^ (1 << (Wt - 1)) });
export const polarRad = (Wr, p) => ({ rho: (fr(Wr) - 1) - p.rho, theta: p.theta });
