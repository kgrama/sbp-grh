// sim_cylinders.js — All 10 Two-Reading SBP & Polar Mirror Cylinders (ES module).
// Matches Coq/Rocq-extracted hardware_specs/sim_cylinders.ml verbatim.
// Zero float, zero double, zero hardcoded bit widths.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).

export const emod = (a, n) => { if (n <= 0) return 0; const r = a % n; return r < 0 ? r + n : r; };
export const msb = (i, l) => 1 << (i + l - 1);
export const one = (i, l) => msb(i, l) + (1 << (i + l - 2));
export const ft = (wt) => 1 << wt;
export const qt = (wt) => 1 << (wt - 2);
export const fr = (wr) => 1 << wr;

export const linAdd = (i, l, a, b) => a + b - msb(i, l);
export const linSub = (i, l, a, b) => a - b + msb(i, l);
export const linNeg = (i, l, a) => 2 * msb(i, l) - a;
export const geoMul = (i, l, a, b) => a + b - one(i, l);
export const geoDiv = (i, l, a, b) => a - b + one(i, l);
export const geoRec = (i, l, a) => 2 * one(i, l) - a;
export const vadd = (i, l, a, bEff, cin) => a + bEff - msb(i, l) + cin;
export const mirrorGap = (i, l) => one(i, l) - msb(i, l);

export const polarTurn = (wt, dtheta, p) => ({ rho: p.rho, theta: emod(p.theta + dtheta, ft(wt)) });
export const polarRot90 = (wt, p) => polarTurn(wt, qt(wt), p);
export const polarConj = (wt, p) => ({ rho: p.rho, theta: (ft(wt) - 1) - p.theta });
export const polarNeg = (wt, p) => ({ rho: p.rho, theta: p.theta ^ (1 << (wt - 1)) });
export const polarRad = (wr, p) => ({ rho: (fr(wr) - 1) - p.rho, theta: p.theta });

export const pmStep = (i, l, wt, dr, dt, db, dv, c) => ({
  rho: linAdd(i, l, c.rho, dr), temp: linAdd(i, l, c.temp, dt),
  b: polarTurn(wt, db, c.b), v: polarTurn(wt, dv, c.v), beta: c.beta,
});
export const flStep = (i, l, wt, dr, dz, dth, c) => ({
  r: linAdd(i, l, c.r, dr), z: linAdd(i, l, c.z, dz),
  b: polarTurn(wt, dth, c.b), iota: polarTurn(wt, dth, c.iota), beta: c.beta,
});
export const knStep = (i, l, r1, r2, r3, c) => ({
  a: linAdd(i, l, c.a, linSub(i, l, r3, r1)),
  b: linAdd(i, l, c.b, linSub(i, l, linSub(i, l, r1, r2), r3)),
  c: linAdd(i, l, c.c, r2), beta: c.beta,
});
export const gsStep = (i, l, du, dv, c) => ({
  u: linAdd(i, l, c.u, du), v: linAdd(i, l, c.v, dv), beta: c.beta,
});
export const gsReactUvv = (i, l, c) => geoMul(i, l, c.u, geoMul(i, l, c.v, c.v));
export const qmPhaseStep = (wt, dphase, c) => ({ psi: polarTurn(wt, dphase, c.psi), pot: c.pot });
export const mdStep = (i, l, wt, dx, dy, dz, dth, dvz, dpe, c) => ({
  x: linAdd(i, l, c.x, dx), y: linAdd(i, l, c.y, dy), z: linAdd(i, l, c.z, dz),
  vxy: polarTurn(wt, dth, c.vxy), vz: linAdd(i, l, c.vz, dvz), pe: linAdd(i, l, c.pe, dpe), beta: c.beta,
});
export const eqMmStep = (i, l, vmax, s, km, c) => {
  const den = linAdd(i, l, km, s);
  const num = geoMul(i, l, vmax, s);
  return { ph: c.ph, ka: c.ka, v: geoDiv(i, l, num, den), beta: c.beta };
};
export const af2Rotate = (wt, dphi, dpsi, dom, c) => ({
  dist: c.dist, beta: c.beta,
  phi: polarTurn(wt, dphi, c.phi), psi: polarTurn(wt, dpsi, c.psi), omega: polarTurn(wt, dom, c.omega),
});
export const ffStep = (i, l, wt, swirl, dp, dd, c) => ({
  vel: polarTurn(wt, swirl, c.vel), p: linAdd(i, l, c.p, dp), d: linAdd(i, l, c.d, dd), beta: c.beta,
});
export const kbStep = (i, l, wt, dr, dz, dth, fd, c) => ({
  r: linAdd(i, l, c.r, dr), z: linAdd(i, l, c.z, dz),
  orb: polarTurn(wt, dth + fd, c.orb), spin: c.spin, beta: c.beta,
});
