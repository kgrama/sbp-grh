//! sim_cylinders.rs — All 10 Two-Reading SBP & Polar Mirror Cylinders (Rust).
//! Matches Coq/Rocq-extracted hardware_specs/sim_cylinders.ml verbatim.
//! Zero float, zero double, zero hardcoded bit widths.
//! License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).

#[inline] pub fn emod(a: i32, n: i32) -> i32 { if n <= 0 { 0 } else { let r = a % n; if r < 0 { r + n } else { r } } }
#[inline] pub fn msb(i: i32, l: i32) -> i32 { 1 << (i + l - 1) }
#[inline] pub fn one(i: i32, l: i32) -> i32 { msb(i, l) + (1 << (i + l - 2)) }
#[inline] pub fn ft(wt: i32) -> i32 { 1 << wt }
#[inline] pub fn qt(wt: i32) -> i32 { 1 << (wt - 2) }
#[inline] pub fn fr(wr: i32) -> i32 { 1 << wr }

#[inline] pub fn lin_add(i: i32, l: i32, a: i32, b: i32) -> i32 { a + b - msb(i, l) }
#[inline] pub fn lin_sub(i: i32, l: i32, a: i32, b: i32) -> i32 { a - b + msb(i, l) }
#[inline] pub fn lin_neg(i: i32, l: i32, a: i32) -> i32 { 2 * msb(i, l) - a }
#[inline] pub fn geo_mul(i: i32, l: i32, a: i32, b: i32) -> i32 { a + b - one(i, l) }
#[inline] pub fn geo_div(i: i32, l: i32, a: i32, b: i32) -> i32 { a - b + one(i, l) }
#[inline] pub fn geo_rec(i: i32, l: i32, a: i32) -> i32 { 2 * one(i, l) - a }
#[inline] pub fn vadd(i: i32, l: i32, a: i32, b_eff: i32, cin: i32) -> i32 { a + b_eff - msb(i, l) + cin }
#[inline] pub fn mirror_gap(i: i32, l: i32) -> i32 { one(i, l) - msb(i, l) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct Pt { pub rho: i32, pub theta: i32 }
#[inline] pub fn polar_turn(wt: i32, dtheta: i32, p: Pt) -> Pt { Pt { rho: p.rho, theta: emod(p.theta + dtheta, ft(wt)) } }
#[inline] pub fn polar_rot90(wt: i32, p: Pt) -> Pt { polar_turn(wt, qt(wt), p) }
#[inline] pub fn polar_conj(wt: i32, p: Pt) -> Pt { Pt { rho: p.rho, theta: (ft(wt) - 1) - p.theta } }
#[inline] pub fn polar_neg(wt: i32, p: Pt) -> Pt { Pt { rho: p.rho, theta: p.theta ^ (1 << (wt - 1)) } }
#[inline] pub fn polar_rad(wr: i32, p: Pt) -> Pt { Pt { rho: (fr(wr) - 1) - p.rho, theta: p.theta } }

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct ProtostarCyl { pub rho: i32, pub temp: i32, pub b: Pt, pub v: Pt, pub beta: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct FusionCyl { pub r: i32, pub z: i32, pub b: Pt, pub iota: Pt, pub beta: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct KineticsCyl { pub a: i32, pub b: i32, pub c: i32, pub beta: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct GrayScottCyl { pub u: i32, pub v: i32, pub beta: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct QuantumCyl { pub psi: Pt, pub pot: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct MdCyl { pub x: i32, pub y: i32, pub z: i32, pub vxy: Pt, pub vz: i32, pub pe: i32, pub beta: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct EqCyl { pub ph: i32, pub ka: i32, pub v: i32, pub beta: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct Af2Cyl { pub dist: i32, pub beta: i32, pub phi: Pt, pub psi: Pt, pub omega: Pt }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct FluidCyl { pub vel: Pt, pub p: i32, pub d: i32, pub beta: i32 }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct KerrCyl { pub r: i32, pub z: i32, pub orb: Pt, pub spin: Pt, pub beta: i32 }

#[inline] pub fn pm_step(i: i32, l: i32, wt: i32, dr: i32, dt: i32, db: i32, dv: i32, c: ProtostarCyl) -> ProtostarCyl {
    ProtostarCyl { rho: lin_add(i, l, c.rho, dr), temp: lin_add(i, l, c.temp, dt), b: polar_turn(wt, db, c.b), v: polar_turn(wt, dv, c.v), beta: c.beta }
}
#[inline] pub fn fl_step(i: i32, l: i32, wt: i32, dr: i32, dz: i32, dth: i32, c: FusionCyl) -> FusionCyl {
    FusionCyl { r: lin_add(i, l, c.r, dr), z: lin_add(i, l, c.z, dz), b: polar_turn(wt, dth, c.b), iota: polar_turn(wt, dth, c.iota), beta: c.beta }
}
#[inline] pub fn kn_step(i: i32, l: i32, r1: i32, r2: i32, r3: i32, c: KineticsCyl) -> KineticsCyl {
    KineticsCyl { a: lin_add(i, l, c.a, lin_sub(i, l, r3, r1)), b: lin_add(i, l, c.b, lin_sub(i, l, lin_sub(i, l, r1, r2), r3)), c: lin_add(i, l, c.c, r2), beta: c.beta }
}
#[inline] pub fn gs_step(i: i32, l: i32, du: i32, dv: i32, c: GrayScottCyl) -> GrayScottCyl {
    GrayScottCyl { u: lin_add(i, l, c.u, du), v: lin_add(i, l, c.v, dv), beta: c.beta }
}
#[inline] pub fn gs_react_uvv(i: i32, l: i32, c: GrayScottCyl) -> i32 {
    geo_mul(i, l, c.u, geo_mul(i, l, c.v, c.v))
}
#[inline] pub fn qm_phase_step(wt: i32, dphase: i32, c: QuantumCyl) -> QuantumCyl {
    QuantumCyl { psi: polar_turn(wt, dphase, c.psi), pot: c.pot }
}
#[inline] pub fn md_step(i: i32, l: i32, wt: i32, dx: i32, dy: i32, dz: i32, dth: i32, dvz: i32, dpe: i32, c: MdCyl) -> MdCyl {
    MdCyl { x: lin_add(i, l, c.x, dx), y: lin_add(i, l, c.y, dy), z: lin_add(i, l, c.z, dz), vxy: polar_turn(wt, dth, c.vxy), vz: lin_add(i, l, c.vz, dvz), pe: lin_add(i, l, c.pe, dpe), beta: c.beta }
}
#[inline] pub fn eq_mm_step(i: i32, l: i32, vmax: i32, s: i32, km: i32, c: EqCyl) -> EqCyl {
    let den = lin_add(i, l, km, s);
    let num = geo_mul(i, l, vmax, s);
    EqCyl { ph: c.ph, ka: c.ka, v: geo_div(i, l, num, den), beta: c.beta }
}
#[inline] pub fn af2_rotate(wt: i32, dphi: i32, dpsi: i32, dom: i32, c: Af2Cyl) -> Af2Cyl {
    Af2Cyl { dist: c.dist, beta: c.beta, phi: polar_turn(wt, dphi, c.phi), psi: polar_turn(wt, dpsi, c.psi), omega: polar_turn(wt, dom, c.omega) }
}
#[inline] pub fn ff_step(i: i32, l: i32, wt: i32, swirl: i32, dp: i32, dd: i32, c: FluidCyl) -> FluidCyl {
    FluidCyl { vel: polar_turn(wt, swirl, c.vel), p: lin_add(i, l, c.p, dp), d: lin_add(i, l, c.d, dd), beta: c.beta }
}
#[inline] pub fn kb_step(i: i32, l: i32, wt: i32, dr: i32, dz: i32, dth: i32, fd: i32, c: KerrCyl) -> KerrCyl {
    KerrCyl { r: lin_add(i, l, c.r, dr), z: lin_add(i, l, c.z, dz), orb: polar_turn(wt, dth + fd, c.orb), spin: c.spin, beta: c.beta }
}
