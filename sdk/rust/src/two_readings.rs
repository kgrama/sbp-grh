//! Core P00F_TwoReadings & P00J_PolarMirrorCylinder API (Rust).
//! Zero float, zero double, zero hardcoded bit widths.
//! License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).

#[inline] pub fn emod(a: i32, n: i32) -> i32 { if n <= 0 { 0 } else { let r = a % n; if r < 0 { r + n } else { r } } }
#[inline] pub fn msb(i: i32, l: i32) -> i32 { 1 << (i + l - 1) }
#[inline] pub fn one(i: i32, l: i32) -> i32 { msb(i, l) + (1 << (i + l - 2)) }
#[inline] pub fn mirror_gap(i: i32, l: i32) -> i32 { one(i, l) - msb(i, l) }

#[inline] pub fn sadd(i: i32, l: i32, a: i32, b: i32) -> i32 { a + b - msb(i, l) }
#[inline] pub fn ssub(i: i32, l: i32, a: i32, b: i32) -> i32 { a - b + msb(i, l) }
#[inline] pub fn lin_neg(i: i32, l: i32, a: i32) -> i32 { 2 * msb(i, l) - a }
#[inline] pub fn madd(i: i32, l: i32, a: i32, b: i32) -> i32 { a + b - one(i, l) }
#[inline] pub fn msub(i: i32, l: i32, a: i32, b: i32) -> i32 { a - b + one(i, l) }
#[inline] pub fn geo_rec(i: i32, l: i32, a: i32) -> i32 { 2 * one(i, l) - a }
#[inline] pub fn vadd(i: i32, l: i32, a: i32, b_eff: i32, cin: i32) -> i32 { a + b_eff - msb(i, l) + cin }
#[inline] pub fn geo_halve_k(i: i32, l: i32, a: i32, k: i32) -> i32 { let o = one(i, l); o + ((a - o) >> k) }
#[inline] pub fn geo_square_k(i: i32, l: i32, a: i32, k: i32) -> i32 { let o = one(i, l); o + ((a - o) << k) }
#[inline] pub fn sadd_hs(i: i32, l: i32, a: i32, b: i32, k: i32) -> i32 {
    geo_square_k(i, l, madd(i, l, geo_halve_k(i, l, a, k), geo_halve_k(i, l, b, k)), k)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrPt { pub rho: i32, pub theta: i32 }
#[inline] pub fn ft(wt: i32) -> i32 { 1 << wt }
#[inline] pub fn qt(wt: i32) -> i32 { 1 << (wt - 2) }
#[inline] pub fn fr(wr: i32) -> i32 { 1 << wr }
#[inline] pub fn polar_turn(wt: i32, dth: i32, p: TrPt) -> TrPt { TrPt { rho: p.rho, theta: emod(p.theta + dth, ft(wt)) } }
#[inline] pub fn polar_rot90(wt: i32, p: TrPt) -> TrPt { polar_turn(wt, qt(wt), p) }
#[inline] pub fn polar_conj(wt: i32, p: TrPt) -> TrPt { TrPt { rho: p.rho, theta: (ft(wt) - 1) - p.theta } }
#[inline] pub fn polar_neg(wt: i32, p: TrPt) -> TrPt { TrPt { rho: p.rho, theta: p.theta ^ (1 << (wt - 1)) } }
#[inline] pub fn polar_rad(wr: i32, p: TrPt) -> TrPt { TrPt { rho: (fr(wr) - 1) - p.rho, theta: p.theta } }
