//! Layer 1: Gray, polar, complex symmetry group, and real-cylinder encodings (N01-N08).

use crate::format::u64_mask;
use crate::ops::{line_add, line_sub, wline_add, wline_reflect, wline_sub};

pub fn gray_encode(x: u64) -> u64 {
    x ^ (x >> 1)
}

pub fn gray_decode(mut g: u64) -> u64 {
    let mut x = g;
    while {
        g >>= 1;
        g > 0
    } {
        x ^= g;
    }
    x
}

pub fn gray_line_add(m: u64, ga: u64, gb: u64) -> u64 {
    gray_encode(line_add(m as i128, gray_decode(ga) as i128, gray_decode(gb) as i128) as u64)
}

pub fn gray_line_sub(m: u64, ga: u64, gb: u64) -> u64 {
    gray_encode(line_sub(m as i128, gray_decode(ga) as i128, gray_decode(gb) as i128) as u64)
}

pub fn polar_pack(wr: u8, wt: u8, rho: u64, theta: u64) -> u64 {
    ((rho & u64_mask(wr)) << wt) | (theta & u64_mask(wt))
}

pub fn polar_unpack(wr: u8, wt: u8, w: u64) -> (u64, u64) {
    ((w >> wt) & u64_mask(wr), w & u64_mask(wt))
}

pub fn polar_mul(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(
        wr,
        wt,
        wline_add(wr, 1u64 << (wr - 1), r1, r2),
        wline_add(wt, 0, t1, t2),
    )
}

pub fn polar_div(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(
        wr,
        wt,
        wline_sub(wr, 1u64 << (wr - 1), r1, r2),
        wline_sub(wt, 0, t1, t2),
    )
}

pub fn polar_add(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(wr, wt, wline_add(wr, 0, r1, r2), wline_add(wt, 0, t1, t2))
}

pub fn polar_sub(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(wr, wt, wline_sub(wr, 0, r1, r2), wline_sub(wt, 0, t1, t2))
}

pub fn polar_conj(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, r, wline_reflect(wt, 0, t))
}

pub fn polar_recip(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    let mr = 1u64 << (wr - 1);
    polar_pack(wr, wt, wline_reflect(wr, mr, r), wline_reflect(wt, 0, t))
}

pub fn polar_neg(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, r, t ^ (1u64 << (wt - 1)))
}

pub fn polar_rot90(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, r, wline_add(wt, 0, t, 1u64 << (wt - 2)))
}

/// N07 / P00J 0-carry single-word bitwise complex symmetry group (Z2)^3.
pub fn cx_recip(wr: u8, wt: u8, w: u64) -> u64 {
    let m = u64_mask(wr + wt);
    (w & m) ^ m
}
pub fn cx_conj(wr: u8, wt: u8, w: u64) -> u64 {
    (w & u64_mask(wr + wt)) ^ u64_mask(wt)
}
pub fn cx_rad(wr: u8, wt: u8, w: u64) -> u64 {
    (w & u64_mask(wr + wt)) ^ (u64_mask(wr) << wt)
}
pub fn cx_neg(wr: u8, wt: u8, w: u64) -> u64 {
    (w & u64_mask(wr + wt)) ^ (1u64 << (wt - 1))
}
pub fn cx_imag(wr: u8, wt: u8, w: u64) -> u64 {
    (w & u64_mask(wr + wt)) ^ u64_mask(wt - 1)
}
pub fn cx_rot90(wr: u8, wt: u8, w: u64) -> u64 {
    polar_rot90(wr, wt, w)
}

/// Packed polar SBP word `(rho, theta)` supporting operator-overloaded arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SbpPolar {
    pub wr: u8,
    pub wt: u8,
    pub bits: u64,
}

impl SbpPolar {
    pub fn from(wr: u8, wt: u8, rho: u64, theta: u64) -> Self {
        Self {
            wr,
            wt,
            bits: polar_pack(wr, wt, rho, theta),
        }
    }
    pub fn unpack(&self) -> (u64, u64) {
        polar_unpack(self.wr, self.wt, self.bits)
    }
    pub fn recip(&self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_recip(self.wr, self.wt, self.bits),
        }
    }
    pub fn rot90(&self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_rot90(self.wr, self.wt, self.bits),
        }
    }
}

impl core::ops::Mul for SbpPolar {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_mul(self.wr, self.wt, self.bits, rhs.bits),
        }
    }
}

impl core::ops::Div for SbpPolar {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_div(self.wr, self.wt, self.bits, rhs.bits),
        }
    }
}

impl core::ops::Add for SbpPolar {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_add(self.wr, self.wt, self.bits, rhs.bits),
        }
    }
}

impl core::ops::Sub for SbpPolar {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_sub(self.wr, self.wt, self.bits, rhs.bits),
        }
    }
}

impl core::ops::Neg for SbpPolar {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_neg(self.wr, self.wt, self.bits),
        }
    }
}

impl core::ops::Not for SbpPolar {
    type Output = Self;
    fn not(self) -> Self {
        Self {
            wr: self.wr,
            wt: self.wt,
            bits: polar_conj(self.wr, self.wt, self.bits),
        }
    }
}

pub fn rcyl_pack(wr: u8, wt: u8, wb: u8, rho: u64, theta: u64, beta: u64) -> u64 {
    ((((rho & u64_mask(wr)) << wt) | (theta & u64_mask(wt))) << wb) | (beta & u64_mask(wb))
}

pub fn rcyl_unpack(wr: u8, wt: u8, wb: u8, q: u64) -> (u64, u64, u64) {
    (
        (q >> (wt + wb)) & u64_mask(wr),
        (q >> wb) & u64_mask(wt),
        q & u64_mask(wb),
    )
}

pub fn sentinel2_neg(s: u8) -> u8 {
    let v = s & 3;
    if v == 0 || v == 3 {
        v
    } else {
        3 - v
    }
}
