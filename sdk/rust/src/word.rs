//! Operator-overloaded `SbpWord` wrapper with automatic format alignment and rebase propagation.

use crate::format::{abs_u128, convert_format, convert_offset_format, Format};
use crate::ops::{log_offset_add, log_offset_sub, unit_div, unit_mul, unit_recip};
use crate::polar_complex::gray_encode;

fn same_format_scale(f1: &Format, f2: &Format) -> bool {
    f1.width == f2.width
        && f1.idx_bits == f2.idx_bits
        && f1.base.scale_num * f2.base.scale_den == f2.base.scale_num * f1.base.scale_den
}

fn choose_wider_format(f1: &Format, f2: &Format) -> Format {
    if f1.width != f2.width {
        return if f1.width > f2.width { *f1 } else { *f2 };
    }
    let s1 = abs_u128(f1.base.scale_num) * abs_u128(f2.base.scale_den) * (f1.quarter as u128);
    let s2 = abs_u128(f2.base.scale_num) * abs_u128(f1.base.scale_den) * (f2.quarter as u128);
    if s1 >= s2 {
        *f1
    } else {
        *f2
    }
}

/// Operator-overloaded SBP word value type carrying its active `(fmt, bits)` across auto-rebases:
/// - `a + b` / `a - b`: P00F virtual sign-mirror offset sum / difference (auto-rebasing)
/// - `a * b` / `a / b`: P00F geometric 1.0-mirror product / quotient (auto-rebasing)
/// - `-a`: sentinel-safe sign-mirror negation (`sbp_neg`)
/// - `!a`: geometric unit-offset reciprocal (auto-rebasing)
#[derive(Debug, Clone, Copy)]
pub struct SbpWord {
    pub fmt: Format,
    pub bits: u64,
}

impl SbpWord {
    fn align_with(self, rhs: Self, convert: fn(&Format, &Format, u64) -> u64) -> (Format, u64, u64) {
        if same_format_scale(&self.fmt, &rhs.fmt) {
            return (self.fmt, self.bits, rhs.bits);
        }
        let cf = choose_wider_format(&self.fmt, &rhs.fmt);
        let a = if same_format_scale(&self.fmt, &cf) {
            self.bits
        } else {
            convert(&self.fmt, &cf, self.bits)
        };
        let b = if same_format_scale(&rhs.fmt, &cf) {
            rhs.bits
        } else {
            convert(&rhs.fmt, &cf, rhs.bits)
        };
        (cf, a, b)
    }

    fn align_geo(self, rhs: Self) -> (Format, u64, u64) {
        self.align_with(rhs, convert_format)
    }

    fn align_off(self, rhs: Self) -> (Format, u64, u64) {
        self.align_with(rhs, convert_offset_format)
    }

    pub fn recip(self) -> Self {
        !self
    }

    pub fn gray(self) -> Self {
        Self {
            fmt: self.fmt,
            bits: gray_encode(self.bits),
        }
    }

    /// Geometric-domain equality (aligns via `convert_format` around `1.0`).
    pub fn equals_geo(self, other: Self) -> bool {
        let (_, a, b) = self.align_geo(other);
        a == b
    }

    /// Virtual sign-mirror offset equality (aligns via `convert_offset_format` around `MSB`).
    pub fn equals_offset(self, other: Self) -> bool {
        let (_, a, b) = self.align_off(other);
        a == b
    }
}

/// Geometric-domain equality (delegates to `SbpWord::equals_geo`; use `equals_offset` for offset domain).
impl PartialEq for SbpWord {
    fn eq(&self, other: &Self) -> bool {
        self.equals_geo(*other)
    }
}

impl core::ops::Add for SbpWord {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_off(rhs);
        let r = log_offset_add(&cf, a, b);
        Self {
            fmt: r.fmt,
            bits: r.word,
        }
    }
}

impl core::ops::Sub for SbpWord {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_off(rhs);
        let r = log_offset_sub(&cf, a, b);
        Self {
            fmt: r.fmt,
            bits: r.word,
        }
    }
}

impl core::ops::Mul for SbpWord {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_geo(rhs);
        let r = unit_mul(&cf, a, b);
        Self {
            fmt: r.fmt,
            bits: r.word,
        }
    }
}

impl core::ops::Div for SbpWord {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_geo(rhs);
        let r = unit_div(&cf, a, b);
        Self {
            fmt: r.fmt,
            bits: r.word,
        }
    }
}

impl core::ops::Neg for SbpWord {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            fmt: self.fmt,
            bits: self.fmt.sbp_neg(self.bits),
        }
    }
}

impl core::ops::Not for SbpWord {
    type Output = Self;
    fn not(self) -> Self {
        let r = unit_recip(&self.fmt, self.bits);
        Self {
            fmt: r.fmt,
            bits: r.word,
        }
    }
}
