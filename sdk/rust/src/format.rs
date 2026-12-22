//! SBP format definitions, rational base scaling, and format-to-format conversions.

use crate::ops::{
    klein_mirror, log_offset_add, log_offset_add_sat, log_offset_sub, log_offset_sub_sat,
    unit_div, unit_div_sat, unit_mul, unit_mul_sat, unit_recip, unit_recip_sat,
};
use crate::word::SbpWord;

/// Supported SBP bit-width presets (4-bit through 64-bit).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Preset {
    Sbp4,
    Sbp6,
    Sbp8,
    Sbp16,
    Sbp32,
    Sbp48,
    Sbp64,
}

impl Preset {
    pub const ALL: [Self; 7] = [
        Self::Sbp4,
        Self::Sbp6,
        Self::Sbp8,
        Self::Sbp16,
        Self::Sbp32,
        Self::Sbp48,
        Self::Sbp64,
    ];

    pub fn from_name(s: &str) -> Option<Self> {
        match s {
            "SBP4" => Some(Self::Sbp4),
            "SBP6" => Some(Self::Sbp6),
            "SBP8" => Some(Self::Sbp8),
            "SBP16" => Some(Self::Sbp16),
            "SBP32" => Some(Self::Sbp32),
            "SBP48" => Some(Self::Sbp48),
            "SBP64" => Some(Self::Sbp64),
            _ => None,
        }
    }
}

/// Classification of an encoded SBP word into sentinel and finite signed regions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordClass {
    Zero,
    NegInf,
    FiniteNeg,
    FinitePos,
    PosInf,
    NaN,
}

/// Polarity of the format base relative to standard increasing log direction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RailPolarity {
    Standard,
    Inverted,
}

impl RailPolarity {
    pub(crate) fn from_ln_base(ln_base: f64) -> Self {
        if ln_base < 0.0 {
            Self::Inverted
        } else {
            Self::Standard
        }
    }

    pub(crate) fn from_scale_num(scale_num: i128) -> Self {
        if scale_num < 0 {
            Self::Inverted
        } else {
            Self::Standard
        }
    }
}

/// Logarithmic base specification with exact rational scale and float `ln(base)`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Base {
    pub name: &'static str,
    pub scale_num: i128,
    pub scale_den: i128,
    pub ln_base: f64,
}

impl Base {
    pub const E: Self = Self { name: "e", scale_num: 1, scale_den: 1, ln_base: 1.0 };
    pub const TWO: Self = Self { name: "2", scale_num: 693147180559945, scale_den: 1_000_000_000_000_000, ln_base: core::f64::consts::LN_2 };
    pub const TEN: Self = Self { name: "10", scale_num: 2302585092994046, scale_den: 1_000_000_000_000_000, ln_base: core::f64::consts::LN_10 };
    pub const PI: Self = Self { name: "pi", scale_num: 1144729885849400, scale_den: 1_000_000_000_000_000, ln_base: 1.1447298858494002 };
    pub const PHI: Self = Self { name: "phi", scale_num: 481211825059603, scale_den: 1_000_000_000_000_000, ln_base: 0.48121182505960347 };
    pub const SQRT2: Self = Self { name: "sqrt2", scale_num: 346573590279973, scale_den: 1_000_000_000_000_000, ln_base: core::f64::consts::LN_2 * 0.5 };
    pub const SILVER: Self = Self { name: "silver", scale_num: 881373587019543, scale_den: 1_000_000_000_000_000, ln_base: 0.881373587019543 };
    pub const PLASTIC: Self = Self { name: "plastic", scale_num: 281199574322962, scale_den: 1_000_000_000_000_000, ln_base: 0.28119957432296185 };
    pub const TRIBONACCI: Self = Self { name: "tribonacci", scale_num: 609377863435976, scale_den: 1_000_000_000_000_000, ln_base: 0.6093778634359762 };
    pub const LIGHT_MS: Self = Self { name: "light_ms", scale_num: 1261084567063196, scale_den: 100_000_000_000_000, ln_base: 12.610845670631964 };
    pub const AVOGADRO: Self = Self { name: "avogadro", scale_num: 5475479100511505, scale_den: 100_000_000_000_000, ln_base: 54.75479100511505 };
    pub const INV_ALPHA: Self = Self { name: "inv_alpha", scale_num: 4920243658572688, scale_den: 1_000_000_000_000_000, ln_base: 4.920243658572688 };
    pub const ALPHA: Self = Self { name: "alpha", scale_num: -4920243658572688, scale_den: 1_000_000_000_000_000, ln_base: -4.920243658572688 };

    pub const ALL: [Self; 13] = [
        Self::E,
        Self::TWO,
        Self::TEN,
        Self::PI,
        Self::PHI,
        Self::SQRT2,
        Self::SILVER,
        Self::PLASTIC,
        Self::TRIBONACCI,
        Self::LIGHT_MS,
        Self::AVOGADRO,
        Self::INV_ALPHA,
        Self::ALPHA,
    ];
}

impl Default for Base {
    fn default() -> Self {
        Self::E
    }
}

#[inline]
pub(crate) fn u64_mask(bits: u8) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

#[inline]
pub(crate) fn abs_u128(x: i128) -> u128 {
    x.unsigned_abs()
}

pub(crate) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

pub(crate) fn ceil_div_u128(num: u128, den: u128) -> u64 {
    if num == 0 {
        0
    } else {
        ((num + den - 1) / den) as u64
    }
}

fn intern_scaled_name(base_name: &str, k: u64) -> &'static str {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    static INTERNED: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let candidate = format!("{base_name}^{k}");
    let cache = INTERNED.get_or_init(|| Mutex::new(HashSet::new()));
    let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(&existing) = guard.get(candidate.as_str()) {
        return existing;
    }
    let leaked: &'static str = Box::leak(candidate.into_boxed_str());
    guard.insert(leaked);
    leaked
}

/// Normalize a `Base` by reducing its rational scale fraction and ensuring positive denominator.
/// On `scale_den == 0`, canonically falls back to `Base::E` (`"e"`, `1/1`, `ln_base = 1.0`).
pub fn normalize_base(mut b: Base) -> Base {
    if b.scale_den == 0 {
        return Base::E;
    }
    if b.scale_den < 0 {
        b.scale_num = -b.scale_num;
        b.scale_den = -b.scale_den;
    }
    let g = gcd_u128(abs_u128(b.scale_num), abs_u128(b.scale_den));
    if g > 1 {
        let neg = b.scale_num < 0;
        let an = abs_u128(b.scale_num) / g;
        let ad = abs_u128(b.scale_den) / g;
        b.scale_num = if neg { -(an as i128) } else { an as i128 };
        b.scale_den = ad as i128;
    }
    if b.ln_base == 0.0 && b.scale_num != 0 {
        b.ln_base = (b.scale_num as f64) / (b.scale_den as f64);
    }
    b
}

/// Scale a `Base` by an integer factor `k` (equivalent to raising the base to power `k`)
/// and emit `<name>^<k>` when `k > 1`.
pub fn scale_base(base: Base, k: u64) -> Base {
    let mut b = normalize_base(base);
    if k <= 1 {
        return b;
    }
    let g = gcd_u128(k as u128, abs_u128(b.scale_den));
    let km = (k as u128) / g;
    b.scale_den = (abs_u128(b.scale_den) / g) as i128;
    b.scale_num = b.scale_num.saturating_mul(km as i128);
    b.ln_base *= k as f64;
    b.name = intern_scaled_name(b.name, k);
    normalize_base(b)
}

/// Exact Rocq `Z.div` floor division (toward -infinity), used by P06/P88 rebase ladders.
pub fn floor_div(mut num: i128, mut den: i128) -> i128 {
    assert!(den != 0, "division by zero");
    if den < 0 {
        num = -num;
        den = -den;
    }
    if num >= 0 {
        num / den
    } else {
        let an = abs_u128(num);
        let ad = den as u128;
        -(((an + ad - 1) / ad) as i128)
    }
}

/// Symmetric round-half-away-from-zero rational rounding (preserves `op(1/x) == 1/op(x)`).
pub fn round_half_away(mut num: i128, mut den: i128) -> i128 {
    assert!(den != 0, "division by zero");
    if den < 0 {
        num = -num;
        den = -den;
    }
    let neg = num < 0;
    let an = abs_u128(num);
    let ad = den as u128;
    let mut q = an / ad;
    let r = an % ad;
    if r >= ad - r {
        q += 1;
    }
    if neg {
        -(q as i128)
    } else {
        q as i128
    }
}

pub(crate) fn u256_mul_div_round(mut a: u128, mut b: u128, mut den: u128) -> Option<u128> {
    let g1 = gcd_u128(a, den);
    a /= g1;
    den /= g1;
    let g2 = gcd_u128(b, den);
    b /= g2;
    den /= g2;

    let (a0, a1) = (a as u64 as u128, a >> 64);
    let (b0, b1) = (b as u64 as u128, b >> 64);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    let lo = (p00 & 0xFFFF_FFFF_FFFF_FFFF) | (mid << 64);

    if hi == 0 {
        let mut q = lo / den;
        let r = lo % den;
        if r >= den - r {
            q = q.checked_add(1)?;
        }
        return Some(q);
    }
    if hi >= den {
        return None;
    }
    let mut q = 0u128;
    let mut rem = hi;
    for bit in (0..128).rev() {
        let top = (rem >> 127) != 0;
        rem = (rem << 1) | ((lo >> bit) & 1);
        if top || rem >= den {
            rem = rem.wrapping_sub(den);
            q |= 1u128 << bit;
        }
    }
    if rem >= den - rem {
        q = q.checked_add(1)?;
    }
    Some(q)
}

/// Complete SBP format descriptor including layout masks, sentinels, and unit mirrors.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Format {
    pub preset: Preset,
    pub name: &'static str,
    pub width: u8,
    pub idx_bits: u8,
    pub lin_bits: u8,
    pub rdx: u64,
    pub half: u64,
    pub quarter: u64,
    pub mask: u64,
    pub msb: u64,
    pub zero: u64,
    pub neg_inf: u64,
    pub largest_neg: u64,
    pub smallest_neg: u64,
    pub smallest_pos: u64,
    pub largest_pos: u64,
    pub pos_inf: u64,
    pub nan: u64,
    pub one: u64,
    pub neg_one: u64,
    pub base: Base,
}

/// Output of an SBP operation that may auto-rebase its format scale factor on overflow.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OpResult {
    pub fmt: Format,
    pub base: Base,
    pub word: u64,
    pub scale_factor: u64,
    pub rebased: bool,
}

pub type RecoverResult = OpResult;

impl OpResult {
    pub(crate) fn new(fmt: Format, word: u64, scale_factor: u64) -> Self {
        Self {
            fmt,
            base: fmt.base,
            word: word & fmt.mask,
            scale_factor,
            rebased: scale_factor > 1,
        }
    }
}

impl Format {
    pub fn new(preset: Preset, base: Base) -> Self {
        let (name, width, idx_bits, lin_bits) = match preset {
            Preset::Sbp4 => ("SBP4", 4u8, 2u8, 2u8),
            Preset::Sbp6 => ("SBP6", 6u8, 2u8, 4u8),
            Preset::Sbp8 => ("SBP8", 8u8, 3u8, 5u8),
            Preset::Sbp16 => ("SBP16", 16u8, 5u8, 11u8),
            Preset::Sbp32 => ("SBP32", 32u8, 9u8, 23u8),
            Preset::Sbp48 => ("SBP48", 48u8, 12u8, 36u8),
            Preset::Sbp64 => ("SBP64", 64u8, 16u8, 48u8),
        };
        let rdx = 1u64 << lin_bits;
        let half = 1u64 << (idx_bits - 1);
        let quarter = 1u64 << (idx_bits - 2);
        let mask = u64_mask(width);
        let msb = 1u64 << (width - 1);
        let one = (half + quarter) * rdx;
        let neg_one = mask - one;
        let base = normalize_base(base);
        Self {
            preset,
            name,
            width,
            idx_bits,
            lin_bits,
            rdx,
            half,
            quarter,
            mask,
            msb,
            zero: 0,
            neg_inf: 1,
            largest_neg: 2,
            smallest_neg: msb - 1,
            smallest_pos: msb,
            largest_pos: mask - 2,
            pos_inf: mask - 1,
            nan: mask,
            one,
            neg_one,
            base,
        }
    }

    pub fn scaled(&self, k: u64) -> Self {
        if k <= 1 {
            *self
        } else {
            Self::new(self.preset, scale_base(self.base, k))
        }
    }

    pub fn pack_word(&self, idx: u64, lin: u64) -> u64 {
        ((idx << self.lin_bits) | (lin & (self.rdx - 1))) & self.mask
    }

    pub fn word_idx(&self, w: u64) -> u64 {
        (w & self.mask) >> self.lin_bits
    }

    pub fn word_lin(&self, w: u64) -> u64 {
        w & (self.rdx - 1)
    }

    pub fn classify(&self, w: u64) -> WordClass {
        let c = w & self.mask;
        if c == self.zero {
            WordClass::Zero
        } else if c == self.neg_inf {
            WordClass::NegInf
        } else if c == self.pos_inf {
            WordClass::PosInf
        } else if c == self.nan {
            WordClass::NaN
        } else if c >= self.msb {
            WordClass::FinitePos
        } else {
            WordClass::FiniteNeg
        }
    }

    pub fn is_sentinel(&self, w: u64) -> bool {
        matches!(
            self.classify(w),
            WordClass::Zero | WordClass::NegInf | WordClass::PosInf | WordClass::NaN
        )
    }

    pub fn sign_by_position(&self, w: u64) -> bool {
        (w & self.mask) >= self.msb
    }

    pub fn sbp_neg(&self, w: u64) -> u64 {
        let c = w & self.mask;
        if c == self.zero || c == self.nan {
            c
        } else {
            self.mask - c
        }
    }

    /// Signed, sentinel-aware geometric ops (mirror = `one`) with automatic overflow-recovery rebase.
    pub fn unit_mul(&self, a: u64, b: u64) -> OpResult {
        unit_mul(self, a, b)
    }
    pub fn unit_div(&self, a: u64, b: u64) -> OpResult {
        unit_div(self, a, b)
    }
    pub fn unit_recip(&self, a: u64) -> OpResult {
        unit_recip(self, a)
    }
    pub fn unit_mul_sat(&self, a: u64, b: u64) -> u64 {
        unit_mul_sat(self, a, b)
    }
    pub fn unit_div_sat(&self, a: u64, b: u64) -> u64 {
        unit_div_sat(self, a, b)
    }
    pub fn unit_recip_sat(&self, a: u64) -> u64 {
        unit_recip_sat(self, a)
    }

    /// P00F virtual sign-mirror offset sum/diff (`vadd` across `mp_pos=msb, mp_neg=msb-1`) with auto-rebase.
    pub fn log_offset_add(&self, a: u64, b: u64) -> OpResult {
        log_offset_add(self, a, b)
    }
    pub fn log_offset_sub(&self, a: u64, b: u64) -> OpResult {
        log_offset_sub(self, a, b)
    }
    pub fn log_offset_add_sat(&self, a: u64, b: u64) -> u64 {
        log_offset_add_sat(self, a, b)
    }
    pub fn log_offset_sub_sat(&self, a: u64, b: u64) -> u64 {
        log_offset_sub_sat(self, a, b)
    }
    pub fn log_offset_neg(&self, a: u64) -> u64 {
        self.sbp_neg(a)
    }

    /// N01 commuting (Z2 x Z2) Klein four-group of bitwise NOT involutions.
    pub fn klein_mirror(&self, w: u64, flip_sign: bool, flip_unit: bool) -> u64 {
        klein_mirror(self, w, flip_sign, flip_unit)
    }

    pub fn word(&self, bits: u64) -> SbpWord {
        SbpWord {
            fmt: *self,
            bits: bits & self.mask,
        }
    }
}

pub(crate) fn clamp_pos_rail_with_polarity(
    fmt: &Format,
    target: i128,
    res_neg: bool,
    polarity: RailPolarity,
) -> u64 {
    let inverted = matches!(polarity, RailPolarity::Inverted);
    let pos_out = if target < fmt.smallest_pos as i128 {
        if inverted {
            fmt.pos_inf
        } else {
            fmt.zero
        }
    } else if target > fmt.largest_pos as i128 {
        if inverted {
            fmt.zero
        } else {
            fmt.pos_inf
        }
    } else {
        target as u64
    };
    if res_neg {
        fmt.sbp_neg(pos_out)
    } else {
        pos_out
    }
}

pub(crate) fn clamp_pos_rail(fmt: &Format, target: i128, res_neg: bool) -> u64 {
    clamp_pos_rail_with_polarity(
        fmt,
        target,
        res_neg,
        RailPolarity::from_scale_num(fmt.base.scale_num),
    )
}

fn map_sentinel(cls: WordClass, to: &Format) -> Option<u64> {
    match cls {
        WordClass::Zero => Some(to.zero),
        WordClass::NegInf => Some(to.neg_inf),
        WordClass::PosInf => Some(to.pos_inf),
        WordClass::NaN => Some(to.nan),
        _ => None,
    }
}

fn scale_disp_mag(from: &Format, to: &Format, d_mag: u128) -> Option<u128> {
    let mn = from.lin_bits.min(to.lin_bits);
    let r_to = 1u128 << (to.lin_bits - mn);
    let r_from = 1u128 << (from.lin_bits - mn);
    let s_num = abs_u128(from.base.scale_num) * abs_u128(to.base.scale_den);
    let s_den = abs_u128(from.base.scale_den) * abs_u128(to.base.scale_num);
    u256_mul_div_round(d_mag * r_to, s_num, r_from * s_den)
}

/// Convert a unit-mirror geometric word between arbitrary SBP formats and bases.
pub fn convert_format(from: &Format, to: &Format, w: u64) -> u64 {
    let cls = from.classify(w);
    if let Some(sent) = map_sentinel(cls, to) {
        return sent;
    }
    let neg = cls == WordClass::FiniteNeg;
    let pos_w = if neg { from.sbp_neg(w) } else { w & from.mask };
    let d = (pos_w as i128) - (from.one as i128);
    let flip_d = (from.base.scale_num < 0) != (to.base.scale_num < 0);
    let d_neg = (d < 0) != flip_d;
    let target = match scale_disp_mag(from, to, abs_u128(d)) {
        Some(mag) if mag <= (1u128 << 120) => {
            let d_to = if d == 0 {
                0
            } else if d_neg {
                -(mag as i128)
            } else {
                mag as i128
            };
            (to.one as i128) + d_to
        }
        _ => {
            if d_neg {
                -(1i128 << 120)
            } else {
                1i128 << 120
            }
        }
    };
    clamp_pos_rail(to, target, neg)
}

/// Convert a sign-mirror offset word between arbitrary SBP formats and bases.
pub fn convert_offset_format(from: &Format, to: &Format, w: u64) -> u64 {
    let cls = from.classify(w);
    if let Some(sent) = map_sentinel(cls, to) {
        return sent;
    }
    let mut neg = cls == WordClass::FiniteNeg;
    let c = w & from.mask;
    let d = if neg { (from.msb - 1) - c } else { c - from.msb };
    if (from.base.scale_num < 0) != (to.base.scale_num < 0) {
        neg = !neg;
    }
    let max_d = (to.largest_pos - to.msb) as u128;
    match scale_disp_mag(from, to, d as u128) {
        Some(d_to) if d_to <= max_d => {
            if neg {
                (to.msb - 1) - (d_to as u64)
            } else {
                to.msb + (d_to as u64)
            }
        }
        _ => {
            if neg {
                to.neg_inf
            } else {
                to.pos_inf
            }
        }
    }
}
