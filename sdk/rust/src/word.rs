//! Operator-overloaded compact 16-byte `SbpWord` wrapper with a lock-free-read format registry,
//! automatic format alignment, and rebase propagation.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

use crate::format::{abs_u128, convert_format, convert_offset_format, Base, Format, Preset};
use crate::ops::{log_offset_add, log_offset_sub, unit_div, unit_mul, unit_recip};
use crate::polar_complex::gray_encode;

const FMT_REG_CAP: usize = 1024;
const BUILTIN_PRESETS: [Preset; 7] = [
    Preset::Sbp4,
    Preset::Sbp6,
    Preset::Sbp8,
    Preset::Sbp16,
    Preset::Sbp32,
    Preset::Sbp48,
    Preset::Sbp64,
];

static FMT_REG: [OnceLock<Format>; FMT_REG_CAP] = [const { OnceLock::new() }; FMT_REG_CAP];
static FMT_COUNT: AtomicUsize = AtomicUsize::new(0);
static FMT_LOCK: Mutex<()> = Mutex::new(());

fn preset_slot(p: Preset) -> usize {
    match p {
        Preset::Sbp4 => 0,
        Preset::Sbp6 => 1,
        Preset::Sbp8 => 2,
        Preset::Sbp16 => 3,
        Preset::Sbp32 => 4,
        Preset::Sbp48 => 5,
        Preset::Sbp64 => 6,
    }
}

fn ensure_builtins() {
    if FMT_COUNT.load(Ordering::Acquire) >= BUILTIN_PRESETS.len() {
        return;
    }
    let _guard = FMT_LOCK.lock().unwrap();
    if FMT_COUNT.load(Ordering::Relaxed) < BUILTIN_PRESETS.len() {
        for (i, &p) in BUILTIN_PRESETS.iter().enumerate() {
            let _ = FMT_REG[i].set(Format::new(p, Base::E));
        }
        FMT_COUNT.store(BUILTIN_PRESETS.len(), Ordering::Release);
    }
}

pub(crate) fn same_format_scale(f1: &Format, f2: &Format) -> bool {
    f1.width == f2.width
        && f1.idx_bits == f2.idx_bits
        && f1.base.scale_num * f2.base.scale_den == f2.base.scale_num * f1.base.scale_den
}

fn choose_wider_format_id(id1: u16, id2: u16) -> u16 {
    let f1 = fmt_get(id1);
    let f2 = fmt_get(id2);
    if f1.width != f2.width {
        return if f1.width > f2.width { id1 } else { id2 };
    }
    let s1 = abs_u128(f1.base.scale_num) * abs_u128(f2.base.scale_den) * (f1.quarter as u128);
    let s2 = abs_u128(f2.base.scale_num) * abs_u128(f1.base.scale_den) * (f2.quarter as u128);
    if s1 >= s2 { id1 } else { id2 }
}

/// Intern a `Format` into the global format/preset registry and return its compact `u16` id.
/// Slots `0..7` are pre-assigned to base-`e` `Sbp4..Sbp64` for O(1) lookup.
pub fn fmt_intern(fmt: &Format) -> u16 {
    ensure_builtins();
    if fmt.base.scale_num == 1 && fmt.base.scale_den == 1 {
        let slot = preset_slot(fmt.preset);
        if let Some(bf) = FMT_REG[slot].get() {
            if bf.width == fmt.width && bf.idx_bits == fmt.idx_bits {
                return slot as u16;
            }
        }
    }
    let n = FMT_COUNT.load(Ordering::Acquire);
    for i in 0..n {
        if let Some(existing) = FMT_REG[i].get() {
            if same_format_scale(existing, fmt) {
                return i as u16;
            }
        }
    }
    let _guard = FMT_LOCK.lock().unwrap();
    let n = FMT_COUNT.load(Ordering::Relaxed);
    for i in 0..n {
        if let Some(existing) = FMT_REG[i].get() {
            if same_format_scale(existing, fmt) {
                return i as u16;
            }
        }
    }
    if n >= FMT_REG_CAP {
        return preset_slot(fmt.preset) as u16;
    }
    let _ = FMT_REG[n].set(*fmt);
    FMT_COUNT.store(n + 1, Ordering::Release);
    n as u16
}

/// Lock-free lookup of a registered `Format` by its compact `u16` id.
#[inline]
pub fn fmt_get(id: u16) -> &'static Format {
    let idx = id as usize;
    if idx < FMT_REG_CAP {
        if let Some(f) = FMT_REG[idx].get() {
            return f;
        }
    }
    ensure_builtins();
    FMT_REG[0].get().unwrap()
}

/// Compact 16-byte operator-overloaded SBP word carrying `(fmt_id, bits)` across auto-rebases:
/// - `a + b` / `a - b`: P00F virtual sign-mirror offset sum / difference (auto-rebasing)
/// - `a * b` / `a / b`: P00F geometric 1.0-mirror product / quotient (auto-rebasing)
/// - `-a`: sentinel-safe sign-mirror negation (`sbp_neg`)
/// - `!a`: geometric unit-offset reciprocal (auto-rebasing)
#[derive(Debug, Clone, Copy)]
pub struct SbpWord {
    pub fmt_id: u16,
    pub bits: u64,
}

impl SbpWord {
    #[inline]
    pub fn new(fmt: &Format, bits: u64) -> Self {
        Self {
            fmt_id: fmt_intern(fmt),
            bits: bits & fmt.mask,
        }
    }

    #[inline]
    pub const fn from_id(fmt_id: u16, bits: u64) -> Self {
        Self { fmt_id, bits }
    }

    #[inline]
    pub fn fmt(self) -> &'static Format {
        fmt_get(self.fmt_id)
    }

    #[inline]
    fn align_with(self, rhs: Self, convert: fn(&Format, &Format, u64) -> u64) -> (u16, u64, u64) {
        if self.fmt_id == rhs.fmt_id {
            let f = fmt_get(self.fmt_id);
            return (self.fmt_id, self.bits & f.mask, rhs.bits & f.mask);
        }
        let wid = choose_wider_format_id(self.fmt_id, rhs.fmt_id);
        let cf = fmt_get(wid);
        let fa = fmt_get(self.fmt_id);
        let fb = fmt_get(rhs.fmt_id);
        let a = if self.fmt_id == wid {
            self.bits & fa.mask
        } else {
            convert(fa, cf, self.bits)
        };
        let b = if rhs.fmt_id == wid {
            rhs.bits & fb.mask
        } else {
            convert(fb, cf, rhs.bits)
        };
        (wid, a, b)
    }

    #[inline]
    fn align_geo(self, rhs: Self) -> (u16, u64, u64) {
        self.align_with(rhs, convert_format)
    }

    #[inline]
    fn align_off(self, rhs: Self) -> (u16, u64, u64) {
        self.align_with(rhs, convert_offset_format)
    }

    pub fn recip(self) -> Self {
        !self
    }

    pub fn gray(self) -> Self {
        let f = self.fmt();
        Self {
            fmt_id: self.fmt_id,
            bits: gray_encode(self.bits & f.mask),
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
        let (cf_id, a, b) = self.align_off(rhs);
        let r = log_offset_add(fmt_get(cf_id), a, b);
        let out_id = if r.rebased { fmt_intern(&r.fmt) } else { cf_id };
        Self { fmt_id: out_id, bits: r.word & fmt_get(out_id).mask }
    }
}

impl core::ops::Sub for SbpWord {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let (cf_id, a, b) = self.align_off(rhs);
        let r = log_offset_sub(fmt_get(cf_id), a, b);
        let out_id = if r.rebased { fmt_intern(&r.fmt) } else { cf_id };
        Self { fmt_id: out_id, bits: r.word & fmt_get(out_id).mask }
    }
}

impl core::ops::Mul for SbpWord {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let (cf_id, a, b) = self.align_geo(rhs);
        let r = unit_mul(fmt_get(cf_id), a, b);
        let out_id = if r.rebased { fmt_intern(&r.fmt) } else { cf_id };
        Self { fmt_id: out_id, bits: r.word & fmt_get(out_id).mask }
    }
}

impl core::ops::Div for SbpWord {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        let (cf_id, a, b) = self.align_geo(rhs);
        let r = unit_div(fmt_get(cf_id), a, b);
        let out_id = if r.rebased { fmt_intern(&r.fmt) } else { cf_id };
        Self { fmt_id: out_id, bits: r.word & fmt_get(out_id).mask }
    }
}

impl core::ops::Neg for SbpWord {
    type Output = Self;
    fn neg(self) -> Self {
        let f = self.fmt();
        Self {
            fmt_id: self.fmt_id,
            bits: f.sbp_neg(self.bits) & f.mask,
        }
    }
}

impl core::ops::Not for SbpWord {
    type Output = Self;
    fn not(self) -> Self {
        let r = unit_recip(self.fmt(), self.bits);
        let out_id = if r.rebased { fmt_intern(&r.fmt) } else { self.fmt_id };
        Self { fmt_id: out_id, bits: r.word & fmt_get(out_id).mask }
    }
}
