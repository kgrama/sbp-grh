// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// IEEE 754 small-float suite (Rust). Port of sdk/c/test_ieee_small.c: exhaustive over every bit
// pattern of binary16 (1:5:10), an 8-bit minifloat (1:4:3), a 6-bit minifloat (1:3:2) and a
// 4-bit minifloat (1:2:1), converted into each of the 7 SBP presets (SBP4..SBP64, base e).

use sbp_sdk::*;

const PRESETS: [Preset; 7] = [
    Preset::Sbp4, Preset::Sbp6, Preset::Sbp8, Preset::Sbp16, Preset::Sbp32, Preset::Sbp48, Preset::Sbp64,
];

/// Decode an IEEE-style word with `eb` exponent bits and `mb` fraction bits.
fn ieee_decode(bits: u32, eb: u32, mb: u32) -> f64 {
    let frac = bits & ((1 << mb) - 1);
    let ex = (bits >> mb) & ((1 << eb) - 1);
    let neg = (bits >> (eb + mb)) & 1 == 1;
    let bias = (1i32 << (eb - 1)) - 1;
    let v = if ex == (1 << eb) - 1 {
        if frac != 0 { f64::NAN } else { f64::INFINITY }
    } else if ex == 0 {
        frac as f64 * 2f64.powi(1 - bias - mb as i32)
    } else {
        (frac | (1 << mb)) as f64 * 2f64.powi(ex as i32 - bias - mb as i32)
    };
    if neg { -v } else { v }
}

#[test]
fn ieee_small_float_suite() {
    let mut passed: u64 = 0;
    macro_rules! ok { ($c:expr) => {{ assert!($c); passed += 1; }}; }

    let small: [(&str, u32, u32); 4] = [("binary16", 5, 10), ("minifloat8", 4, 3), ("minifloat6", 3, 2), ("minifloat4", 2, 1)];
    let fmts: Vec<Format> = PRESETS.iter().map(|&p| Format::new(p, Base::E)).collect();
    let f64_fmt = &fmts[6];

    for &(_, eb, mb) in &small {
        let half = 1u32 << (eb + mb);
        for f in &fmts {
            let half_step = (0.5 / f.rdx as f64).exp_m1();
            let step64 = 1u128 << (48 - f.lin_bits);
            let mut prev: Option<u64> = None;
            for b in 0..half {
                let x = ieee_decode(b, eb, mb);
                let w = f64_to_sbp(f, x, 1.0);
                let wn = f64_to_sbp(f, ieee_decode(b | half, eb, mb), 1.0);
                let y = sbp_to_f64(f, w, 1.0);
                if x.is_nan() { ok!(w == f.nan && wn == f.nan && y.is_nan()); continue; }
                ok!(wn == f.sbp_neg(w));
                if x == 0.0 { ok!(w == f.zero && y == 0.0); }
                else if x.is_infinite() { ok!(w == f.pos_inf && wn == f.neg_inf && y.is_infinite()); }
                else {
                    let cls = f.classify(w);
                    ok!(cls == WordClass::FinitePos || cls == WordClass::Zero || cls == WordClass::PosInf);
                    if cls == WordClass::FinitePos {
                        let w64 = f64_to_sbp(f64_fmt, x, 1.0);
                        let wn_conv = convert_format(f64_fmt, f, w64);
                        if f.classify(wn_conv) == WordClass::FinitePos {
                            let w_back = convert_format(f, f64_fmt, wn_conv);
                            let diff = (w_back as u128).abs_diff(w64 as u128);
                            ok!(diff * 2 <= step64);
                        }
                        ok!((y / x - 1.0).abs() <= half_step * (1.0 + 1e-12) + 2.0 * f64::EPSILON);
                    }
                    if let Some(p) = prev { ok!(w >= p); }
                    prev = Some(w);
                    if f.width >= 32 { ok!(cls == WordClass::FinitePos); }
                }
            }
            if f.width >= 32 {
                let mut pw = 0u64;
                for b in 1..half {
                    let x = ieee_decode(b, eb, mb);
                    if !x.is_finite() { break; }
                    let w = f64_to_sbp(f, x, 1.0);
                    if b > 1 { ok!(w > pw); }
                    pw = w;
                }
            }
        }
    }

    assert!(passed > 1_000_000);
    println!("IEEE 754 small-float suite (Rust): {} assertions PASSED", passed);
}
