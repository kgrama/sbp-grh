// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// Berkeley TestFloat-style Integer, IEEE 754 Float/Double, and SBP Boundary Suite (Rust).
// Port of sdk/c/test_berkeley.c: verifies src/lib.rs across all 7 SBP presets (SBP4..SBP64)
// and all 49 mutual format pairs, with the same cases and the same assertion count.

use sbp_sdk::*;

const PRESETS: [Preset; 7] = [
    Preset::Sbp4, Preset::Sbp6, Preset::Sbp8, Preset::Sbp16, Preset::Sbp32, Preset::Sbp48, Preset::Sbp64,
];

struct Counter(u32);
impl Counter {
    #[track_caller]
    fn ok(&mut self, cond: bool) {
        assert!(cond);
        self.0 += 1;
    }
}

#[test]
fn berkeley_integer_float_boundary_suite() {
    let mut c = Counter(0);

    // 1. Integer boundary suite
    let int_bounds: [i64; 15] = [
        0, 1, -1, 2, -2, 127, -128, 255, 32767, -32768, 65535,
        i32::MAX as i64, i32::MIN as i64, i64::MAX, i64::MIN,
    ];
    let mirrors: [i128; 6] = [0, 12, 192, 0xC000, 0xC000_0000, 0xC000_0000_0000_0000u64 as i128];
    for &m in &mirrors {
        for &b in &int_bounds {
            let p = b as i128;
            c.ok(line_reflect(m, line_reflect(m, p)) == p);
            c.ok(line_add(m, p, m) == p);
            c.ok(line_sub(m, p, p) == m);
        }
    }

    let gray_bounds: [u64; 15] = [
        0, 1, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF,
        0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF,
        0x7FFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFF,
    ];
    for &g in &gray_bounds {
        c.ok(gray_decode(gray_encode(g)) == g);
    }

    // 2. IEEE 754 float (f32) & double (f64) boundary suite
    let f32_true_min = f32::from_bits(1) as f64;
    let f64_true_min = f64::from_bits(1);
    let ieee_cases: [f64; 25] = [
        0.0, -0.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN,
        1.0, -1.0, 2.0, -2.0, 0.5, -0.5,
        1.0 + f64::EPSILON, 1.0 - f64::EPSILON * 0.5,
        f32_true_min, -f32_true_min,
        f32::MIN_POSITIVE as f64, -(f32::MIN_POSITIVE as f64),
        f32::MAX as f64, -(f32::MAX as f64),
        f64_true_min, -f64_true_min,
        f64::MIN_POSITIVE, -f64::MIN_POSITIVE,
        f64::MAX, -f64::MAX,
    ];

    let fmts: Vec<Format> = PRESETS.iter().map(|&p| Format::new(p, Base::E)).collect();

    for f in &fmts {
        for &x in &ieee_cases {
            let w = f64_to_sbp(f, x, 1.0);
            let y = sbp_to_f64(f, w, 1.0);
            if x.is_nan() { c.ok(w == f.nan && y.is_nan()); }
            else if x == 0.0 { c.ok(w == f.zero && y == 0.0); }
            else if x.is_infinite() && x > 0.0 { c.ok(w == f.pos_inf && y.is_infinite() && y > 0.0); }
            else if x.is_infinite() && x < 0.0 { c.ok(w == f.neg_inf && y.is_infinite() && y < 0.0); }
            else if w != f.zero { c.ok((x > 0.0) == (y > 0.0)); }
        }
    }

    // P00A range theorem: SBP32 reaches f32 boundaries, SBP64 reaches f64 boundaries
    let (f32fmt, f64fmt) = (&fmts[4], &fmts[6]);
    c.ok(f32fmt.classify(f64_to_sbp(f32fmt, f32_true_min, 1.0)) == WordClass::FinitePos);
    c.ok(f32fmt.classify(f64_to_sbp(f32fmt, f32::MAX as f64, 1.0)) == WordClass::FinitePos);
    c.ok(f64fmt.classify(f64_to_sbp(f64fmt, f64_true_min, 1.0)) == WordClass::FinitePos);
    c.ok(f64fmt.classify(f64_to_sbp(f64fmt, f64::MAX, 1.0)) == WordClass::FinitePos);

    // 3. SBP boundaries, 49 mutual conversions, and overflow recovery rebase
    for f in &fmts {
        c.ok(f.smallest_neg + 1 == f.smallest_pos);
        c.ok(f.sbp_neg(f.smallest_neg) == f.smallest_pos);
        c.ok(f.sbp_neg(f.largest_neg) == f.largest_pos);

        let rhi = overflow_recover_add(f, f.one as i128, f.largest_pos, f.largest_pos);
        c.ok(rhi.word >= f.smallest_pos && rhi.word <= f.largest_pos);
        let rlo = overflow_recover_add(f, f.one as i128, f.smallest_pos, f.smallest_pos);
        c.ok(rlo.word >= f.smallest_pos && rlo.word <= f.largest_pos);

        for t in &fmts {
            c.ok(convert_format(f, t, f.zero) == t.zero);
            c.ok(convert_format(f, t, f.neg_inf) == t.neg_inf);
            c.ok(convert_format(f, t, f.pos_inf) == t.pos_inf);
            c.ok(convert_format(f, t, f.nan) == t.nan);
            c.ok(convert_format(f, t, f.one) == t.one);
            c.ok(convert_format(f, t, f.neg_one) == t.neg_one);
        }
    }

    // Same assertion count as the C11 suite.
    assert_eq!(c.0, 757);
    println!("Berkeley TestFloat-style Integer/Float/Boundary Suite (Rust): {} assertions PASSED", c.0);
}
