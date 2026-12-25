//! Pure-SBP-Word N01-N33 integration test suite (P00F-only, zero IEEE floats, multi-base invariance).

use sbp_sdk::*;

#[test]
fn pure_sbp_word_n01_n33_lines_and_base_independence() {
    for base in [Base::E, Base::TWO, Base::PHI, Base::PLASTIC] {
        let f8 = Format::new(Preset::Sbp8, base);
        let f16 = Format::new(Preset::Sbp16, base);
        let (z8, o8) = (word_zero(&f8), word_one(&f8));
        let (z16, o16, no16) = (word_zero(&f16), word_one(&f16), word_neg_one(&f16));
        let c8 = word_make(&f8, 0xC3);
        assert_eq!(n01_not_sign(c8).bits, 0x3C);
        assert_eq!(n01_not_mult(c8).bits, 0xBC);
        assert_eq!(n01_not_msb(c8).bits, 0x43);
        assert_eq!(n01_quarter_shift(c8).bits, 0x03);
        assert_eq!(n01_chamber2(c8), 3);
        assert_eq!(n01_disp2(word_from_steps(&f16, 5)).bits, word_from_steps(&f16, 10).bits);
        assert_eq!(n01_of_signed_word(n01_signed_word(word_make(&f8, 0x80))).bits, 0x80);
        assert!(n02_is_disk(word_make(&f8, f8.one - 4)));
        assert!(n02_is_exterior(word_make(&f8, f8.one + 4)));
        assert_eq!(n02_rad_recip(word_make(&f8, f8.one + 4)).bits, f8.one - 4);
        assert_eq!(n02_scalar_to_rho(word_make(&f8, 0xC0)).bits, 0x80);
        assert_eq!(n03_phase_rot90(word_make(&f8, 0x10)).bits, 0x50);
        assert_eq!(n03_phase_disp2(word_make(&f8, 0xFF)).bits, 0xFF);
        let gx = n04_gray_circle_step_xor(word_make(&f8, 0xFF)).bits;
        assert!(gx != 0 && (gx & (gx - 1)) == 0);
        assert_eq!(n05_lerp(o16, o16, o16, o16).bits, o16.bits);
        assert_eq!(n05_mobius_u_to_r(o16).num.bits, z16.bits);
        let (b1, b2) = (word_make(&f8, f8.one + 5), word_make(&f8, f8.one + 3));
        let bc = n06_rebase_compose(b1, b2);
        assert_eq!((bc.bits, n06_rebase_ratio(bc, b2).bits), (f8.one + 8, b1.bits));
        assert_eq!(n07_cx_spiral_step(4, 4, 0xFF), 0);
        assert_eq!(n07_cx_gray_recip(4, 4, 0x12), 0x92);
        assert!(n07_cx_is_disk(4, 4, 0x30) && n07_cx_is_exterior(4, 4, 0x80) && n07_cx_is_sentinel(4, 4, 0x05));
        for s in 0..4u8 { assert_eq!(n08_sent_project(n08_sent_embed(&f8, s)), Some(s)); }
        assert_eq!(n08_sent_project(o8), None);
        let w8p = word_make(&f8, f8.one + 8);
        assert_eq!(n09_radial_decay(w8p, word_from_steps(&f8, 1), word_from_steps(&f8, 2)).bits, f8.one - 4);
        assert_eq!(n09_radial_decay(w8p, word_from_steps(&f8, 1), word_from_steps(&f8, 1)).bits, f8.one - 8);
        assert_eq!(n09_radial_decay(w8p, z8, word_from_steps(&f8, 3)).bits, f8.one);
        assert_eq!(n09_radial_decay(w8p, word_from_steps(&f8, -3), word_from_steps(&f8, 3)).bits, w8p.bits);
        assert_eq!(n09_radial_decay(z8, word_from_steps(&f8, 1), word_from_steps(&f8, 1)).bits, f8.nan);
        assert_eq!(word_cmp(n09a_spf(word_from_steps(&f16, 91)), word_from_steps(&f16, 7)), 0);
        assert!(n09a_is_prime(word_from_steps(&f16, 97)));
        assert!(n09a_sieve_coprime(&[word_from_steps(&f16, 2), word_from_steps(&f16, 3), word_from_steps(&f16, 5)], word_from_steps(&f16, 49)));
        assert_eq!(n09b_sbp_riemann_sum(&f8, &[word_make(&f8, 0xC3), word_make(&f8, 0xC5)]).bits, 0xC4);
        let po = n10_phase_osc_polar(&f16, word_from_steps(&f16, 8), word_from_steps(&f16, 1), word_from_steps(&f16, 2), word_from_steps(&f16, 1), word_from_steps(&f16, 4));
        assert_eq!((po.v1.bits, word_cmp(po.v2, word_from_steps(&f16, -2))), (f16.one - 4, 0));
        assert_eq!(n11_gauss_kernel(word_from_steps(&f16, 1), word_from_steps(&f16, 2), z16).bits, f16.one);
        assert_eq!(n12_qleg_neg_one(word_from_steps(&f16, 5)).bits, o16.bits);
        assert_eq!(n12_qleg_neg_one(word_from_steps(&f16, 7)).bits, no16.bits);
        assert_eq!(word_cmp(n12_binom(word_from_steps(&f16, 10), word_from_steps(&f16, 3)), word_from_steps(&f16, 120)), 0);
        assert_eq!(word_cmp(n13_sdiv(word_from_steps(&f16, -5), word_from_steps(&f16, 3)), word_from_steps(&f16, -2)), 0);
        assert_eq!(word_cmp(n13_srem(word_from_steps(&f16, -5), word_from_steps(&f16, 3)), word_from_steps(&f16, 1)), 0);
        let km = n13_kuttaka_mat(word_make(&f16, f16.one + 3));
        assert_eq!(n13_mat2_det(km).bits, no16.bits);
        assert_eq!(word_cmp(n13d_padovan(&f16, 7), word_from_steps(&f16, 5)), 0);
        let mut dt = [word_from_steps(&f16, 7), word_from_steps(&f16, 3), word_from_steps(&f16, 5)];
        n13e_dtuple_step(&mut dt);
        assert_eq!(word_cmp(dt[2], word_from_steps(&f16, 1)), 0);
        assert_eq!(word_cmp(n13f_coprime_lift(word_from_steps(&f16, 2), word_from_steps(&f16, 3), word_from_steps(&f16, 12)), word_from_steps(&f16, 5)), 0);
        assert_eq!(word_cmp(n14_divisor_sum(word_from_steps(&f16, 12)), word_from_steps(&f16, 28)), 0);
        assert_eq!(word_cmp(n15_chebyshev_lcm(word_from_steps(&f16, 6)), word_from_steps(&f16, 60)), 0);
        assert_eq!(word_cmp(n15_chebyshev_theta_primorial(word_from_steps(&f16, 7)), word_from_steps(&f16, 210)), 0);
        let blw = word_make(&f16, f16.one + 5);
        assert_eq!(n15_von_mangoldt_sbp(blw, word_from_steps(&f16, 8)).bits, blw.bits);
        assert_eq!(n15_von_mangoldt_sbp(blw, word_from_steps(&f16, 6)).bits, o16.bits);
        assert!(n16_is_squarefree(word_from_steps(&f16, 30)));
        assert_eq!(word_cmp(n16_rad_product(word_from_steps(&f16, 4), word_from_steps(&f16, 9), word_from_steps(&f16, 6)), word_from_steps(&f16, 6)), 0);
        let hn = n17a_hecke_neighbour(word_make(&f16, f16.one + 5), z16);
        assert_eq!(n13_mat2_mul(hn, n17a_lat_adj(hn)).m12.bits, z16.bits);
        assert_eq!(word_cmp(n19_hensel_inv_step(word_from_steps(&f16, 3), word_from_steps(&f16, 2), word_from_steps(&f16, 25)), word_from_steps(&f16, 17)), 0);
        assert_eq!(word_cmp(n19_hensel_sqrt_step(word_from_steps(&f16, 2), word_from_steps(&f16, 3), word_from_steps(&f16, 6), word_from_steps(&f16, 49)), word_from_steps(&f16, 10)), 0);
        assert!(word_is_zero(n20a_norm_sum(word_from_steps(&f16, 7), word_from_steps(&f16, 2), 3)));
        assert_eq!(word_cmp(n21_sigma_pow(2, word_from_steps(&f16, 6)), word_from_steps(&f16, 50)), 0);
        assert_eq!(word_cmp(n21_uhp_cusp_steps(word_from_steps(&f16, 7), word_from_steps(&f16, 3)), word_from_steps(&f16, 2)), 0);
        let ew = EisInt { a: z16, b: o16 };
        assert!(n21a_eis_is_unit(ew) && n21a_eis_mul(ew, ew).a.bits == no16.bits);
        assert_eq!(n22_walsh_char(word_make(&f8, 3), word_make(&f8, 5)).bits, f8.neg_one);
        assert_eq!(n23_idele_norm(word_make(&f8, f8.one + 7), &[word_make(&f8, f8.one + 2), word_make(&f8, f8.one + 5)]).bits, o8.bits);
        assert_eq!(n24_idele_even(word_make(&f8, f8.one + 7)).bits, z8.bits);
        assert_eq!(n25_ray_norm2(o16, z16).bits, o16.bits);
        assert_eq!(n26_chi5_polar(8, word_from_steps(&f16, 2)).theta, 64);
        assert!(n26_chi5_polar(8, word_from_steps(&f16, 5)).is_zero);
        let ps5 = n26_chi5_partial_sum(word_from_steps(&f16, 5));
        assert!(word_is_zero(ps5.v1) && word_is_zero(ps5.v2));
        assert_eq!(n27_cayley_u(o16, o16).num.bits, z16.bits);
        assert_eq!(n28_sinh_offset(o8).bits, z8.bits);
        assert_eq!(n28_pell_norm(word_make(&f16, f16.one + 2), o16, z16).bits, o16.bits);
        assert_eq!(word_cmp(n29_curve_genus(word_from_steps(&f16, 4)), word_from_steps(&f16, 3)), 0);
        assert!(n30_ec_on_curve(no16, z16, z16, z16));
        let ep3 = n30_ec_add_mod(
            word_from_steps(&f16, 17), word_from_steps(&f16, 2),
            EcPointMod { inf: false, x: word_from_steps(&f16, 5), y: word_from_steps(&f16, 1) },
            EcPointMod { inf: false, x: word_from_steps(&f16, 6), y: word_from_steps(&f16, 3) },
        );
        assert!(!ep3.inf && word_cmp(ep3.x, word_from_steps(&f16, 10)) == 0 && word_cmp(ep3.y, word_from_steps(&f16, 6)) == 0);
        assert_eq!(n30_agm_geo(word_make(&f16, f16.one + 4), word_make(&f16, f16.one + 12)).bits, f16.one + 8);
        assert_eq!(n30_agm_geo(z16, o16).bits, f16.nan);
        let sm = Mat2 { m11: word_from_steps(&f16, 1), m12: word_from_steps(&f16, 2), m21: z16, m22: word_from_steps(&f16, 5) };
        assert_eq!(n31_mat2_rank_mod(word_from_steps(&f16, 5), sm), 1);
        assert_eq!(n32_dual_reading_step(word_make(&f8, 0x85), word_make(&f8, 0x8A)).bits, 0x8A);
        assert_eq!(n32_geo_reading_step(word_make(&f8, f8.one + 3), word_make(&f8, f8.one + 8)).bits, f8.one + 8);
        let gm = Metric2 { g11: word_make(&f16, f16.one + 2), g12: word_make(&f16, f16.one + 1), g22: word_make(&f16, f16.one + 3) };
        assert!(n33_m2_pos_def(gm));
        assert_eq!(n33_m2_pullback(Mat2 { m11: z16, m12: o16, m21: o16, m22: z16 }, gm).g11.bits, gm.g22.bits);
        assert_eq!(n33_einstein_4d_trace(z16, o16).bits, word_scale_nat(o16, 4).bits);
    }
}
