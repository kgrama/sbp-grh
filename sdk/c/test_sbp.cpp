/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include "sbp.hpp"
#include <cassert>
#include <cstdio>
#include <cstring>

int main() {
    const sbp_format_t f8 = sbp_make_format(SBP_8, SBP_BASE_E);
    const sbp_format_t f16 = sbp_make_format(SBP_16, SBP_BASE_E);

    // sbp::Word two-domain arithmetic & auto-rebasing
    const sbp::Word a(f8, 0xC3), b(f8, 0xC5), c(f8, 0x8A);
    const sbp::Word prod = a * b;
    assert(prod.bits == 0xC8 && prod.fmt.base.scale_num == 1);
    assert((prod / b).bits == a.bits);
    assert((-(-a)).bits == a.bits);
    assert((~a).bits == a.recip().bits);
    assert((a * a.recip()).bits == f8.one);
    assert(sbp_gray_decode(a.gray().bits) == a.bits);

    const sbp::Word sum = (a + b) + c;
    assert(sum.bits == 0xC9 && sum.fmt.base.scale_num == 2);
    assert((a - a).bits == f8.zero);

    // Cross-format alignment equality & arithmetic (SBP8 vs SBP16)
    const sbp::Word one8(f8, f8.one), one16(f16, f16.one);
    assert(one8 == one16);
    assert(one8.equals_geo(one16));
    assert(!one8.equals_offset(one16));
    assert(!(one8 != one16));
    const sbp::Word msb8(f8, f8.msb), msb16(f16, f16.msb);
    assert(msb8.equals_offset(msb16));
    assert(!msb8.equals_geo(msb16));
    const sbp_format_t f8_e2 = sbp_scale_format(&f8, 2);
    assert(std::strcmp(f8_e2.base.name, "e^2") == 0);
    assert(sbp::Word(f8_e2, 0x90).equals_offset(sbp::Word(f8, 0xA0)));
    assert(!sbp::Word(f8_e2, 0x90).equals_geo(sbp::Word(f8, 0xA0)));
    const sbp::Word mixed_prod = one8 * sbp::Word(f16, f16.one + 7);
    assert(mixed_prod.fmt.width == 16 && mixed_prod.bits == f16.one + 7);
    const sbp::Word mixed_sum = sbp::Word(f8, f8.msb) + sbp::Word(f16, f16.msb + 5);
    assert(mixed_sum.fmt.width == 16 && mixed_sum.bits == f16.msb + 5);

    // sbp::Polar code-anchored cylinder ops
    const sbp::Polar z1 = sbp::Polar::from(16, 16, 100, 500);
    const sbp::Polar z2 = sbp::Polar::from(16, 16, 200, 300);
    const sbp::Polar z_one = sbp::Polar::from(16, 16, 0x8000, 0);
    assert((z1 + z2) != (z1 * z2));
    assert(((z1 + z2) - z2) == z1);
    assert(((z1 * z2) / z2) == z1);
    assert((z1 * z1.recip()) == z_one);
    assert((-(-z1)) == z1);
    assert((~(~z1)) == z1);
    assert(z1.rot90().rot90() == -z1);

    // Pure-SBP-Word N01-N33 C++17 wrappers (Complex, Mat2, EisInt, Metric2, lines::)
    const sbp::Complex cx = sbp::Complex::from(4, 4, 0x8, 0x3);
    assert(cx.is_exterior() && cx.recip().is_disk() && cx.spiral_step().bits == 0x84);
    assert(sbp::Complex(4, 4, 0x12).gray_recip().bits == 0x92);

    const sbp_format_t f8_phi = sbp_make_format(SBP_8, SBP_BASE_PHI);
    const sbp::Word z16(f16, f16.zero), o16(f16, f16.one), no16(f16, f16.neg_one);
    const sbp::Word q16(f16, f16.one + 3);
    const sbp::Mat2 km(sbp::lines::sbp_n13_kuttaka_mat(q16.raw_word()));
    assert(km.det().bits == no16.bits);
    assert(sbp::lines::sbp_w_cmp(km.adj().det().raw_word(), no16.raw_word()) == 0);

    const sbp::Word s2 = sbp::Word::from_steps(f16, 2);
    const sbp::Word s5 = sbp::Word::from_steps(f16, 5);
    assert(sbp::lines::sbp_n09a_is_prime(s5.raw_word()));
    assert(sbp::lines::sbp_w_cmp(sbp::lines::sbp_n19_hensel_inv_step(
        sbp::Word::from_steps(f16, 3).raw_word(), s2.raw_word(),
        sbp::Word::from_steps(f16, 25).raw_word()),
        sbp::Word::from_steps(f16, 17).raw_word()) == 0);

    const sbp::EisInt ew(z16, o16);
    assert(ew.is_unit() && (ew * ew.conj()).norm().bits == o16.bits);

    const sbp::Metric2 gm(sbp::Word(f16, f16.one + 2), sbp::Word(f16, f16.one + 1), sbp::Word(f16, f16.one + 3));
    assert(gm.pos_def());
    const sbp::Mat2 swap_m(z16, o16, o16, z16);
    assert(gm.pullback(swap_m).raw.g11.bits == gm.raw.g22.bits);

    const sbp::Word w8(f8_phi, f8_phi.one + 8);
    assert(sbp::lines::sbp_n09_radial_decay(w8.raw_word(),
        sbp::Word::from_steps(f8_phi, 1).raw_word(),
        sbp::Word::from_steps(f8_phi, 2).raw_word()).bits == f8_phi.one - 4);
    assert(sbp::lines::sbp_n09_radial_decay(w8.raw_word(),
        sbp::Word::from_steps(f8_phi, 1).raw_word(),
        sbp::Word::from_steps(f8_phi, 1).raw_word()).bits == f8_phi.one - 8);
    assert(sbp::lines::sbp_n30_agm_geo(sbp::Word(f16, f16.one + 4).raw_word(),
        sbp::Word(f16, f16.one + 12).raw_word()).bits == f16.one + 8);
    const sbp_word_t fin_w[2] = { sbp_w_make(&f8_phi, f8_phi.one + 2), sbp_w_make(&f8_phi, f8_phi.one + 5) };
    assert(sbp::lines::sbp_n23_idele_norm(sbp_w_make(&f8_phi, f8_phi.one + 7), fin_w, 2).bits == f8_phi.one);
    assert(sbp::lines::sbp_n24_idele_even(sbp_w_make(&f8_phi, f8_phi.one + 7)).bits == f8_phi.zero);
    assert(sbp::lines::sbp_n28_sinh_offset(sbp_w_one(&f8_phi)).bits == f8_phi.zero);
    assert(sbp::lines::sbp_n32_dual_reading_step(sbp_w_make(&f8_phi, 0x85), sbp_w_make(&f8_phi, 0x8A)).bits == 0x8A);
    assert(sbp::lines::sbp_n32_geo_reading_step(sbp_w_make(&f8_phi, f8_phi.one + 3), sbp_w_make(&f8_phi, f8_phi.one + 8)).bits == f8_phi.one + 8);

    std::printf("C++17 SDK (sbp.hpp): all Word, Polar, Complex & N01-N33 tests PASSED\n");
    return 0;
}
