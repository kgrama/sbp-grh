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

    std::printf("C++17 SDK (sbp.hpp): all Word & Polar tests PASSED\n");
    return 0;
}
