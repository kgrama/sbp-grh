/*
 * SBP 4-to-64-bit Number System SDK — C++17 Operator-Overloaded Wrapper (sbp.hpp)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Wraps sdk/c/sbp.h with a zero-overhead value type `sbp::Word`:
 *   a + b  -> log-format offset sum (mirror = MSB)
 *   a - b  -> log-format offset diff (mirror = MSB)
 *   a * b  -> geometric unit-offset product (mirror = 1.0)
 *   a / b  -> geometric unit-offset quotient (mirror = 1.0)
 *   -a     -> sentinel-safe sign-mirror negation (sbp_neg)
 *   ~a     -> geometric unit-offset reciprocal (mirror = 1.0)
 */
#ifndef SBP_HPP
#define SBP_HPP

#include "sbp.h"

namespace sbp {

struct Word {
    sbp_format_t fmt;
    uint64_t bits;

    Word(const sbp_format_t &f, uint64_t w) : fmt(f), bits(w & f.mask) {}

    Word operator+(const Word &rhs) const { return Word(fmt, sbp_log_offset_add(&fmt, bits, rhs.bits)); }
    Word operator-(const Word &rhs) const { return Word(fmt, sbp_log_offset_sub(&fmt, bits, rhs.bits)); }
    Word operator*(const Word &rhs) const { return Word(fmt, sbp_unit_mul(&fmt, bits, rhs.bits)); }
    Word operator/(const Word &rhs) const { return Word(fmt, sbp_unit_div(&fmt, bits, rhs.bits)); }
    Word operator-() const                { return Word(fmt, sbp_neg(&fmt, bits)); }
    Word operator~() const                { return Word(fmt, sbp_unit_recip(&fmt, bits)); }

    bool operator==(const Word &rhs) const { return bits == rhs.bits && fmt.width == rhs.fmt.width; }
    bool operator!=(const Word &rhs) const { return !(*this == rhs); }
};

struct Polar {
    uint8_t wr, wt;
    uint64_t bits;

    Polar(uint8_t wr_, uint8_t wt_, uint64_t w) : wr(wr_), wt(wt_), bits(w) {}
    static Polar from(uint8_t wr_, uint8_t wt_, uint64_t rho, uint64_t theta) {
        return Polar(wr_, wt_, sbp_polar_pack(wr_, wt_, rho, theta));
    }

    Polar operator*(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_mul(wr, wt, bits, rhs.bits)); }
    Polar operator/(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_div(wr, wt, bits, rhs.bits)); }
    Polar operator+(const Polar &rhs) const { return (*this) * rhs; }
    Polar operator-(const Polar &rhs) const { return (*this) / rhs; }
    Polar operator-() const                 { return Polar(wr, wt, sbp_polar_neg(wr, wt, bits)); }
    Polar operator~() const                 { return Polar(wr, wt, sbp_polar_conj(wr, wt, bits)); }
    Polar recip() const                     { return Polar(wr, wt, sbp_polar_recip(wr, wt, bits)); }

    bool operator==(const Polar &rhs) const { return bits == rhs.bits && wr == rhs.wr && wt == rhs.wt; }
    bool operator!=(const Polar &rhs) const { return !(*this == rhs); }
};

} // namespace sbp

#endif /* SBP_HPP */
