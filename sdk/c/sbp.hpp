/*
 * SBP 4-to-64-bit Number System SDK — C++17 Operator-Overloaded Wrapper (sbp.hpp)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Wraps sdk/c/sbp.h with auto-rebasing & format-aligning value types `sbp::Word` and `sbp::Polar`:
 *   a + b  -> P00F virtual sign-mirror offset sum (vadd, auto-rebasing)
 *   a - b  -> P00F virtual sign-mirror offset diff (vadd, auto-rebasing)
 *   a * b  -> P00F geometric 1.0-mirror product (auto-rebasing)
 *   a / b  -> P00F geometric 1.0-mirror quotient (auto-rebasing)
 *   -a     -> sentinel-safe sign-mirror negation (sbp_neg)
 *   ~a     -> geometric reciprocal (auto-rebasing)
 */
#ifndef SBP_HPP
#define SBP_HPP

#include "sbp.h"

namespace sbp {

inline bool same_format_scale(const sbp_format_t &f1, const sbp_format_t &f2) {
    return f1.width == f2.width &&
           f1.idx_bits == f2.idx_bits &&
           f1.base.scale_num * f2.base.scale_den == f2.base.scale_num * f1.base.scale_den;
}

inline sbp_format_t choose_wider_format(const sbp_format_t &f1, const sbp_format_t &f2) {
    if (f1.width != f2.width) return f1.width > f2.width ? f1 : f2;
    sbp_i128 a1 = f1.base.scale_num < 0 ? -f1.base.scale_num : f1.base.scale_num;
    sbp_i128 a2 = f2.base.scale_num < 0 ? -f2.base.scale_num : f2.base.scale_num;
    return (a1 * f2.base.scale_den * (sbp_i128)f1.quarter >= a2 * f1.base.scale_den * (sbp_i128)f2.quarter) ? f1 : f2;
}

struct Word {
    sbp_format_t fmt;
    uint64_t bits;

    Word(const sbp_format_t &f, uint64_t w) : fmt(f), bits(w & f.mask) {}

    Word operator+(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_offset_format, cf, a, b);
        sbp_op_result_t r = sbp_log_offset_add(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator-(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_offset_format, cf, a, b);
        sbp_op_result_t r = sbp_log_offset_sub(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator*(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_format, cf, a, b);
        sbp_op_result_t r = sbp_unit_mul(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator/(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_format, cf, a, b);
        sbp_op_result_t r = sbp_unit_div(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator-() const { return Word(fmt, sbp_neg(&fmt, bits)); }
    Word operator~() const {
        sbp_op_result_t r = sbp_unit_recip(&fmt, bits);
        return Word(r.fmt, r.word);
    }
    Word recip() const { return ~(*this); }
    Word gray() const  { return Word(fmt, sbp_gray_encode(bits)); }

    /** Geometric-domain equality (aligns via sbp_convert_format around 1.0). */
    bool equals_geo(const Word &rhs) const {
        return equals_with(rhs, sbp_convert_format);
    }
    /** Virtual sign-mirror offset equality (aligns via sbp_convert_offset_format around MSB). */
    bool equals_offset(const Word &rhs) const {
        return equals_with(rhs, sbp_convert_offset_format);
    }
    /** Geometric-domain equality (alias for equals_geo). */
    bool operator==(const Word &rhs) const { return equals_geo(rhs); }
    bool operator!=(const Word &rhs) const { return !equals_geo(rhs); }

private:
    using ConvertFn = uint64_t (*)(const sbp_format_t *, const sbp_format_t *, uint64_t);
    bool equals_with(const Word &rhs, ConvertFn convert) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, convert, cf, a, b);
        return a == b;
    }
    void align_pair(const Word &rhs, ConvertFn convert, sbp_format_t &cf, uint64_t &a, uint64_t &b) const {
        if (same_format_scale(fmt, rhs.fmt)) {
            cf = fmt; a = bits; b = rhs.bits;
            return;
        }
        cf = choose_wider_format(fmt, rhs.fmt);
        a = same_format_scale(fmt, cf) ? bits : convert(&fmt, &cf, bits);
        b = same_format_scale(rhs.fmt, cf) ? rhs.bits : convert(&rhs.fmt, &cf, rhs.bits);
    }
};

struct Polar {
    uint8_t wr, wt;
    uint64_t bits;

    Polar(uint8_t wr_, uint8_t wt_, uint64_t w)
        : wr(wr_), wt(wt_), bits(w & ((wr_ + wt_ >= 64) ? UINT64_MAX : ((1ULL << (wr_ + wt_)) - 1ULL))) {}
    static Polar from(uint8_t wr_, uint8_t wt_, uint64_t rho, uint64_t theta) {
        return Polar(wr_, wt_, sbp_polar_pack(wr_, wt_, rho, theta));
    }

    Polar operator*(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_mul(wr, wt, bits, rhs.bits)); }
    Polar operator/(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_div(wr, wt, bits, rhs.bits)); }
    Polar operator+(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_add(wr, wt, bits, rhs.bits)); }
    Polar operator-(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_sub(wr, wt, bits, rhs.bits)); }
    Polar operator-() const                 { return Polar(wr, wt, sbp_polar_neg(wr, wt, bits)); }
    Polar operator~() const                 { return Polar(wr, wt, sbp_polar_conj(wr, wt, bits)); }
    Polar recip() const                     { return Polar(wr, wt, sbp_polar_recip(wr, wt, bits)); }
    Polar rot90() const                     { return Polar(wr, wt, sbp_polar_rot90(wr, wt, bits)); }

    bool operator==(const Polar &rhs) const { return bits == rhs.bits && wr == rhs.wr && wt == rhs.wt; }
    bool operator!=(const Polar &rhs) const { return !(*this == rhs); }
};

} // namespace sbp

#endif /* SBP_HPP */
