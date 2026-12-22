// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import "math/big"

// ============================================================================
// FLUENT AUTO-REBASING & FORMAT-ALIGNING VALUE TYPES
// ============================================================================

func sameFormatScale(f1, f2 Format) bool {
	if f1.Width != f2.Width || f1.IdxBits != f2.IdxBits {
		return false
	}
	lhs := new(big.Int).Mul(f1.Base.ScaleNum, f2.Base.ScaleDen)
	rhs := new(big.Int).Mul(f2.Base.ScaleNum, f1.Base.ScaleDen)
	return lhs.Cmp(rhs) == 0
}

func chooseWiderFormat(f1, f2 Format) Format {
	if f1.Width != f2.Width {
		if f1.Width > f2.Width {
			return f1
		}
		return f2
	}
	s1 := new(big.Int).Mul(new(big.Int).Abs(f1.Base.ScaleNum), f2.Base.ScaleDen)
	s1.Mul(s1, u64ToBig(f1.Quarter))
	s2 := new(big.Int).Mul(new(big.Int).Abs(f2.Base.ScaleNum), f1.Base.ScaleDen)
	s2.Mul(s2, u64ToBig(f2.Quarter))
	if s1.Cmp(s2) >= 0 {
		return f1
	}
	return f2
}

// Word carries its active (Fmt, Bits) across auto-rebases and format alignments.
type Word struct {
	Fmt  Format
	Bits uint64
}

func alignWords(lhs, rhs Word, convert func(Format, Format, uint64) uint64) (Format, uint64, uint64) {
	if sameFormatScale(lhs.Fmt, rhs.Fmt) {
		return lhs.Fmt, lhs.Bits & lhs.Fmt.Mask, rhs.Bits & rhs.Fmt.Mask
	}
	cf := chooseWiderFormat(lhs.Fmt, rhs.Fmt)
	a := lhs.Bits & lhs.Fmt.Mask
	if !sameFormatScale(lhs.Fmt, cf) {
		a = convert(lhs.Fmt, cf, a)
	}
	b := rhs.Bits & rhs.Fmt.Mask
	if !sameFormatScale(rhs.Fmt, cf) {
		b = convert(rhs.Fmt, cf, b)
	}
	return cf, a, b
}

func alignGeo(lhs, rhs Word) (Format, uint64, uint64) { return alignWords(lhs, rhs, ConvertFormat) }
func alignOff(lhs, rhs Word) (Format, uint64, uint64) {
	return alignWords(lhs, rhs, ConvertOffsetFormat)
}

func (w Word) Add(rhs Word) Word {
	cf, a, b := alignOff(w, rhs)
	r := LogOffsetAdd(cf, a, b)
	return Word{Fmt: r.Fmt, Bits: r.Word}
}

func (w Word) Sub(rhs Word) Word {
	cf, a, b := alignOff(w, rhs)
	r := LogOffsetSub(cf, a, b)
	return Word{Fmt: r.Fmt, Bits: r.Word}
}

func (w Word) Mul(rhs Word) Word {
	cf, a, b := alignGeo(w, rhs)
	r := UnitMul(cf, a, b)
	return Word{Fmt: r.Fmt, Bits: r.Word}
}

func (w Word) Div(rhs Word) Word {
	cf, a, b := alignGeo(w, rhs)
	r := UnitDiv(cf, a, b)
	return Word{Fmt: r.Fmt, Bits: r.Word}
}

func (w Word) Neg() Word { return Word{Fmt: w.Fmt, Bits: w.Fmt.SbpNeg(w.Bits)} }

func (w Word) Recip() Word {
	r := UnitRecip(w.Fmt, w.Bits)
	return Word{Fmt: r.Fmt, Bits: r.Word}
}

func (w Word) Gray() Word { return Word{Fmt: w.Fmt, Bits: GrayEncode(w.Bits & w.Fmt.Mask)} }

func (w Word) ToFloat64() float64 { return SbpToFloat64(w.Fmt, w.Bits, w.Fmt.Base.LnBase) }

// EqualsGeo compares two Words in the geometric domain (aligns via ConvertFormat around 1.0).
func (w Word) EqualsGeo(other Word) bool {
	_, a, b := alignGeo(w, other)
	return a == b
}

// EqualsOffset compares two Words in the virtual sign-mirror offset domain (aligns via ConvertOffsetFormat around MSB).
func (w Word) EqualsOffset(other Word) bool {
	_, a, b := alignOff(w, other)
	return a == b
}

// Equals compares two Words in the geometric domain (alias for EqualsGeo).
func (w Word) Equals(other Word) bool {
	return w.EqualsGeo(other)
}
