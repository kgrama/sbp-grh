// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import "math/big"

// Format describes a concrete SBP word layout and active base.
type Format struct {
	Preset      Preset
	Name        string
	Width       uint8
	IdxBits     uint8
	LinBits     uint8
	Rdx         uint64
	Half        uint64
	Quarter     uint64
	Mask        uint64
	Msb         uint64
	Zero        uint64
	NegInf      uint64
	LargestNeg  uint64
	SmallestNeg uint64
	SmallestPos uint64
	LargestPos  uint64
	PosInf      uint64
	Nan         uint64
	One         uint64
	NegOne      uint64
	Base        Base
}

// OpResult holds the result of an auto-rebasing SBP operation.
type OpResult struct {
	Fmt         Format
	Base        Base
	Word        uint64
	ScaleFactor uint64
	Rebased     bool
}

// RecoverResult aliases OpResult for overflow-recovery calls.
type RecoverResult = OpResult

func makeOpResult(f Format, word, scaleFactor uint64) OpResult {
	return OpResult{
		Fmt:         f,
		Base:        f.Base,
		Word:        word & f.Mask,
		ScaleFactor: scaleFactor,
		Rebased:     scaleFactor > 1,
	}
}

// MakeFormat constructs a Format descriptor for preset and base.
// Invalid preset values clamp to SBP4 (matching C11).
func MakeFormat(preset Preset, base Base) Format {
	type spec struct {
		name    string
		w, i, l uint8
	}
	tbl := [7]spec{
		{"SBP4", 4, 2, 2},
		{"SBP6", 6, 2, 4},
		{"SBP8", 8, 3, 5},
		{"SBP16", 16, 5, 11},
		{"SBP32", 32, 9, 23},
		{"SBP48", 48, 12, 36},
		{"SBP64", 64, 16, 48},
	}
	idx := int(preset)
	if idx < 0 || idx > 6 {
		idx = 0
	}
	s := tbl[idx]
	rdx := uint64(1) << s.l
	half := uint64(1) << (s.i - 1)
	quarter := uint64(1) << (s.i - 2)
	mask := u64Mask(s.w)
	msb := uint64(1) << (s.w - 1)
	one := (half + quarter) * rdx
	negOne := mask - one
	return Format{
		Preset:      Preset(idx),
		Name:        s.name,
		Width:       s.w,
		IdxBits:     s.i,
		LinBits:     s.l,
		Rdx:         rdx,
		Half:        half,
		Quarter:     quarter,
		Mask:        mask,
		Msb:         msb,
		Zero:        0,
		NegInf:      1,
		LargestNeg:  2,
		SmallestNeg: msb - 1,
		SmallestPos: msb,
		LargestPos:  mask - 2,
		PosInf:      mask - 1,
		Nan:         mask,
		One:         one,
		NegOne:      negOne,
		Base:        NormalizeBase(base),
	}
}

// Scaled returns a copy of f with its base scaled to B^k (no-op for k <= 1).
func (f Format) Scaled(k uint64) Format {
	if k <= 1 {
		return f
	}
	return MakeFormat(f.Preset, ScaleBase(f.Base, k))
}

func (f Format) PackWord(idx, lin uint64) uint64 {
	return ((idx << f.LinBits) | (lin & (f.Rdx - 1))) & f.Mask
}

func (f Format) WordIdx(w uint64) uint64 { return (w & f.Mask) >> f.LinBits }
func (f Format) WordLin(w uint64) uint64 { return w & (f.Rdx - 1) }

func (f Format) Classify(w uint64) WordClass {
	c := w & f.Mask
	switch {
	case c == f.Zero:
		return ClassZero
	case c == f.NegInf:
		return ClassNegInf
	case c == f.PosInf:
		return ClassPosInf
	case c == f.Nan:
		return ClassNaN
	case c >= f.Msb:
		return ClassFinitePos
	default:
		return ClassFiniteNeg
	}
}

func (f Format) IsSentinel(w uint64) bool {
	cls := f.Classify(w)
	return cls == ClassZero || cls == ClassNegInf || cls == ClassPosInf || cls == ClassNaN
}

// SignByPosition follows Coq P00_NumberLine.sign_by_position (true iff c >= msb).
// Caution: returns true for NaN and false for zero. Check Classify/IsSentinel first.
func (f Format) SignByPosition(w uint64) bool { return (w & f.Mask) >= f.Msb }

// SbpNeg performs guarded one's-complement negation across the virtual sign mirror.
func (f Format) SbpNeg(w uint64) uint64 {
	c := w & f.Mask
	if c == f.Zero || c == f.Nan {
		return c
	}
	return f.Mask - c
}

func (f Format) UnitMul(a, b uint64) OpResult             { return UnitMul(f, a, b) }
func (f Format) UnitDiv(a, b uint64) OpResult             { return UnitDiv(f, a, b) }
func (f Format) UnitRecip(a uint64) OpResult              { return UnitRecip(f, a) }
func (f Format) UnitMulSat(a, b uint64) uint64            { return UnitMulSat(f, a, b) }
func (f Format) UnitDivSat(a, b uint64) uint64            { return UnitDivSat(f, a, b) }
func (f Format) UnitRecipSat(a uint64) uint64             { return UnitRecipSat(f, a) }
func (f Format) LogOffsetAdd(a, b uint64) OpResult        { return LogOffsetAdd(f, a, b) }
func (f Format) LogOffsetSub(a, b uint64) OpResult        { return LogOffsetSub(f, a, b) }
func (f Format) LogOffsetAddSat(a, b uint64) uint64       { return LogOffsetAddSat(f, a, b) }
func (f Format) LogOffsetSubSat(a, b uint64) uint64       { return LogOffsetSubSat(f, a, b) }
func (f Format) LogOffsetNeg(a uint64) uint64             { return f.SbpNeg(a) }
func (f Format) KleinMirror(w uint64, fs, fu bool) uint64 { return KleinMirror(f, w, fs, fu) }
func (f Format) Word(bits uint64) Word                    { return Word{Fmt: f, Bits: bits & f.Mask} }

func clampPosRailInv(f Format, target *big.Int, resNeg, inv bool) uint64 {
	var posOut uint64
	if target.Cmp(u64ToBig(f.SmallestPos)) < 0 {
		if inv {
			posOut = f.PosInf
		} else {
			posOut = f.Zero
		}
	} else if target.Cmp(u64ToBig(f.LargestPos)) > 0 {
		if inv {
			posOut = f.Zero
		} else {
			posOut = f.PosInf
		}
	} else {
		posOut = target.Uint64()
	}
	if resNeg {
		return f.SbpNeg(posOut)
	}
	return posOut
}

func clampPosRail(f Format, target *big.Int, resNeg bool) uint64 {
	return clampPosRailInv(f, target, resNeg, f.Base.ScaleNum.Sign() < 0)
}

func mapSentinel(cls WordClass, to Format) (uint64, bool) {
	switch cls {
	case ClassZero:
		return to.Zero, true
	case ClassNegInf:
		return to.NegInf, true
	case ClassPosInf:
		return to.PosInf, true
	case ClassNaN:
		return to.Nan, true
	default:
		return 0, false
	}
}

// ConvertFormat converts a geometric SBP word across formats and bases.
func ConvertFormat(from, to Format, w uint64) uint64 {
	cls := from.Classify(w)
	if sent, ok := mapSentinel(cls, to); ok {
		return sent
	}
	neg := cls == ClassFiniteNeg
	posW := w & from.Mask
	if neg {
		posW = from.SbpNeg(w)
	}
	d := new(big.Int).Sub(u64ToBig(posW), u64ToBig(from.One))
	num := new(big.Int).Mul(d, u64ToBig(to.Rdx))
	num.Mul(num, from.Base.ScaleNum)
	num.Mul(num, to.Base.ScaleDen)
	den := new(big.Int).Mul(u64ToBig(from.Rdx), from.Base.ScaleDen)
	den.Mul(den, to.Base.ScaleNum)
	dTo := RoundHalfAway(num, den)
	if new(big.Int).Abs(dTo).Cmp(big120) > 0 {
		if dTo.Sign() < 0 {
			dTo = new(big.Int).Neg(big120)
		} else {
			dTo = new(big.Int).Set(big120)
		}
	}
	target := new(big.Int).Add(u64ToBig(to.One), dTo)
	return clampPosRail(to, target, neg)
}

// ConvertOffsetFormat converts a virtual-sign-mirror offset word across formats and bases.
func ConvertOffsetFormat(from, to Format, w uint64) uint64 {
	cls := from.Classify(w)
	if sent, ok := mapSentinel(cls, to); ok {
		return sent
	}
	neg := cls == ClassFiniteNeg
	c := w & from.Mask
	var d uint64
	if neg {
		d = (from.Msb - 1) - c
	} else {
		d = c - from.Msb
	}
	if (from.Base.ScaleNum.Sign() < 0) != (to.Base.ScaleNum.Sign() < 0) {
		neg = !neg
	}
	num := new(big.Int).Mul(u64ToBig(d), u64ToBig(to.Rdx))
	num.Mul(num, new(big.Int).Abs(from.Base.ScaleNum))
	num.Mul(num, to.Base.ScaleDen)
	den := new(big.Int).Mul(u64ToBig(from.Rdx), from.Base.ScaleDen)
	den.Mul(den, new(big.Int).Abs(to.Base.ScaleNum))
	dTo := RoundHalfAway(num, den)
	maxD := u64ToBig(to.LargestPos - to.Msb)
	if dTo.Cmp(maxD) > 0 {
		if neg {
			return to.NegInf
		}
		return to.PosInf
	}
	if neg {
		return (to.Msb - 1) - dTo.Uint64()
	}
	return to.Msb + dTo.Uint64()
}
