// Package sbp implements the SBP 4-to-64-bit Number System SDK (Go 1.22+).
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
// and cylinder layers (P00-P03e, P06, P85, P88), derived from the Rocq/Coq 9.1.1 engine.
//
// Zero external dependencies (standard library only). Uses uint64 words and math/big.Int intermediates.
package sbp

import (
	"fmt"
	"math"
	"math/big"
)

// Preset identifies one of the 7 fixed SBP word layouts (4..64 bits).
type Preset int

const (
	SBP4 Preset = iota
	SBP6
	SBP8
	SBP16
	SBP32
	SBP48
	SBP64
)

// AllPresets lists all 7 presets in ascending width order.
var AllPresets = [7]Preset{SBP4, SBP6, SBP8, SBP16, SBP32, SBP48, SBP64}

// PresetFromName parses a canonical preset name such as "SBP32".
func PresetFromName(s string) (Preset, bool) {
	switch s {
	case "SBP4":
		return SBP4, true
	case "SBP6":
		return SBP6, true
	case "SBP8":
		return SBP8, true
	case "SBP16":
		return SBP16, true
	case "SBP32":
		return SBP32, true
	case "SBP48":
		return SBP48, true
	case "SBP64":
		return SBP64, true
	default:
		return SBP4, false
	}
}

// WordClass classifies an SBP code along the unsigned code line.
type WordClass int

const (
	ClassZero WordClass = iota
	ClassNegInf
	ClassFiniteNeg
	ClassFinitePos
	ClassPosInf
	ClassNaN
)

// Base stores a reduced exact rational approximation to ln(B) plus a cached float64 value.
// ScaleNum and ScaleDen are treated as immutable; helpers always allocate fresh *big.Int values.
type Base struct {
	Name     string
	ScaleNum *big.Int
	ScaleDen *big.Int
	LnBase   float64
}

// MakeBase constructs a normalized Base from int64 rational components.
func MakeBase(name string, num, den int64, lnBase float64) Base {
	return NormalizeBase(Base{
		Name:     name,
		ScaleNum: big.NewInt(num),
		ScaleDen: big.NewInt(den),
		LnBase:   lnBase,
	})
}

var (
	BaseE          = MakeBase("e", 1, 1, 1.0)
	Base2          = MakeBase("2", 693147180559945, 1000000000000000, math.Ln2)
	Base10         = MakeBase("10", 2302585092994046, 1000000000000000, math.Ln10)
	BasePi         = MakeBase("pi", 1144729885849400, 1000000000000000, 1.1447298858494002)
	BasePhi        = MakeBase("phi", 481211825059603, 1000000000000000, 0.48121182505960347)
	BaseSqrt2      = MakeBase("sqrt2", 346573590279973, 1000000000000000, math.Ln2*0.5)
	BaseSilver     = MakeBase("silver", 881373587019543, 1000000000000000, 0.881373587019543)
	BasePlastic    = MakeBase("plastic", 281199574322962, 1000000000000000, 0.28119957432296185)
	BaseTribonacci = MakeBase("tribonacci", 609377863435976, 1000000000000000, 0.6093778634359762)
	BaseLightMs    = MakeBase("light_ms", 1261084567063196, 100000000000000, 12.610845670631964)
	BaseAvogadro   = MakeBase("avogadro", 5475479100511505, 100000000000000, 54.75479100511505)
	BaseInvAlpha   = MakeBase("inv_alpha", 4920243658572688, 1000000000000000, 4.920243658572688)
	BaseAlpha      = MakeBase("alpha", -4920243658572688, 1000000000000000, -4.920243658572688)
)

// AllBases lists all 13 canonical P06 bases.
var AllBases = [13]Base{
	BaseE, Base2, Base10, BasePi, BasePhi, BaseSqrt2,
	BaseSilver, BasePlastic, BaseTribonacci, BaseLightMs,
	BaseAvogadro, BaseInvAlpha, BaseAlpha,
}

func cloneBig(x *big.Int) *big.Int {
	if x == nil {
		return big.NewInt(0)
	}
	return new(big.Int).Set(x)
}

func bigEBase() Base {
	return Base{
		Name:     "e",
		ScaleNum: big.NewInt(1),
		ScaleDen: big.NewInt(1),
		LnBase:   1.0,
	}
}

func u64Mask(bits uint8) uint64 {
	if bits >= 64 {
		return math.MaxUint64
	}
	return (uint64(1) << bits) - 1
}

// NormalizeBase reduces scale_num/scale_den to lowest terms with scale_den > 0.
// On ScaleDen == nil or 0, returns a fresh copy of BaseE (matching C11, Rust, Java).
func NormalizeBase(base Base) Base {
	if base.ScaleDen == nil || base.ScaleDen.Sign() == 0 {
		out := bigEBase()
		if base.Name != "" {
			out.Name = base.Name
		}
		return out
	}
	num := cloneBig(base.ScaleNum)
	den := cloneBig(base.ScaleDen)
	if den.Sign() < 0 {
		num.Neg(num)
		den.Neg(den)
	}
	absNum := new(big.Int).Abs(num)
	g := new(big.Int).GCD(nil, nil, absNum, den)
	if g.Cmp(bigOne) > 0 {
		num.Quo(num, g)
		den.Quo(den, g)
	}
	lnB := base.LnBase
	if lnB == 0.0 && num.Sign() != 0 {
		nf, _ := new(big.Float).SetInt(num).Float64()
		df, _ := new(big.Float).SetInt(den).Float64()
		lnB = nf / df
	}
	name := base.Name
	if name == "" {
		name = "generic"
	}
	return Base{
		Name:     name,
		ScaleNum: num,
		ScaleDen: den,
		LnBase:   lnB,
	}
}

// ScaleBase computes B -> B^k for k > 1 without mutating base.
func ScaleBase(base Base, k uint64) Base {
	b := NormalizeBase(base)
	if k <= 1 {
		return b
	}
	kb := new(big.Int).SetUint64(k)
	num := new(big.Int).Mul(b.ScaleNum, kb)
	return NormalizeBase(Base{
		Name:     fmt.Sprintf("%s^%d", b.Name, k),
		ScaleNum: num,
		ScaleDen: cloneBig(b.ScaleDen),
		LnBase:   b.LnBase * float64(k),
	})
}

var (
	bigZero = big.NewInt(0)
	bigOne  = big.NewInt(1)
	bigTwo  = big.NewInt(2)
	big64   = new(big.Int).Lsh(big.NewInt(1), 64)
	big120  = new(big.Int).Lsh(big.NewInt(1), 120)
	ln2Full = math.Log(2.0)
)

// FloorDiv performs exact Rocq Z.div floor division (toward -infinity).
func FloorDiv(num, den *big.Int) *big.Int {
	if den == nil || den.Sign() == 0 {
		panic("sbp: division by zero")
	}
	n := cloneBig(num)
	d := cloneBig(den)
	if d.Sign() < 0 {
		n.Neg(n)
		d.Neg(d)
	}
	q, r := new(big.Int).QuoRem(n, d, new(big.Int))
	if r.Sign() < 0 {
		q.Sub(q, bigOne)
	}
	return q
}

// RoundHalfAway performs symmetric round-half-away-from-zero rational rounding.
func RoundHalfAway(num, den *big.Int) *big.Int {
	if den == nil || den.Sign() == 0 {
		panic("sbp: division by zero")
	}
	n := cloneBig(num)
	d := cloneBig(den)
	if d.Sign() < 0 {
		n.Neg(n)
		d.Neg(d)
	}
	neg := n.Sign() < 0
	an := new(big.Int).Abs(n)
	q, r := new(big.Int).QuoRem(an, d, new(big.Int))
	if new(big.Int).Lsh(r, 1).Cmp(d) >= 0 {
		q.Add(q, bigOne)
	}
	if neg {
		q.Neg(q)
	}
	return q
}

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
		name  string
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

func (f Format) UnitMul(a, b uint64) OpResult         { return UnitMul(f, a, b) }
func (f Format) UnitDiv(a, b uint64) OpResult         { return UnitDiv(f, a, b) }
func (f Format) UnitRecip(a uint64) OpResult          { return UnitRecip(f, a) }
func (f Format) UnitMulSat(a, b uint64) uint64        { return UnitMulSat(f, a, b) }
func (f Format) UnitDivSat(a, b uint64) uint64        { return UnitDivSat(f, a, b) }
func (f Format) UnitRecipSat(a uint64) uint64         { return UnitRecipSat(f, a) }
func (f Format) LogOffsetAdd(a, b uint64) OpResult    { return LogOffsetAdd(f, a, b) }
func (f Format) LogOffsetSub(a, b uint64) OpResult    { return LogOffsetSub(f, a, b) }
func (f Format) LogOffsetAddSat(a, b uint64) uint64   { return LogOffsetAddSat(f, a, b) }
func (f Format) LogOffsetSubSat(a, b uint64) uint64   { return LogOffsetSubSat(f, a, b) }
func (f Format) LogOffsetNeg(a uint64) uint64         { return f.SbpNeg(a) }
func (f Format) KleinMirror(w uint64, fs, fu bool) uint64 { return KleinMirror(f, w, fs, fu) }
func (f Format) Word(bits uint64) Word                { return Word{Fmt: f, Bits: bits & f.Mask} }

func u64ToBig(x uint64) *big.Int { return new(big.Int).SetUint64(x) }

func clampPosRail(f Format, target *big.Int, resNeg bool) uint64 {
	inv := f.Base.ScaleNum.Sign() < 0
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

func recoverPosDisp(f Format, d *big.Int, resNeg bool) OpResult {
	rawPos := new(big.Int).Add(u64ToBig(f.One), d)
	if rawPos.Cmp(u64ToBig(f.SmallestPos)) >= 0 && rawPos.Cmp(u64ToBig(f.LargestPos)) <= 0 {
		out := rawPos.Uint64()
		if resNeg {
			out = f.SbpNeg(out)
		}
		return makeOpResult(f, out, 1)
	}
	var maxD *big.Int
	if d.Sign() > 0 {
		maxD = u64ToBig(f.LargestPos - f.One)
	} else {
		maxD = u64ToBig(f.One - f.SmallestPos)
	}
	ad := new(big.Int).Abs(d)
	kBig := new(big.Int).Add(ad, maxD)
	kBig.Sub(kBig, bigOne)
	kBig.Quo(kBig, maxD)
	k := kBig.Uint64()
	dReb := RoundHalfAway(d, kBig)
	outFmt := f.Scaled(k)
	posW := new(big.Int).Add(u64ToBig(outFmt.One), dReb).Uint64()
	outW := posW
	if resNeg {
		outW = outFmt.SbpNeg(posW)
	}
	return makeOpResult(outFmt, outW, k)
}

// ============================================================================
// 2. CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
// ============================================================================

func LineAdd(m, p, q *big.Int) *big.Int {
	r := new(big.Int).Add(p, q)
	return r.Sub(r, m)
}

func LineSub(m, p, q *big.Int) *big.Int {
	r := new(big.Int).Sub(p, q)
	return r.Add(r, m)
}

func LineReflect(m, p *big.Int) *big.Int {
	r := new(big.Int).Lsh(m, 1)
	return r.Sub(r, p)
}

func LineScale(m *big.Int, n uint64, p *big.Int) *big.Int {
	nb := new(big.Int).SetUint64(n)
	nm1 := new(big.Int).Sub(nb, bigOne)
	return new(big.Int).Sub(new(big.Int).Mul(nb, p), new(big.Int).Mul(nm1, m))
}

func LineRemap(m *big.Int, f func(*big.Int) *big.Int, p *big.Int) *big.Int {
	return new(big.Int).Add(m, f(new(big.Int).Sub(p, m)))
}

func LineIntegrate(p, k *big.Int) *big.Int {
	return new(big.Int).Add(p, k)
}

func LineSum(ds []int64) *big.Int {
	acc := big.NewInt(0)
	for _, d := range ds {
		acc.Add(acc, big.NewInt(d))
	}
	return acc
}

func HetProd(ma, mb, a1, b1, a2, b2 *big.Int) (*big.Int, *big.Int) {
	return LineAdd(ma, a1, a2), LineAdd(mb, b1, b2)
}

func HetSum(m *big.Int, remap func(*big.Int) *big.Int, a, b *big.Int) *big.Int {
	return LineAdd(m, a, LineRemap(m, remap, b))
}

func ModEuc(a, n *big.Int) *big.Int {
	return new(big.Int).Mod(a, n)
}

func LineAddMod(m, n, p, q *big.Int) uint64 {
	return ModEuc(LineAdd(m, p, q), n).Uint64()
}

func LineSubMod(m, n, p, q *big.Int) uint64 {
	return ModEuc(LineSub(m, p, q), n).Uint64()
}

func LineReflectMod(m, n, p *big.Int) uint64 {
	return ModEuc(LineReflect(m, p), n).Uint64()
}

func LineAddU32(m, mask, p, q uint32) uint32  { return (p + q - m) & mask }
func LineSubU32(m, mask, p, q uint32) uint32  { return (p - q + m) & mask }
func LineReflectU32(m, mask, p uint32) uint32 { return (2*m - p) & mask }
func LineAddU64(m, mask, p, q uint64) uint64  { return (p + q - m) & mask }
func LineSubU64(m, mask, p, q uint64) uint64  { return (p - q + m) & mask }
func LineReflectU64(m, mask, p uint64) uint64 { return (2*m - p) & mask }

func WlineAdd(bits uint8, m, a, b uint64) uint64 {
	if bits < 32 {
		return uint64(LineAddU32(uint32(m), (uint32(1)<<bits)-1, uint32(a), uint32(b)))
	}
	if bits < 64 {
		return LineAddU64(m, (uint64(1)<<bits)-1, a, b)
	}
	return LineAddMod(u64ToBig(m), big64, u64ToBig(a), u64ToBig(b))
}

func WlineSub(bits uint8, m, a, b uint64) uint64 {
	if bits < 32 {
		return uint64(LineSubU32(uint32(m), (uint32(1)<<bits)-1, uint32(a), uint32(b)))
	}
	if bits < 64 {
		return LineSubU64(m, (uint64(1)<<bits)-1, a, b)
	}
	return LineSubMod(u64ToBig(m), big64, u64ToBig(a), u64ToBig(b))
}

func WlineReflect(bits uint8, m, a uint64) uint64 {
	if bits < 32 {
		return uint64(LineReflectU32(uint32(m), (uint32(1)<<bits)-1, uint32(a)))
	}
	if bits < 64 {
		return LineReflectU64(m, (uint64(1)<<bits)-1, a)
	}
	return LineReflectMod(u64ToBig(m), big64, u64ToBig(a))
}

func LineAddU32N(m, mask uint32, a, b, out []uint32) {
	for i := range out {
		out[i] = (a[i] + b[i] - m) & mask
	}
}

func LineSubU32N(m, mask uint32, a, b, out []uint32) {
	for i := range out {
		out[i] = (a[i] - b[i] + m) & mask
	}
}

func LineAddU64N(m, mask uint64, a, b, out []uint64) {
	for i := range out {
		out[i] = (a[i] + b[i] - m) & mask
	}
}

func LineSubU64N(m, mask uint64, a, b, out []uint64) {
	for i := range out {
		out[i] = (a[i] - b[i] + m) & mask
	}
}

// Signed geometric unit-offset arithmetic (mirror = One)

func UnitMul(f Format, a, b uint64) OpResult {
	A, B := a&f.Mask, b&f.Mask
	if A == f.Nan || B == f.Nan {
		return makeOpResult(f, f.Nan, 1)
	}
	aInf := A == f.PosInf || A == f.NegInf
	bInf := B == f.PosInf || B == f.NegInf
	aZ, bZ := A == f.Zero, B == f.Zero
	if (aZ && bInf) || (aInf && bZ) {
		return makeOpResult(f, f.Nan, 1)
	}
	if aZ || bZ {
		return makeOpResult(f, f.Zero, 1)
	}
	negA, negB := A < f.Msb, B < f.Msb
	resNeg := negA != negB
	if aInf || bInf {
		if resNeg {
			return makeOpResult(f, f.NegInf, 1)
		}
		return makeOpResult(f, f.PosInf, 1)
	}
	posA, posB := A, B
	if negA {
		posA = f.SbpNeg(A)
	}
	if negB {
		posB = f.SbpNeg(B)
	}
	one := u64ToBig(f.One)
	dSum := new(big.Int).Add(
		new(big.Int).Sub(u64ToBig(posA), one),
		new(big.Int).Sub(u64ToBig(posB), one),
	)
	return recoverPosDisp(f, dSum, resNeg)
}

func UnitMulSat(f Format, a, b uint64) uint64 {
	A, B := a&f.Mask, b&f.Mask
	if A == f.Nan || B == f.Nan {
		return f.Nan
	}
	aInf := A == f.PosInf || A == f.NegInf
	bInf := B == f.PosInf || B == f.NegInf
	aZ, bZ := A == f.Zero, B == f.Zero
	if (aZ && bInf) || (aInf && bZ) {
		return f.Nan
	}
	if aZ || bZ {
		return f.Zero
	}
	negA, negB := A < f.Msb, B < f.Msb
	resNeg := negA != negB
	if aInf || bInf {
		if resNeg {
			return f.NegInf
		}
		return f.PosInf
	}
	posA, posB := A, B
	if negA {
		posA = f.SbpNeg(A)
	}
	if negB {
		posB = f.SbpNeg(B)
	}
	one := u64ToBig(f.One)
	target := new(big.Int).Add(one, new(big.Int).Sub(u64ToBig(posA), one))
	target.Add(target, new(big.Int).Sub(u64ToBig(posB), one))
	return clampPosRail(f, target, resNeg)
}

func UnitDiv(f Format, a, b uint64) OpResult {
	A, B := a&f.Mask, b&f.Mask
	if A == f.Nan || B == f.Nan {
		return makeOpResult(f, f.Nan, 1)
	}
	aInf := A == f.PosInf || A == f.NegInf
	bInf := B == f.PosInf || B == f.NegInf
	aZ, bZ := A == f.Zero, B == f.Zero
	if (aZ && bZ) || (aInf && bInf) {
		return makeOpResult(f, f.Nan, 1)
	}
	if bZ {
		if A < f.Msb {
			return makeOpResult(f, f.NegInf, 1)
		}
		return makeOpResult(f, f.PosInf, 1)
	}
	if aZ || bInf {
		return makeOpResult(f, f.Zero, 1)
	}
	negA, negB := A < f.Msb, B < f.Msb
	resNeg := negA != negB
	if aInf {
		if resNeg {
			return makeOpResult(f, f.NegInf, 1)
		}
		return makeOpResult(f, f.PosInf, 1)
	}
	posA, posB := A, B
	if negA {
		posA = f.SbpNeg(A)
	}
	if negB {
		posB = f.SbpNeg(B)
	}
	one := u64ToBig(f.One)
	dDiff := new(big.Int).Sub(
		new(big.Int).Sub(u64ToBig(posA), one),
		new(big.Int).Sub(u64ToBig(posB), one),
	)
	return recoverPosDisp(f, dDiff, resNeg)
}

func UnitDivSat(f Format, a, b uint64) uint64 {
	A, B := a&f.Mask, b&f.Mask
	if A == f.Nan || B == f.Nan {
		return f.Nan
	}
	aInf := A == f.PosInf || A == f.NegInf
	bInf := B == f.PosInf || B == f.NegInf
	aZ, bZ := A == f.Zero, B == f.Zero
	if (aZ && bZ) || (aInf && bInf) {
		return f.Nan
	}
	if bZ {
		if A < f.Msb {
			return f.NegInf
		}
		return f.PosInf
	}
	if aZ || bInf {
		return f.Zero
	}
	negA, negB := A < f.Msb, B < f.Msb
	resNeg := negA != negB
	if aInf {
		if resNeg {
			return f.NegInf
		}
		return f.PosInf
	}
	posA, posB := A, B
	if negA {
		posA = f.SbpNeg(A)
	}
	if negB {
		posB = f.SbpNeg(B)
	}
	one := u64ToBig(f.One)
	target := new(big.Int).Add(one, new(big.Int).Sub(u64ToBig(posA), one))
	target.Sub(target, new(big.Int).Sub(u64ToBig(posB), one))
	return clampPosRail(f, target, resNeg)
}

func UnitRecip(f Format, a uint64) OpResult  { return UnitDiv(f, f.One, a) }
func UnitRecipSat(f Format, a uint64) uint64 { return UnitDivSat(f, f.One, a) }

// Virtual sign-mirror offset ops (P00F.vadd across mp_pos=MSB, mp_neg=MSB-1)

func LogOffsetAdd(f Format, a, b uint64) OpResult {
	A, B := a&f.Mask, b&f.Mask
	if A == f.Nan || B == f.Nan {
		return makeOpResult(f, f.Nan, 1)
	}
	aInf := A == f.PosInf || A == f.NegInf
	bInf := B == f.PosInf || B == f.NegInf
	if aInf && bInf {
		if A == B {
			return makeOpResult(f, A, 1)
		}
		return makeOpResult(f, f.Nan, 1)
	}
	if aInf {
		return makeOpResult(f, A, 1)
	}
	if bInf {
		return makeOpResult(f, B, 1)
	}
	if A == f.Zero {
		return makeOpResult(f, B, 1)
	}
	if B == f.Zero {
		return makeOpResult(f, A, 1)
	}
	if B == f.SbpNeg(A) {
		return makeOpResult(f, f.Zero, 1)
	}

	mpPos := u64ToBig(f.Msb)
	mpNeg := u64ToBig(f.Msb - 1)
	negA, negB := A < f.Msb, B < f.Msb
	var da, db *big.Int
	if negA {
		da = new(big.Int).Sub(mpNeg, u64ToBig(A))
	} else {
		da = new(big.Int).Sub(u64ToBig(A), mpPos)
	}
	if negB {
		db = new(big.Int).Sub(mpNeg, u64ToBig(B))
	} else {
		db = new(big.Int).Sub(u64ToBig(B), mpPos)
	}

	var resNeg bool
	var dRes *big.Int
	if negA == negB {
		resNeg = negA
		dRes = new(big.Int).Add(da, db)
	} else if da.Cmp(db) > 0 {
		resNeg = negA
		dRes = new(big.Int).Sub(da, db)
	} else {
		resNeg = negB
		dRes = new(big.Int).Sub(db, da)
	}

	maxD := u64ToBig(f.LargestPos - f.Msb)
	if dRes.Cmp(maxD) <= 0 {
		var w uint64
		if resNeg {
			w = (f.Msb - 1) - dRes.Uint64()
		} else {
			w = f.Msb + dRes.Uint64()
		}
		return makeOpResult(f, w, 1)
	}
	kBig := new(big.Int).Add(dRes, maxD)
	kBig.Sub(kBig, bigOne)
	kBig.Quo(kBig, maxD)
	k := kBig.Uint64()
	dReb := RoundHalfAway(dRes, kBig).Uint64()
	outFmt := f.Scaled(k)
	var w uint64
	if resNeg {
		w = (f.Msb - 1) - dReb
	} else {
		w = f.Msb + dReb
	}
	return makeOpResult(outFmt, w, k)
}

func LogOffsetAddSat(f Format, a, b uint64) uint64 {
	A, B := a&f.Mask, b&f.Mask
	if A == f.Nan || B == f.Nan {
		return f.Nan
	}
	aInf := A == f.PosInf || A == f.NegInf
	bInf := B == f.PosInf || B == f.NegInf
	if aInf && bInf {
		if A == B {
			return A
		}
		return f.Nan
	}
	if aInf {
		return A
	}
	if bInf {
		return B
	}
	if A == f.Zero {
		return B
	}
	if B == f.Zero {
		return A
	}
	if B == f.SbpNeg(A) {
		return f.Zero
	}
	mpPos := u64ToBig(f.Msb)
	mpNeg := u64ToBig(f.Msb - 1)
	negA, negB := A < f.Msb, B < f.Msb
	var da, db *big.Int
	if negA {
		da = new(big.Int).Sub(mpNeg, u64ToBig(A))
	} else {
		da = new(big.Int).Sub(u64ToBig(A), mpPos)
	}
	if negB {
		db = new(big.Int).Sub(mpNeg, u64ToBig(B))
	} else {
		db = new(big.Int).Sub(u64ToBig(B), mpPos)
	}
	var resNeg bool
	var dRes *big.Int
	if negA == negB {
		resNeg = negA
		dRes = new(big.Int).Add(da, db)
	} else if da.Cmp(db) > 0 {
		resNeg = negA
		dRes = new(big.Int).Sub(da, db)
	} else {
		resNeg = negB
		dRes = new(big.Int).Sub(db, da)
	}
	maxD := u64ToBig(f.LargestPos - f.Msb)
	if dRes.Cmp(maxD) > 0 {
		if resNeg {
			return f.NegInf
		}
		return f.PosInf
	}
	if resNeg {
		return (f.Msb - 1) - dRes.Uint64()
	}
	return f.Msb + dRes.Uint64()
}

func LogOffsetNeg(f Format, a uint64) uint64         { return f.SbpNeg(a) }
func LogOffsetSub(f Format, a, b uint64) OpResult    { return LogOffsetAdd(f, a, f.SbpNeg(b)) }
func LogOffsetSubSat(f Format, a, b uint64) uint64   { return LogOffsetAddSat(f, a, f.SbpNeg(b)) }

// RebaseWord transports p around mirror m using exact Rocq Z.div (FloorDiv).
func RebaseWord(m, p *big.Int, fromBase, toBase Base) *big.Int {
	num := new(big.Int).Mul(fromBase.ScaleNum, toBase.ScaleDen)
	den := new(big.Int).Mul(fromBase.ScaleDen, toBase.ScaleNum)
	return LineRemap(m, func(d *big.Int) *big.Int {
		return FloorDiv(new(big.Int).Mul(d, num), den)
	}, p)
}

func OverflowRecoverOp(f Format, m, raw, lo, hi *big.Int) RecoverResult {
	if raw.Cmp(lo) >= 0 && raw.Cmp(hi) <= 0 {
		return makeOpResult(f, raw.Uint64(), 1)
	}
	d := new(big.Int).Sub(raw, m)
	var maxD *big.Int
	if d.Sign() > 0 {
		maxD = new(big.Int).Sub(hi, m)
	} else {
		maxD = new(big.Int).Sub(m, lo)
	}
	ad := new(big.Int).Abs(d)
	kBig := new(big.Int).Add(ad, maxD)
	kBig.Sub(kBig, bigOne)
	kBig.Quo(kBig, maxD)
	k := kBig.Uint64()
	w := new(big.Int).Add(m, RoundHalfAway(d, kBig)).Uint64()
	return makeOpResult(f.Scaled(k), w, k)
}

func OverflowRecoverAdd(f Format, m *big.Int, a, b uint64) RecoverResult {
	lo := u64ToBig(f.LargestNeg)
	if m.Cmp(u64ToBig(f.Msb)) >= 0 {
		lo = u64ToBig(f.SmallestPos)
	}
	return OverflowRecoverOp(f, m, LineAdd(m, u64ToBig(a), u64ToBig(b)), lo, u64ToBig(f.LargestPos))
}

func OverflowRecoverSub(f Format, m *big.Int, a, b uint64) RecoverResult {
	lo := u64ToBig(f.LargestNeg)
	if m.Cmp(u64ToBig(f.Msb)) >= 0 {
		lo = u64ToBig(f.SmallestPos)
	}
	return OverflowRecoverOp(f, m, LineSub(m, u64ToBig(a), u64ToBig(b)), lo, u64ToBig(f.LargestPos))
}

// ============================================================================
// 2b. FLUENT AUTO-REBASING & FORMAT-ALIGNING VALUE TYPES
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

func alignGeo(lhs, rhs Word) (Format, uint64, uint64) {
	if sameFormatScale(lhs.Fmt, rhs.Fmt) {
		return lhs.Fmt, lhs.Bits & lhs.Fmt.Mask, rhs.Bits & rhs.Fmt.Mask
	}
	cf := chooseWiderFormat(lhs.Fmt, rhs.Fmt)
	a := lhs.Bits & lhs.Fmt.Mask
	if !sameFormatScale(lhs.Fmt, cf) {
		a = ConvertFormat(lhs.Fmt, cf, a)
	}
	b := rhs.Bits & rhs.Fmt.Mask
	if !sameFormatScale(rhs.Fmt, cf) {
		b = ConvertFormat(rhs.Fmt, cf, b)
	}
	return cf, a, b
}

func alignOff(lhs, rhs Word) (Format, uint64, uint64) {
	if sameFormatScale(lhs.Fmt, rhs.Fmt) {
		return lhs.Fmt, lhs.Bits & lhs.Fmt.Mask, rhs.Bits & rhs.Fmt.Mask
	}
	cf := chooseWiderFormat(lhs.Fmt, rhs.Fmt)
	a := lhs.Bits & lhs.Fmt.Mask
	if !sameFormatScale(lhs.Fmt, cf) {
		a = ConvertOffsetFormat(lhs.Fmt, cf, a)
	}
	b := rhs.Bits & rhs.Fmt.Mask
	if !sameFormatScale(rhs.Fmt, cf) {
		b = ConvertOffsetFormat(rhs.Fmt, cf, b)
	}
	return cf, a, b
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

func (w Word) Equals(other Word) bool {
	_, a, b := alignGeo(w, other)
	return a == b
}

// Polar represents a code-anchored polar cylinder word (L_rho x S^1_theta).
type Polar struct {
	Wr   uint8
	Wt   uint8
	Bits uint64
}

func NewPolar(wr, wt uint8, rho, theta uint64) Polar {
	return Polar{Wr: wr, Wt: wt, Bits: PolarPack(wr, wt, rho, theta)}
}

func (p Polar) Unpack() (uint64, uint64) { return PolarUnpack(p.Wr, p.Wt, p.Bits) }
func (p Polar) Mul(rhs Polar) Polar      { return Polar{p.Wr, p.Wt, PolarMul(p.Wr, p.Wt, p.Bits, rhs.Bits)} }
func (p Polar) Div(rhs Polar) Polar      { return Polar{p.Wr, p.Wt, PolarDiv(p.Wr, p.Wt, p.Bits, rhs.Bits)} }
func (p Polar) Add(rhs Polar) Polar      { return Polar{p.Wr, p.Wt, PolarAdd(p.Wr, p.Wt, p.Bits, rhs.Bits)} }
func (p Polar) Sub(rhs Polar) Polar      { return Polar{p.Wr, p.Wt, PolarSub(p.Wr, p.Wt, p.Bits, rhs.Bits)} }
func (p Polar) Neg() Polar               { return Polar{p.Wr, p.Wt, PolarNeg(p.Wr, p.Wt, p.Bits)} }
func (p Polar) Conj() Polar              { return Polar{p.Wr, p.Wt, PolarConj(p.Wr, p.Wt, p.Bits)} }
func (p Polar) Recip() Polar             { return Polar{p.Wr, p.Wt, PolarRecip(p.Wr, p.Wt, p.Bits)} }
func (p Polar) Rot90() Polar             { return Polar{p.Wr, p.Wt, PolarRot90(p.Wr, p.Wt, p.Bits)} }

// ============================================================================
// 3. LAYER 1: POLAR, GRAY, REBASE & COMPLEX CYLINDERS (N01-N08)
// ============================================================================

func GrayEncode(x uint64) uint64 { return x ^ (x >> 1) }

func GrayDecode(g uint64) uint64 {
	x := g
	for g >>= 1; g > 0; g >>= 1 {
		x ^= g
	}
	return x
}

func GrayLineAdd(m, ga, gb uint64) uint64 {
	return GrayEncode(LineAdd(u64ToBig(m), u64ToBig(GrayDecode(ga)), u64ToBig(GrayDecode(gb))).Uint64())
}

func GrayLineSub(m, ga, gb uint64) uint64 {
	return GrayEncode(LineSub(u64ToBig(m), u64ToBig(GrayDecode(ga)), u64ToBig(GrayDecode(gb))).Uint64())
}

func KleinMirror(f Format, w uint64, flipSign, flipUnit bool) uint64 {
	c := w & f.Mask
	if flipSign {
		c ^= f.Mask
	}
	if flipUnit {
		c ^= f.Msb - 1
	}
	return c
}

func PolarPack(wr, wt uint8, rho, theta uint64) uint64 {
	return ((rho & u64Mask(wr)) << wt) | (theta & u64Mask(wt))
}

func PolarUnpack(wr, wt uint8, w uint64) (uint64, uint64) {
	return (w >> wt) & u64Mask(wr), w & u64Mask(wt)
}

func PolarMul(wr, wt uint8, w1, w2 uint64) uint64 {
	r1, t1 := PolarUnpack(wr, wt, w1)
	r2, t2 := PolarUnpack(wr, wt, w2)
	return PolarPack(wr, wt, WlineAdd(wr, uint64(1)<<(wr-1), r1, r2), WlineAdd(wt, 0, t1, t2))
}

func PolarDiv(wr, wt uint8, w1, w2 uint64) uint64 {
	r1, t1 := PolarUnpack(wr, wt, w1)
	r2, t2 := PolarUnpack(wr, wt, w2)
	return PolarPack(wr, wt, WlineSub(wr, uint64(1)<<(wr-1), r1, r2), WlineSub(wt, 0, t1, t2))
}

func PolarAdd(wr, wt uint8, w1, w2 uint64) uint64 {
	r1, t1 := PolarUnpack(wr, wt, w1)
	r2, t2 := PolarUnpack(wr, wt, w2)
	return PolarPack(wr, wt, WlineAdd(wr, 0, r1, r2), WlineAdd(wt, 0, t1, t2))
}

func PolarSub(wr, wt uint8, w1, w2 uint64) uint64 {
	r1, t1 := PolarUnpack(wr, wt, w1)
	r2, t2 := PolarUnpack(wr, wt, w2)
	return PolarPack(wr, wt, WlineSub(wr, 0, r1, r2), WlineSub(wt, 0, t1, t2))
}

func PolarConj(wr, wt uint8, w uint64) uint64 {
	r, t := PolarUnpack(wr, wt, w)
	return PolarPack(wr, wt, r, WlineReflect(wt, 0, t))
}

func PolarRecip(wr, wt uint8, w uint64) uint64 {
	r, t := PolarUnpack(wr, wt, w)
	mr := uint64(1) << (wr - 1)
	return PolarPack(wr, wt, WlineReflect(wr, mr, r), WlineReflect(wt, 0, t))
}

func PolarNeg(wr, wt uint8, w uint64) uint64 {
	r, t := PolarUnpack(wr, wt, w)
	return PolarPack(wr, wt, r, t^(uint64(1)<<(wt-1)))
}

func PolarRot90(wr, wt uint8, w uint64) uint64 {
	r, t := PolarUnpack(wr, wt, w)
	return PolarPack(wr, wt, r, WlineAdd(wt, 0, t, uint64(1)<<(wt-2)))
}

// N07 / P00J 0-carry single-word bitwise complex symmetry group (Z2)^3.
func CxRecip(wr, wt uint8, w uint64) uint64 { m := u64Mask(wr + wt); return (w & m) ^ m }
func CxConj(wr, wt uint8, w uint64) uint64  { return (w & u64Mask(wr+wt)) ^ u64Mask(wt) }
func CxRad(wr, wt uint8, w uint64) uint64   { return (w & u64Mask(wr+wt)) ^ (u64Mask(wr) << wt) }
func CxNeg(wr, wt uint8, w uint64) uint64   { return (w & u64Mask(wr+wt)) ^ (uint64(1) << (wt - 1)) }
func CxImag(wr, wt uint8, w uint64) uint64  { return (w & u64Mask(wr+wt)) ^ u64Mask(wt-1) }
func CxRot90(wr, wt uint8, w uint64) uint64 { return PolarRot90(wr, wt, w) }

func ConvertFormat(from, to Format, w uint64) uint64 {
	cls := from.Classify(w)
	switch cls {
	case ClassZero:
		return to.Zero
	case ClassNegInf:
		return to.NegInf
	case ClassPosInf:
		return to.PosInf
	case ClassNaN:
		return to.Nan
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

func ConvertOffsetFormat(from, to Format, w uint64) uint64 {
	cls := from.Classify(w)
	switch cls {
	case ClassZero:
		return to.Zero
	case ClassNegInf:
		return to.NegInf
	case ClassPosInf:
		return to.PosInf
	case ClassNaN:
		return to.Nan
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

func SbpLog10(f Format, w uint64, lnBase float64) float64 {
	cls := f.Classify(w)
	switch cls {
	case ClassZero:
		return math.Inf(-1)
	case ClassNaN:
		return math.NaN()
	case ClassPosInf, ClassNegInf:
		return math.Inf(1)
	}
	posW := w & f.Mask
	if cls == ClassFiniteNeg {
		posW = f.SbpNeg(w)
	}
	d := new(big.Int).Sub(u64ToBig(posW), u64ToBig(f.One))
	rdx := u64ToBig(f.Rdx)
	qIdx, rLin := new(big.Int).QuoRem(d, rdx, new(big.Int))
	baseExp := float64(qIdx.Int64()) + float64(rLin.Int64())/float64(f.Rdx)
	return (lnBase * baseExp) / math.Ln10
}

func SbpLinearOffset(f Format, w uint64, lnBase float64) float64 {
	cls := f.Classify(w)
	switch cls {
	case ClassZero:
		return 0.0
	case ClassNegInf:
		return math.Inf(-1)
	case ClassPosInf:
		return math.Inf(1)
	case ClassNaN:
		return math.NaN()
	}
	c := w & f.Mask
	neg := c < f.Msb
	var d uint64
	if neg {
		d = (f.Msb - 1) - c
	} else {
		d = c - f.Msb
	}
	qIdx := d / f.Rdx
	rLin := d - qIdx*f.Rdx
	mag := lnBase * (float64(qIdx) + float64(rLin)/float64(f.Rdx))
	if neg {
		return -mag
	}
	return mag
}

const (
	sbpLn2Hi = 0.6931471803691238
	sbpLn2Lo = 1.9082149292705877e-10
)

// dekkerTwoProd computes exact product (pHi, pLo) with a*b == pHi + pLo (Veltkamp split 2^27 + 1).
func dekkerTwoProd(a, b float64) (float64, float64) {
	const split = 134217729.0
	p := a * b
	ca := split * a
	ah := ca - (ca - a)
	al := a - ah
	cb := split * b
	bh := cb - (cb - b)
	bl := b - bh
	return p, ((ah*bh - p) + ah*bl + al*bh) + al*bl
}

func SbpToFloat64(f Format, w uint64, lnBase float64) float64 {
	cls := f.Classify(w)
	switch cls {
	case ClassZero:
		return 0.0
	case ClassNegInf:
		return math.Inf(-1)
	case ClassPosInf:
		return math.Inf(1)
	case ClassNaN:
		return math.NaN()
	}
	neg := cls == ClassFiniteNeg
	posW := w & f.Mask
	if neg {
		posW = f.SbpNeg(w)
	}
	d := new(big.Int).Sub(u64ToBig(posW), u64ToBig(f.One))
	rdx := u64ToBig(f.Rdx)
	qIdx, rLin := new(big.Int).QuoRem(d, rdx, new(big.Int))
	qD := float64(qIdx.Int64())
	fracD := float64(rLin.Int64()) / float64(f.Rdx)
	approx := lnBase * (qD + fracD)
	if approx > 710.0 {
		if neg {
			return math.Inf(-1)
		}
		return math.Inf(1)
	}
	if approx < -746.0 {
		return 0.0
	}
	var val float64
	if math.Abs(lnBase-ln2Full) < 1e-16 {
		val = math.Ldexp(math.Exp(fracD*ln2Full), int(qIdx.Int64()))
	} else {
		pHi, pLo := dekkerTwoProd(qD, lnBase)
		b := lnBase * fracD
		total := pHi + (pLo + b)
		kF := math.Floor(total/ln2Full + 0.5)
		rem := ((pHi - kF*sbpLn2Hi) + (pLo - kF*sbpLn2Lo)) + b
		val = math.Ldexp(math.Exp(rem), int(kF))
	}
	if neg {
		return -val
	}
	return val
}

func roundHalfAwayF64(v float64) float64 {
	if v < 0.0 {
		return -math.Floor(-v + 0.5)
	}
	return math.Floor(v + 0.5)
}

func Float64ToSbp(f Format, x, lnBase float64) uint64 {
	if math.IsNaN(x) {
		return f.Nan
	}
	if x == 0.0 {
		return f.Zero
	}
	if math.IsInf(x, 0) {
		if x < 0.0 {
			return f.NegInf
		}
		return f.PosInf
	}
	neg := x < 0.0
	mHalf, exp2 := math.Frexp(math.Abs(x))
	m := mHalf * 2.0
	e := exp2 - 1
	rdxD := float64(f.Rdx)

	var d *big.Int
	if lnBase == 1.0 && f.LinBits >= 32 {
		hi := big.NewInt(int64(math.Round(float64(e) * sbpLn2Hi * 4294967296.0)))
		hi.Lsh(hi, uint(f.LinBits-32))
		loPart := (float64(e)*sbpLn2Lo + math.Log(m)) * rdxD
		d = hi.Add(hi, big.NewInt(int64(roundHalfAwayF64(loPart))))
	} else if math.Abs(lnBase-ln2Full) < 1e-16 {
		loPart := (math.Log(m) / ln2Full) * rdxD
		d = new(big.Int).Mul(big.NewInt(int64(e)), u64ToBig(f.Rdx))
		d.Add(d, big.NewInt(int64(roundHalfAwayF64(loPart))))
	} else {
		lnHi := float64(e) * sbpLn2Hi
		lnLo := float64(e)*sbpLn2Lo + math.Log(m)
		qF := math.Trunc((lnHi + lnLo) / lnBase)
		if math.IsNaN(qF) || math.IsInf(qF, 0) || math.Abs(qF) > 1e18 {
			if neg {
				return f.NegInf
			}
			return f.PosInf
		}
		pHi, pLo := dekkerTwoProd(qF, lnBase)
		rem := ((lnHi - pHi) + lnLo) - pLo
		rawR := (rem / lnBase) * rdxD
		if math.IsNaN(rawR) || math.IsInf(rawR, 0) {
			if neg {
				return f.NegInf
			}
			return f.PosInf
		}
		d = new(big.Int).Mul(big.NewInt(int64(qF)), u64ToBig(f.Rdx))
		d.Add(d, big.NewInt(int64(roundHalfAwayF64(rawR))))
	}

	target := new(big.Int).Add(u64ToBig(f.One), d)
	inv := lnBase < 0.0
	var out uint64
	if target.Cmp(u64ToBig(f.SmallestPos)) < 0 {
		if inv {
			out = f.PosInf
		} else {
			out = f.Zero
		}
	} else if target.Cmp(u64ToBig(f.LargestPos)) > 0 {
		if inv {
			out = f.Zero
		} else {
			out = f.PosInf
		}
	} else {
		out = target.Uint64()
	}
	if neg {
		return f.SbpNeg(out)
	}
	return out
}

func SbpToFloat32(f Format, w uint64, lnBase float64) float32 {
	return float32(SbpToFloat64(f, w, lnBase))
}

func Float32ToSbp(f Format, x float32, lnBase float64) uint64 {
	return Float64ToSbp(f, float64(x), lnBase)
}

func RcylPack(wr, wt, wb uint8, rho, theta, beta uint64) uint64 {
	return ((((rho & u64Mask(wr)) << wt) | (theta & u64Mask(wt))) << wb) | (beta & u64Mask(wb))
}

func RcylUnpack(wr, wt, wb uint8, q uint64) (uint64, uint64, uint64) {
	return (q >> (wt + wb)) & u64Mask(wr), (q >> wb) & u64Mask(wt), q & u64Mask(wb)
}

func Sentinel2Neg(s uint8) uint8 {
	v := s & 3
	if v == 0 || v == 3 {
		return v
	}
	return 3 - v
}

// ============================================================================
// 4. LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26)
// ============================================================================

type KuttakaResult struct {
	Gcd *big.Int
	X   *big.Int
	Y   *big.Int
}

func DecayOscStep(mRho, nRho, nTheta *big.Int, rho, theta, dRho, dTheta uint64) (uint64, uint64) {
	return LineSubMod(mRho, nRho, u64ToBig(rho), u64ToBig(dRho)),
		LineAddMod(bigZero, nTheta, u64ToBig(theta), u64ToBig(dTheta))
}

func GaussRadialDefect(m, x *big.Int) *big.Int {
	d := new(big.Int).Sub(x, m)
	return d.Mul(d, d)
}

func ZpowMod(a int64, k uint64, p int64) int64 {
	pm := big.NewInt(p)
	base := new(big.Int).Mod(big.NewInt(a), pm)
	return new(big.Int).Exp(base, new(big.Int).SetUint64(k), pm).Int64()
}

func Qleg(p, n int64) int8 {
	pm := big.NewInt(p)
	r := new(big.Int).Mod(big.NewInt(n), pm).Int64()
	if r == 0 {
		return 0
	}
	if ZpowMod(r, uint64((p-1)/2), p) == 1 {
		return 1
	}
	return -1
}

// KuttakaGcd implements Aryabhata Kuttaka (signed least-absolute-remainder extended GCD).
// Uses big.Int.Quo (truncation toward zero) to match C11, Rust, Java, and JS bit-for-bit.
func KuttakaGcd(a, b int64) KuttakaResult {
	r0, r1 := big.NewInt(a), big.NewInt(b)
	s0, s1 := big.NewInt(1), big.NewInt(0)
	t0, t1 := big.NewInt(0), big.NewInt(1)
	for r1.Sign() != 0 {
		num := new(big.Int).Lsh(r0, 1)
		if r0.Sign() >= 0 {
			num.Add(num, r1)
		} else {
			num.Sub(num, r1)
		}
		den := new(big.Int).Lsh(r1, 1)
		q := new(big.Int).Quo(num, den)
		r2 := new(big.Int).Sub(r0, new(big.Int).Mul(q, r1))
		s2 := new(big.Int).Sub(s0, new(big.Int).Mul(q, s1))
		t2 := new(big.Int).Sub(t0, new(big.Int).Mul(q, t1))
		r0, r1 = r1, r2
		s0, s1 = s1, s2
		t0, t1 = t1, t2
	}
	if r0.Sign() < 0 {
		r0.Neg(r0)
		s0.Neg(s0)
		t0.Neg(t0)
	}
	return KuttakaResult{Gcd: r0, X: s0, Y: t0}
}

func DivisorConvQleg(p, n int64) int64 {
	var sum int64
	for d := int64(1); d <= n/d; d++ {
		if n%d == 0 {
			sum += int64(Qleg(p, d))
			q := n / d
			if q != d {
				sum += int64(Qleg(p, q))
			}
		}
	}
	return sum
}

func VonMangoldtBase(n int64) int64 {
	if n <= 1 {
		return 1
	}
	for d := int64(2); d <= n/d; d++ {
		if n%d == 0 {
			for n%d == 0 {
				n /= d
			}
			if n == 1 {
				return d
			}
			return 1
		}
	}
	return n
}

func Radical(n int64) int64 {
	if n <= 1 {
		return 1
	}
	rad := int64(1)
	for d := int64(2); d <= n/d; d++ {
		if n%d == 0 {
			rad *= d
			for n%d == 0 {
				n /= d
			}
		}
	}
	if n > 1 {
		rad *= n
	}
	return rad
}

func LatticeCovolume2(a, b, c, d int64) *big.Int {
	ad := new(big.Int).Mul(big.NewInt(a), big.NewInt(d))
	bc := new(big.Int).Mul(big.NewInt(b), big.NewInt(c))
	det := ad.Sub(ad, bc)
	return det.Abs(det)
}

func ModInverse(a, m int64) (int64, bool) {
	k := KuttakaGcd(a, m)
	if k.Gcd.Cmp(bigOne) != 0 {
		return 0, false
	}
	return new(big.Int).Mod(k.X, big.NewInt(m)).Int64(), true
}

func AffineCocycle(m, shift, p *big.Int) *big.Int {
	return LineAdd(m, p, shift)
}

func EisensteinNorm(a, b int64) *big.Int {
	A, B := big.NewInt(a), big.NewInt(b)
	aa := new(big.Int).Mul(A, A)
	ab := new(big.Int).Mul(A, B)
	bb := new(big.Int).Mul(B, B)
	return aa.Sub(aa, ab).Add(aa, bb)
}

func FwhtInplace(a []int64) {
	n := len(a)
	for length := 1; length < n; length <<= 1 {
		for i := 0; i < n; i += length << 1 {
			for j := 0; j < length; j++ {
				u := a[i+j]
				v := a[i+j+length]
				a[i+j] = u + v
				a[i+j+length] = u - v
			}
		}
	}
}

func IdeleNormOffset(m *big.Int, localVals []int64) *big.Int {
	acc := cloneBig(m)
	for _, v := range localVals {
		acc = LineAdd(m, acc, big.NewInt(v))
	}
	return acc
}

// ============================================================================
// 5. LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
// ============================================================================

type FrobChar struct {
	Trace int64
	Det   int64
}

type HyperbolicPairResult struct {
	Pos    *big.Int
	Mirror *big.Int
	Sum    *big.Int
}

type Tensor2x2Invariants struct {
	Trace             *big.Int
	Det               *big.Int
	TraceFreeDiagDiff *big.Int
	OffDiag           *big.Int
}

type HalfSpace struct {
	Coeffs []int64
	Rhs    int64
}

func RebaseIntegral(p0 *big.Int, drives []int64) *big.Int {
	return LineIntegrate(p0, LineSum(drives))
}

func HyperbolicPair(m, p *big.Int) HyperbolicPairResult {
	ref := LineReflect(m, p)
	return HyperbolicPairResult{
		Pos:    cloneBig(p),
		Mirror: ref,
		Sum:    LineAdd(m, p, ref),
	}
}

func EllipticDiscriminant(a, b int64) *big.Int {
	A, B := big.NewInt(a), big.NewInt(b)
	a3 := new(big.Int).Mul(A, A)
	a3.Mul(a3, A)
	a3.Mul(a3, big.NewInt(4))
	b2 := new(big.Int).Mul(B, B)
	b2.Mul(b2, big.NewInt(27))
	sum := a3.Add(a3, b2)
	return sum.Mul(sum, big.NewInt(-16))
}

func ShtukaFrobChar(p, a, b, c, d int64) FrobChar {
	P := big.NewInt(p)
	tr := new(big.Int).Mod(new(big.Int).Add(big.NewInt(a), big.NewInt(d)), P).Int64()
	ad := new(big.Int).Mul(big.NewInt(a), big.NewInt(d))
	bc := new(big.Int).Mul(big.NewInt(b), big.NewInt(c))
	dt := new(big.Int).Mod(ad.Sub(ad, bc), P).Int64()
	return FrobChar{Trace: tr, Det: dt}
}

func DualReadingStep(m, state, target *big.Int) (*big.Int, *big.Int) {
	res := LineSub(m, target, state)
	return LineAdd(m, state, res), res
}

func Tensor2x2(g11, g12, g22 int64) Tensor2x2Invariants {
	a, b, c := big.NewInt(g11), big.NewInt(g12), big.NewInt(g22)
	ac := new(big.Int).Mul(a, c)
	bb := new(big.Int).Mul(b, b)
	return Tensor2x2Invariants{
		Trace:             new(big.Int).Add(a, c),
		Det:               ac.Sub(ac, bb),
		TraceFreeDiagDiff: new(big.Int).Sub(a, c),
		OffDiag:           b,
	}
}

func HalfspaceDefect(coeffs, x []int64, rhs int64) *big.Int {
	dot := big.NewInt(0)
	for i := range coeffs {
		dot.Add(dot, new(big.Int).Mul(big.NewInt(coeffs[i]), big.NewInt(x[i])))
	}
	diff := dot.Sub(dot, big.NewInt(rhs))
	if diff.Sign() > 0 {
		return diff
	}
	return big.NewInt(0)
}

func PolyhedronOk(halfSpaces []HalfSpace, x []int64) bool {
	for _, hs := range halfSpaces {
		if HalfspaceDefect(hs.Coeffs, x, hs.Rhs).Sign() != 0 {
			return false
		}
	}
	return true
}
