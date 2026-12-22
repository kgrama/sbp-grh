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

func u64ToBig(x uint64) *big.Int { return new(big.Int).SetUint64(x) }

func ceilDivBig(num, den *big.Int) *big.Int {
	if num.Sign() == 0 {
		return big.NewInt(0)
	}
	r := new(big.Int).Add(num, den)
	r.Sub(r, bigOne)
	return r.Quo(r, den)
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
