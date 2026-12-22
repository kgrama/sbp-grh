// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

// ============================================================================
// LAYER 1: POLAR, GRAY, REBASE & COMPLEX CYLINDERS (N01-N08)
// ============================================================================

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
