// Package sbpml implements the pure uint32/int32 SBP-ML SDK (zero uint64/int64/float, zero LUTs).
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbpml

const (
	P8_44RMid  uint32 = 8
	P8_44RMax  uint32 = 15
	P8_44RHalf uint32 = 8
	P8_44TMask uint32 = 0x0F

	P8_71RMid  uint32 = 64
	P8_71RMax  uint32 = 127
	P8_71RHalf uint32 = 64

	Sbp8MSB  uint32 = 0x80
	Sbp8One  uint32 = 0xC0
	Sbp8Q    uint32 = 0x20
	Sbp8Mask uint32 = 0xFF

	P16_88RMid  uint32 = 128
	P16_88RMax  uint32 = 255
	P16_88RHalf uint32 = 128
	P16_88TMask uint32 = 0xFF

	Sbp16MSB  uint32 = 0x8000
	Sbp16One  uint32 = 0xC000
	Sbp16Q    uint32 = 0x1000
	Sbp16Mask uint32 = 0xFFFF
)

type Res struct {
	Word uint32
	Beta int32
}

type AdamWState8 struct {
	W, M, V              uint8
	BetaW, BetaM, BetaV  int32
}

type AdamWState16 struct {
	W, M, V              uint16
	BetaW, BetaM, BetaV  int32
}

func P8_44Pack(r, t uint32) uint8  { return uint8(((r & 0x0F) << 4) | (t & 0x0F)) }
func P8_44Rho(w uint8) uint32     { return uint32((w >> 4) & 0x0F) }
func P8_44Theta(w uint8) uint32   { return uint32(w & 0x0F) }
func P8_71Pack(s, r uint32) uint8 { if r == 0 { return 0 }; return uint8(((s & 1) << 7) | (r & 0x7F)) }
func P8_71Sign(w uint8) uint32    { return uint32((w >> 7) & 1) }
func P8_71Rho(w uint8) uint32     { return uint32(w & 0x7F) }
func P16_88Pack(r, t uint32) uint16 { return uint16(((r & 0xFF) << 8) | (t & 0xFF)) }
func P16_88Rho(w uint16) uint32   { return uint32((w >> 8) & 0xFF) }
func P16_88Theta(w uint16) uint32 { return uint32(w & 0xFF) }

func RebaseI32(raw, minW, maxW, stride int32) Res {
	var beta int32
	for raw > maxW { raw -= stride; beta++ }
	for raw < minW { raw += stride; beta-- }
	return Res{Word: uint32(raw), Beta: beta}
}

func GeoMul(one, minW, maxW, stride, a, b uint32) Res {
	return RebaseI32(int32(a)+int32(b)-int32(one), int32(minW), int32(maxW), int32(stride))
}
func GeoDiv(one, minW, maxW, stride, a, b uint32) Res {
	return RebaseI32(int32(a)-int32(b)+int32(one), int32(minW), int32(maxW), int32(stride))
}
func GeoSqrt(one, a uint32) uint32 {
	return uint32(int32(one) + ((int32(a) - int32(one)) >> 1))
}
func OffNeg(msb, mask, a uint32) uint32 { return ((2*msb - 1) - a) & mask }
func OffAdd(msb, maxW, stride, a, b uint32) Res {
	var da, db int32
	if a >= msb { da = int32(a - msb) } else { da = -int32(msb - 1 - a) }
	if b >= msb { db = int32(b - msb) } else { db = -int32(msb - 1 - b) }
	sum := da + db
	var raw int32
	if sum >= 0 { raw = int32(msb) + sum } else { raw = int32(msb-1) + sum }
	return RebaseI32(raw, 0, int32(maxW), int32(stride))
}
func OffSub(msb, maxW, stride, a, b uint32) Res {
	return OffAdd(msb, maxW, stride, a, OffNeg(msb, maxW, b))
}

func P8_44Mul(a, b uint8, beta *int32) uint8 {
	r := GeoMul(P8_44RMid, 0, P8_44RMax, P8_44RHalf, P8_44Rho(a), P8_44Rho(b))
	if beta != nil { *beta += r.Beta }
	return P8_44Pack(r.Word, (P8_44Theta(a)+P8_44Theta(b))&P8_44TMask)
}
func P8_44Div(a, b uint8, beta *int32) uint8 {
	r := GeoDiv(P8_44RMid, 0, P8_44RMax, P8_44RHalf, P8_44Rho(a), P8_44Rho(b))
	if beta != nil { *beta += r.Beta }
	return P8_44Pack(r.Word, (P8_44Theta(a)-P8_44Theta(b))&P8_44TMask)
}
func P16_88Rot90(a uint16) uint16 { return P16_88Pack(P16_88Rho(a), (P16_88Theta(a)+64)&P16_88TMask) }

func P8_71Neg(a uint8) uint8 { if a == 0 { return 0 }; return a ^ 0x80 }
func P8_71Mul(a, b uint8, beta *int32) uint8 {
	if a == 0 || b == 0 { return 0 }
	r := GeoMul(P8_71RMid, 1, P8_71RMax, P8_71RHalf, P8_71Rho(a), P8_71Rho(b))
	if beta != nil { *beta += r.Beta }
	return P8_71Pack(P8_71Sign(a)^P8_71Sign(b), r.Word)
}
func P8_71Div(a, b uint8, beta *int32) uint8 {
	if a == 0 || b == 0 { return 0 }
	r := GeoDiv(P8_71RMid, 1, P8_71RMax, P8_71RHalf, P8_71Rho(a), P8_71Rho(b))
	if beta != nil { *beta += r.Beta }
	return P8_71Pack(P8_71Sign(a)^P8_71Sign(b), r.Word)
}
func P8_71Add(a, b uint8, beta *int32) uint8 {
	if a == 0 { return b }; if b == 0 { return a }
	da := int32(P8_71Rho(a)) - int32(P8_71RMid)
	db := int32(P8_71Rho(b)) - int32(P8_71RMid)
	if P8_71Sign(a) != 0 { da = -da }
	if P8_71Sign(b) != 0 { db = -db }
	sum := da + db
	var s uint32
	mag := sum
	if sum < 0 { s = 1; mag = -sum }
	r := RebaseI32(int32(P8_71RMid)+mag, 1, int32(P8_71RMax), int32(P8_71RHalf))
	if beta != nil { *beta += r.Beta }
	return P8_71Pack(s, r.Word)
}
func P8_71Sub(a, b uint8, beta *int32) uint8 { return P8_71Add(a, P8_71Neg(b), beta) }
func P8_71Sqrt(a uint8) uint8 {
	if a == 0 { return 0 }
	r := GeoSqrt(P8_71RMid, P8_71Rho(a))
	if r == 0 { r = 1 }
	return P8_71Pack(0, r)
}

func Sbp16Mul(a, b uint16, beta *int32) uint16 {
	r := GeoMul(Sbp16One, Sbp16MSB, Sbp16Mask, Sbp16Q, uint32(a), uint32(b))
	if beta != nil { *beta += r.Beta }
	return uint16(r.Word & Sbp16Mask)
}
func Sbp16Div(a, b uint16, beta *int32) uint16 {
	r := GeoDiv(Sbp16One, Sbp16MSB, Sbp16Mask, Sbp16Q, uint32(a), uint32(b))
	if beta != nil { *beta += r.Beta }
	return uint16(r.Word & Sbp16Mask)
}
func Sbp16Add(a, b uint16, beta *int32) uint16 {
	r := OffAdd(Sbp16MSB, Sbp16Mask, Sbp16MSB, uint32(a), uint32(b))
	if beta != nil { *beta += r.Beta }
	return uint16(r.Word & Sbp16Mask)
}
func Sbp16Sub(a, b uint16, beta *int32) uint16 {
	r := OffSub(Sbp16MSB, Sbp16Mask, Sbp16MSB, uint32(a), uint32(b))
	if beta != nil { *beta += r.Beta }
	return uint16(r.Word & Sbp16Mask)
}
func Sbp16Sqrt(a uint16) uint16 { return uint16(GeoSqrt(Sbp16One, uint32(a)) & Sbp16Mask) }

func AdamWStepP8_71(st *AdamWState8, g, b1, omb1, b2, omb2, lr, wd, eps uint8) {
	g2 := P8_71Mul(g, g, &st.BetaV)
	m1 := P8_71Mul(b1, st.M, &st.BetaM)
	m2 := P8_71Mul(omb1, g, &st.BetaM)
	st.M = P8_71Add(m1, m2, &st.BetaM)
	v1 := P8_71Mul(b2, st.V, &st.BetaV)
	v2 := P8_71Mul(omb2, g2, &st.BetaV)
	st.V = P8_71Add(v1, v2, &st.BetaV)
	den := P8_71Add(P8_71Sqrt(st.V), eps, &st.BetaV)
	step := P8_71Div(st.M, den, &st.BetaW)
	dec := P8_71Mul(wd, st.W, &st.BetaW)
	upd := P8_71Mul(lr, step, &st.BetaW)
	st.W = P8_71Sub(dec, upd, &st.BetaW)
}

func AdamWStepSbp16(st *AdamWState16, g, b1, omb1, b2, omb2, lr, wd, eps uint16) {
	g2 := Sbp16Mul(g, g, &st.BetaV)
	m1 := Sbp16Mul(b1, st.M, &st.BetaM)
	m2 := Sbp16Mul(omb1, g, &st.BetaM)
	st.M = Sbp16Add(m1, m2, &st.BetaM)
	v1 := Sbp16Mul(b2, st.V, &st.BetaV)
	v2 := Sbp16Mul(omb2, g2, &st.BetaV)
	st.V = Sbp16Add(v1, v2, &st.BetaV)
	den := Sbp16Add(Sbp16Sqrt(st.V), eps, &st.BetaV)
	step := Sbp16Div(st.M, den, &st.BetaW)
	dec := Sbp16Mul(wd, st.W, &st.BetaW)
	upd := Sbp16Mul(lr, step, &st.BetaW)
	st.W = Sbp16Sub(dec, upd, &st.BetaW)
}
