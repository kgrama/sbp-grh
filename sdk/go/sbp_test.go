// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import (
	"math/big"
	"strconv"
	"testing"
)

func parseU64(t *testing.T, s string) uint64 {
	t.Helper()
	v, err := strconv.ParseUint(s, 10, 64)
	if err != nil {
		t.Fatalf("bad uint64 %q: %v", s, err)
	}
	return v
}

func parseI64(t *testing.T, s string) int64 {
	t.Helper()
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil {
		t.Fatalf("bad int64 %q: %v", s, err)
	}
	return v
}

func parseBig(t *testing.T, s string) *big.Int {
	t.Helper()
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		t.Fatalf("bad bigint %q", s)
	}
	return v
}

func TestCoreUnitsAndLayers(t *testing.T) {
	expectedOne := [7]uint64{
		0xC, 0x30, 0xC0, 0xC000, 0xC0000000, 0xC00000000000, 0xC000000000000000,
	}
	for i, pr := range AllPresets {
		f := MakeFormat(pr, BaseE)
		if f.One != expectedOne[i] {
			t.Fatalf("%s expected one=0x%X got 0x%X", f.Name, expectedOne[i], f.One)
		}
		if f.SbpNeg(f.Zero) != f.Zero || f.SbpNeg(f.Nan) != f.Nan ||
			f.SbpNeg(f.One) != f.NegOne || f.SbpNeg(f.NegOne) != f.One {
			t.Fatalf("%s sbpNeg failed", f.Name)
		}
		if f.Classify(f.One) != ClassFinitePos || f.Classify(f.NegOne) != ClassFiniteNeg {
			t.Fatalf("%s classify failed", f.Name)
		}
		a, b := f.One, f.One+1
		prod := f.UnitMul(a, b)
		if prod.Word != b || prod.Rebased || prod.Fmt.UnitDiv(prod.Word, b).Word != a {
			t.Fatalf("%s unitMul/div failed", f.Name)
		}
		if f.UnitMul(f.NegOne, b).Word != f.SbpNeg(b) || f.UnitMul(f.NegOne, f.NegOne).Word != f.One {
			t.Fatalf("%s signed unitMul failed", f.Name)
		}
		if f.LogOffsetAdd(b, f.SbpNeg(b)).Word != f.Zero || f.LogOffsetSub(b, b).Word != f.Zero ||
			f.LogOffsetNeg(f.LogOffsetNeg(b)) != b {
			t.Fatalf("%s logOffset failed", f.Name)
		}
	}

	// Chained Word auto-rebasing & format alignment
	f8 := MakeFormat(SBP8, BaseE)
	f16 := MakeFormat(SBP16, BaseE)
	sum := f8.Word(0xC3).Add(f8.Word(0xC5)).Add(f8.Word(0x8A))
	if sum.Bits != 0xC9 || sum.Fmt().Base.ScaleNum.Int64() != 2 {
		t.Fatalf("chained Word auto-rebase failed: bits=0x%X scale=%s", sum.Bits, sum.Fmt().Base.ScaleNum)
	}
	if !f8.Word(f8.One).Equals(f16.Word(f16.One)) || !f8.Word(f8.One).EqualsGeo(f16.Word(f16.One)) ||
		f8.Word(f8.One).EqualsOffset(f16.Word(f16.One)) {
		t.Fatalf("Word.Equals/EqualsGeo/EqualsOffset cross-format alignment failed")
	}
	if !f8.Word(f8.Msb).EqualsOffset(f16.Word(f16.Msb)) || f8.Word(f8.Msb).EqualsGeo(f16.Word(f16.Msb)) {
		t.Fatalf("Word.EqualsOffset MSB alignment failed")
	}
	f8e2 := f8.Scaled(2)
	if f8e2.Base.Name != "e^2" || ScaleBase(Base2, 8).Name != "2^8" {
		t.Fatalf("ScaleBase naming failed: %q / %q", f8e2.Base.Name, ScaleBase(Base2, 8).Name)
	}
	if !f8e2.Word(0x90).EqualsOffset(f8.Word(0xA0)) || f8e2.Word(0x90).EqualsGeo(f8.Word(0xA0)) {
		t.Fatalf("Word.EqualsOffset cross-base alignment failed")
	}
	badZeroDen := NormalizeBase(Base{Name: "bad", ScaleNum: big.NewInt(5), ScaleDen: big.NewInt(0), LnBase: 9.0})
	badNilDen := NormalizeBase(Base{Name: "bad", ScaleNum: big.NewInt(5), ScaleDen: nil, LnBase: 9.0})
	if badZeroDen.Name != "e" || badZeroDen.ScaleNum.Int64() != 1 || badZeroDen.ScaleDen.Int64() != 1 || badZeroDen.LnBase != 1.0 ||
		badNilDen.Name != "e" || badNilDen.ScaleNum.Int64() != 1 || badNilDen.ScaleDen.Int64() != 1 || badNilDen.LnBase != 1.0 {
		t.Fatalf("NormalizeBase zero/nil denominator fallback failed: %+v / %+v", badZeroDen, badNilDen)
	}
	if m := f8.UnitMul(0xFA, 0xFA); !m.Rebased || m.ScaleFactor != 2 {
		t.Fatalf("SBP8 0xFA*0xFA auto-rebase failed: %+v", m)
	}

	// Verify global BaseE is never mutated by ScaleBase
	_ = ScaleBase(BaseE, 5)
	if BaseE.Name != "e" || BaseE.ScaleNum.Int64() != 1 || BaseE.ScaleDen.Int64() != 1 {
		t.Fatalf("global BaseE was mutated!")
	}

	// Inverted base ALPHA (< 1)
	fAlpha := MakeFormat(SBP8, BaseAlpha)
	if Float64ToSbp(fAlpha, 1e300, fAlpha.Base.LnBase) != fAlpha.PosInf ||
		Float64ToSbp(fAlpha, -1e300, fAlpha.Base.LnBase) != fAlpha.NegInf ||
		Float64ToSbp(fAlpha, 1e-300, fAlpha.Base.LnBase) != fAlpha.Zero {
		t.Fatalf("ALPHA sentinel clamping failed")
	}

	// SBP64 62-bit exactness at idx = 100
	f64 := MakeFormat(SBP64, BaseE)
	wBase := f64.One + (uint64(100) << 48)
	v0 := SbpToFloat64(f64, wBase, 1.0)
	v1 := SbpToFloat64(f64, wBase+1, 1.0)
	if v0 == v1 || Float64ToSbp(f64, v1, 1.0) != wBase+1 {
		t.Fatalf("SBP64 1-LSB roundtrip failed")
	}

	// Polar cylinder & RcylPack
	z1 := NewPolar(16, 16, 100, 500)
	z2 := NewPolar(16, 16, 200, 300)
	if z1.Add(z2).Bits == z1.Mul(z2).Bits || z1.Add(z2).Sub(z2).Bits != z1.Bits ||
		z1.Mul(z1.Recip()).Bits != NewPolar(16, 16, 0x8000, 0).Bits {
		t.Fatalf("Polar laws failed")
	}
	rc := RcylPack(8, 8, 8, 0xAB, 0xCD, 0xEF)
	rr, rt, rb := RcylUnpack(8, 8, 8, rc)
	if rr != 0xAB || rt != 0xCD || rb != 0xEF {
		t.Fatalf("RcylPack/Unpack failed")
	}

	// P00E, Layer 2 & Layer 3 checks
	add10 := func(d *big.Int) *big.Int { return new(big.Int).Add(d, big.NewInt(10)) }
	if LineRemap(big.NewInt(128), add10, big.NewInt(135)).Int64() != 145 {
		t.Fatalf("LineRemap failed")
	}
	h1, h2 := HetProd(big.NewInt(128), big.NewInt(0), big.NewInt(130), big.NewInt(10), big.NewInt(135), big.NewInt(20))
	if h1.Int64() != 137 || h2.Int64() != 30 {
		t.Fatalf("HetProd failed")
	}
	if HetSum(big.NewInt(128), add10, big.NewInt(130), big.NewInt(135)).Int64() != 147 {
		t.Fatalf("HetSum failed")
	}
	hyp := HyperbolicPair(big.NewInt(128), big.NewInt(135))
	if hyp.Pos.Int64() != 135 || hyp.Mirror.Int64() != 121 || hyp.Sum.Int64() != 128 {
		t.Fatalf("HyperbolicPair failed")
	}
	if EllipticDiscriminant(2000000, 0).Sign() == 0 {
		t.Fatalf("EllipticDiscriminant overflowed or returned 0")
	}
	kg := KuttakaGcd(5000000000000000000, 2500000000000000000)
	if kg.Gcd.Int64() != 2500000000000000000 {
		t.Fatalf("KuttakaGcd large failed: %s", kg.Gcd)
	}
	if inv, ok := ModInverse(3, 11); !ok || inv != 4 {
		t.Fatalf("ModInverse failed: %d %v", inv, ok)
	}
	fw := []int64{1, 2, 3, 4}
	FwhtInplace(fw)
	if fw[0] != 10 || fw[1] != -2 || fw[2] != -4 || fw[3] != 0 {
		t.Fatalf("FwhtInplace failed: %v", fw)
	}
	if !PolyhedronOk([]HalfSpace{{Coeffs: []int64{1, 2}, Rhs: 11}, {Coeffs: []int64{-1, 0}, Rhs: 0}}, []int64{3, 4}) {
		t.Fatalf("PolyhedronOk failed")
	}
	if Sentinel2Neg(1) != 2 || Sentinel2Neg(0) != 0 || Sentinel2Neg(3) != 3 {
		t.Fatalf("Sentinel2Neg failed")
	}
	if VonMangoldtBase(27) != 3 || VonMangoldtBase(12) != 1 || LatticeCovolume2(3, 1, 2, 5).Int64() != 13 {
		t.Fatalf("VonMangoldt/Lattice failed")
	}
	if IdeleNormOffset(big.NewInt(128), []int64{130, 129, 127}).Int64() != 130 ||
		RebaseIntegral(big.NewInt(100), []int64{1, 2, 3, 4}).Int64() != 110 {
		t.Fatalf("Idele/RebaseIntegral failed")
	}
	fc := ShtukaFrobChar(7, 2, 3, 1, 5)
	if fc.Trace != 0 || fc.Det != 0 {
		t.Fatalf("ShtukaFrobChar failed: %+v", fc)
	}
	t2 := Tensor2x2(5, 2, 3)
	if t2.Trace.Int64() != 8 || t2.Det.Int64() != 11 || t2.TraceFreeDiagDiff.Int64() != 2 || t2.OffDiag.Int64() != 2 {
		t.Fatalf("Tensor2x2 failed: %+v", t2)
	}
	next, res := DualReadingStep(big.NewInt(128), big.NewInt(120), big.NewInt(135))
	if next.Int64() != 135 || res.Int64() != 143 {
		t.Fatalf("DualReadingStep failed: next=%s res=%s", next, res)
	}
}

func TestWidthTiersMatchBigIntReference(t *testing.T) {
	s := uint64(0x9E3779B97F4A7C15)
	next := func() uint64 {
		s ^= s << 13
		s ^= s >> 7
		s ^= s << 17
		return s
	}
	for _, pr := range AllPresets {
		f := MakeFormat(pr, BaseE)
		n := new(big.Int).Lsh(big.NewInt(1), uint(f.Width))
		one := u64ToBig(f.One)
		msb := u64ToBig(f.Msb)
		for i := 0; i < 50_000; i++ {
			a, b := next()&f.Mask, next()&f.Mask
			ab, bb := u64ToBig(a), u64ToBig(b)
			if WlineAdd(f.Width, f.One, a, b) != LineAddMod(one, n, ab, bb) ||
				WlineSub(f.Width, f.One, a, b) != LineSubMod(one, n, ab, bb) ||
				WlineReflect(f.Width, f.One, a) != LineReflectMod(one, n, ab) ||
				WlineAdd(f.Width, f.Msb, a, b) != LineAddMod(msb, n, ab, bb) {
				t.Fatalf("%s width-tier mismatch at iter %d", f.Name, i)
			}
		}
	}
}
