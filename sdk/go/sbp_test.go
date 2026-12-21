// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import (
	"encoding/json"
	"math"
	"math/big"
	"os"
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

func TestRocq911VectorsJSON(t *testing.T) {
	data, err := os.ReadFile("../vectors.json")
	if err != nil {
		t.Fatalf("read vectors.json: %v", err)
	}
	var vec struct {
		Presets []struct {
			Name       string `json:"name"`
			Msb        string `json:"msb"`
			One        string `json:"one"`
			NegOne     string `json:"negOne"`
			LargestPos string `json:"largestPos"`
			PosInf     string `json:"posInf"`
			Nan        string `json:"nan"`
		} `json:"presets"`
		LineOps []struct {
			M       string `json:"M"`
			P       string `json:"p"`
			Q       string `json:"q"`
			Add     string `json:"add"`
			Sub     string `json:"sub"`
			Reflect string `json:"reflect"`
			ScaleN  uint64 `json:"scaleN"`
			Scale   string `json:"scale"`
		} `json:"line_ops"`
		Klein []struct {
			Preset  string `json:"preset"`
			W       string `json:"w"`
			NotSign string `json:"notSign"`
			NotMult string `json:"notMult"`
			NotMsb  string `json:"notMsb"`
		} `json:"klein"`
		Vadd []struct {
			Preset      string `json:"preset"`
			A           string `json:"a"`
			B           string `json:"b"`
			Word        string `json:"word"`
			ScaleFactor string `json:"scaleFactor"`
		} `json:"vadd"`
		UnitOps []struct {
			Preset      string `json:"preset"`
			Op          string `json:"op"`
			A           string `json:"a"`
			B           string `json:"b"`
			Word        string `json:"word"`
			ScaleFactor string `json:"scaleFactor"`
		} `json:"unit_ops"`
		Cx []struct {
			Wr    uint8  `json:"wr"`
			Wt    uint8  `json:"wt"`
			W     string `json:"w"`
			Recip string `json:"recip"`
			Conj  string `json:"conj"`
			Rad   string `json:"rad"`
			Neg   string `json:"neg"`
			Imag  string `json:"imag"`
			Rot90 string `json:"rot90"`
		} `json:"cx"`
		Polar []struct {
			Wr       uint8  `json:"wr"`
			Wt       uint8  `json:"wt"`
			W1       string `json:"w1"`
			W2       string `json:"w2"`
			Mul      string `json:"mul"`
			Div      string `json:"div"`
			Add      string `json:"add"`
			Sub      string `json:"sub"`
			Conj1    string `json:"conj1"`
			Recip1   string `json:"recip1"`
			Identity string `json:"identity"`
		} `json:"polar"`
		Gray []struct {
			X string `json:"x"`
			G string `json:"g"`
		} `json:"gray"`
		Qleg []struct {
			P   string `json:"p"`
			N   string `json:"n"`
			Val string `json:"val"`
		} `json:"qleg"`
		DivConvQleg []struct {
			P   string `json:"p"`
			N   string `json:"n"`
			Val string `json:"val"`
		} `json:"div_conv_qleg"`
		Radical []struct {
			N   string `json:"n"`
			Val string `json:"val"`
		} `json:"radical"`
		Eisenstein []struct {
			A   string `json:"a"`
			B   string `json:"b"`
			Val string `json:"val"`
		} `json:"eisenstein"`
	}
	if err := json.Unmarshal(data, &vec); err != nil {
		t.Fatalf("unmarshal vectors.json: %v", err)
	}

	checks := 0
	for _, p := range vec.Presets {
		pr, ok := PresetFromName(p.Name)
		if !ok {
			t.Fatalf("unknown preset %s", p.Name)
		}
		f := MakeFormat(pr, BaseE)
		if f.Msb != parseU64(t, p.Msb) || f.One != parseU64(t, p.One) || f.NegOne != parseU64(t, p.NegOne) ||
			f.LargestPos != parseU64(t, p.LargestPos) || f.PosInf != parseU64(t, p.PosInf) || f.Nan != parseU64(t, p.Nan) {
			t.Fatalf("preset mismatch for %s", p.Name)
		}
		checks += 6
	}
	for _, v := range vec.LineOps {
		m, p, q := parseBig(t, v.M), parseBig(t, v.P), parseBig(t, v.Q)
		if LineAdd(m, p, q).Cmp(parseBig(t, v.Add)) != 0 ||
			LineSub(m, p, q).Cmp(parseBig(t, v.Sub)) != 0 ||
			LineReflect(m, p).Cmp(parseBig(t, v.Reflect)) != 0 ||
			LineScale(m, v.ScaleN, p).Cmp(parseBig(t, v.Scale)) != 0 {
			t.Fatalf("line_ops mismatch for M=%s p=%s q=%s", v.M, v.P, v.Q)
		}
		checks += 4
	}
	for _, v := range vec.Klein {
		pr, _ := PresetFromName(v.Preset)
		f := MakeFormat(pr, BaseE)
		w := parseU64(t, v.W)
		if f.KleinMirror(w, true, false) != parseU64(t, v.NotSign) ||
			f.KleinMirror(w, false, true) != parseU64(t, v.NotMult) ||
			f.KleinMirror(w, true, true) != parseU64(t, v.NotMsb) {
			t.Fatalf("klein mismatch for %s w=%d", v.Preset, w)
		}
		checks += 3
	}
	for _, v := range vec.Vadd {
		pr, _ := PresetFromName(v.Preset)
		f := MakeFormat(pr, BaseE)
		r := f.LogOffsetAdd(parseU64(t, v.A), parseU64(t, v.B))
		if r.Word != parseU64(t, v.Word) || r.ScaleFactor != parseU64(t, v.ScaleFactor) {
			t.Fatalf("vadd %s mismatch for a=%s b=%s: got word=%d sf=%d", v.Preset, v.A, v.B, r.Word, r.ScaleFactor)
		}
		checks += 2
	}
	for _, v := range vec.UnitOps {
		pr, _ := PresetFromName(v.Preset)
		f := MakeFormat(pr, BaseE)
		a, b := parseU64(t, v.A), parseU64(t, v.B)
		var r OpResult
		switch v.Op {
		case "mul":
			r = f.UnitMul(a, b)
		case "div":
			r = f.UnitDiv(a, b)
		default:
			r = f.UnitRecip(a)
		}
		if r.Word != parseU64(t, v.Word) || r.ScaleFactor != parseU64(t, v.ScaleFactor) {
			t.Fatalf("unit_ops %s mismatch for op=%s a=%d b=%d", v.Preset, v.Op, a, b)
		}
		checks += 2
	}
	for _, v := range vec.Cx {
		w := parseU64(t, v.W)
		if CxRecip(v.Wr, v.Wt, w) != parseU64(t, v.Recip) ||
			CxConj(v.Wr, v.Wt, w) != parseU64(t, v.Conj) ||
			CxRad(v.Wr, v.Wt, w) != parseU64(t, v.Rad) ||
			CxNeg(v.Wr, v.Wt, w) != parseU64(t, v.Neg) ||
			CxImag(v.Wr, v.Wt, w) != parseU64(t, v.Imag) ||
			CxRot90(v.Wr, v.Wt, w) != parseU64(t, v.Rot90) {
			t.Fatalf("cx %d:%d mismatch for w=%d", v.Wr, v.Wt, w)
		}
		checks += 6
	}
	for _, v := range vec.Polar {
		w1, w2 := parseU64(t, v.W1), parseU64(t, v.W2)
		if PolarMul(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Mul) ||
			PolarDiv(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Div) ||
			PolarAdd(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Add) ||
			PolarSub(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Sub) ||
			PolarConj(v.Wr, v.Wt, w1) != parseU64(t, v.Conj1) ||
			PolarRecip(v.Wr, v.Wt, w1) != parseU64(t, v.Recip1) ||
			PolarMul(v.Wr, v.Wt, w1, PolarRecip(v.Wr, v.Wt, w1)) != parseU64(t, v.Identity) {
			t.Fatalf("polar %d:%d mismatch for w1=%d w2=%d", v.Wr, v.Wt, w1, w2)
		}
		checks += 7
	}
	for _, v := range vec.Gray {
		x, g := parseU64(t, v.X), parseU64(t, v.G)
		if GrayEncode(x) != g || GrayDecode(g) != x {
			t.Fatalf("gray mismatch for x=%d g=%d", x, g)
		}
		checks += 2
	}
	for _, v := range vec.Qleg {
		if int64(Qleg(parseI64(t, v.P), parseI64(t, v.N))) != parseI64(t, v.Val) {
			t.Fatalf("qleg mismatch for p=%s n=%s", v.P, v.N)
		}
		checks++
	}
	for _, v := range vec.DivConvQleg {
		if DivisorConvQleg(parseI64(t, v.P), parseI64(t, v.N)) != parseI64(t, v.Val) {
			t.Fatalf("div_conv_qleg mismatch for p=%s n=%s", v.P, v.N)
		}
		checks++
	}
	for _, v := range vec.Radical {
		if Radical(parseI64(t, v.N)) != parseI64(t, v.Val) {
			t.Fatalf("radical mismatch for n=%s", v.N)
		}
		checks++
	}
	for _, v := range vec.Eisenstein {
		if EisensteinNorm(parseI64(t, v.A), parseI64(t, v.B)).Cmp(parseBig(t, v.Val)) != 0 {
			t.Fatalf("eisenstein mismatch for a=%s b=%s", v.A, v.B)
		}
		checks++
	}
	if checks != 379 {
		t.Fatalf("expected 379 Rocq assertions, got %d", checks)
	}
	t.Logf("Rocq 9.1.1 vectors: %d/379 assertions PASSED", checks)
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
	if sum.Bits != 0xC9 || sum.Fmt.Base.ScaleNum.Int64() != 2 {
		t.Fatalf("chained Word auto-rebase failed: bits=0x%X scale=%s", sum.Bits, sum.Fmt.Base.ScaleNum)
	}
	if !f8.Word(f8.One).Equals(f16.Word(f16.One)) {
		t.Fatalf("Word.Equals cross-format alignment failed")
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

func TestBerkeleyBoundaries(t *testing.T) {
	passed := 0
	intBounds := []int64{
		0, 1, -1, 2, -2, 127, -128, 255, 32767, -32768, 65535,
		math.MaxInt32, math.MinInt32, math.MaxInt64, math.MinInt64,
	}
	mirrors := []*big.Int{
		big.NewInt(0), big.NewInt(12), big.NewInt(192),
		big.NewInt(0xC000), big.NewInt(0xC0000000), u64ToBig(0xC000000000000000),
	}
	for _, m := range mirrors {
		for _, pv := range intBounds {
			p := big.NewInt(pv)
			if LineReflect(m, LineReflect(m, p)).Cmp(p) != 0 ||
				LineAdd(m, p, m).Cmp(p) != 0 ||
				LineSub(m, p, p).Cmp(m) != 0 {
				t.Fatalf("integer boundary law failed M=%s p=%s", m, p)
			}
			passed += 3
		}
	}
	grayBounds := []uint64{
		0, 1, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF,
		0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
		0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
	}
	for _, g := range grayBounds {
		if GrayDecode(GrayEncode(g)) != g {
			t.Fatalf("gray bijection failed for 0x%X", g)
		}
		passed++
	}

	eps := math.Nextafter(1.0, 2.0) - 1.0
	ieeeCases := []float64{
		0.0, math.Copysign(0.0, -1.0), math.Inf(1), math.Inf(-1), math.NaN(),
		1.0, -1.0, 2.0, -2.0, 0.5, -0.5,
		1.0 + eps, 1.0 - eps*0.5,
		math.SmallestNonzeroFloat32, -math.SmallestNonzeroFloat32,
		math.MaxFloat32, -math.MaxFloat32,
		math.SmallestNonzeroFloat64, -math.SmallestNonzeroFloat64,
		2.2250738585072014e-308, -2.2250738585072014e-308,
		math.MaxFloat64, -math.MaxFloat64,
	}
	const f64Eps = 2.220446049250313e-16
	for _, b := range AllBases {
		for _, pr := range AllPresets {
			f := MakeFormat(pr, b)
			halfStep := math.Expm1(0.5 * math.Abs(f.Base.LnBase) / float64(f.Rdx))
			for _, x := range ieeeCases {
				w := Float64ToSbp(f, x, f.Base.LnBase)
				y := SbpToFloat64(f, w, f.Base.LnBase)
				switch {
				case math.IsNaN(x):
					if w != f.Nan || !math.IsNaN(y) {
						t.Fatalf("%s/%s NaN failed", f.Name, b.Name)
					}
				case x == 0:
					if w != f.Zero || y != 0 {
						t.Fatalf("%s/%s zero failed", f.Name, b.Name)
					}
				case math.IsInf(x, 1):
					if w != f.PosInf || !math.IsInf(y, 1) {
						t.Fatalf("%s/%s +Inf failed", f.Name, b.Name)
					}
				case math.IsInf(x, -1):
					if w != f.NegInf || !math.IsInf(y, -1) {
						t.Fatalf("%s/%s -Inf failed", f.Name, b.Name)
					}
				case w != f.Zero && !f.IsSentinel(w):
					if (x > 0) != (w >= f.Msb) {
						t.Fatalf("%s/%s sign mismatch for %g", f.Name, b.Name, x)
					}
					if !math.IsInf(y, 0) && !math.IsNaN(y) && y != 0 {
						if math.Abs(x) >= 2.2250738585072014e-308 {
							if math.Abs(y/x-1.0) > halfStep*(1.0+1e-12)+2.0*f64Eps {
								t.Fatalf("%s/%s accuracy fail x=%g y=%g halfStep=%g", f.Name, b.Name, x, y, halfStep)
							}
						} else if math.Abs(y-x) > math.Abs(x)*halfStep*(1.0+1e-12)+2.0*math.SmallestNonzeroFloat64 {
							t.Fatalf("%s/%s subnormal accuracy fail x=%g y=%g", f.Name, b.Name, x, y)
						}
					} else if math.IsInf(y, 0) {
						wp := w
						if x < 0 {
							wp = f.SbpNeg(w)
						}
						win := wp + 1
						if wp > f.One {
							win = wp - 1
						}
						yin := math.Abs(SbpToFloat64(f, win, f.Base.LnBase))
						if math.IsInf(yin, 0) || math.Abs(yin/math.Abs(x)-1.0) > 2.0*halfStep*(1.0+1e-12)+4.0*f64Eps {
							t.Fatalf("%s/%s DBL_MAX step-in fail x=%g yin=%g", f.Name, b.Name, x, yin)
						}
					}
				}
				passed++
			}
		}
	}

	// Overflow recovery & all 49 mutual format conversions
	fmts := make([]Format, 7)
	for i, pr := range AllPresets {
		fmts[i] = MakeFormat(pr, BaseE)
	}
	// Dense 32-to-64-bit half-ULP sweep (SBP64 code-space + IEEE boundary + pure-integer two-domain exactness)
	f32s, f48s, f64s := fmts[4], fmts[5], fmts[6]
	mants := []float64{1.0, 1.0000001192092896, 1.23456789012345, math.Sqrt2, 1.718281828459045, 1.999999999999999}
	hs64 := math.Expm1(0.5 / float64(f64s.Rdx))
	hs48 := math.Expm1(0.5 / float64(f48s.Rdx))
	hs32 := math.Expm1(0.5 / float64(f32s.Rdx))
	for e := -300; e <= 300; e += 12 {
		sc := math.Pow10(e)
		for _, m := range mants {
			x := m * sc
			w64 := Float64ToSbp(f64s, x, 1.0)
			if f64s.Classify(w64) != ClassFinitePos || math.Abs(SbpToFloat64(f64s, w64, 1.0)/x-1.0) > hs64*(1.0+1e-12)+2.0*f64Eps {
				t.Fatalf("SBP64 sweep fail at %g", x)
			}
			w48 := ConvertFormat(f64s, f48s, w64)
			back48 := ConvertFormat(f48s, f64s, w48)
			diff48 := new(big.Int).Abs(new(big.Int).Sub(u64ToBig(back48), u64ToBig(w64)))
			if diff48.Mul(diff48, big.NewInt(2)).Cmp(new(big.Int).Lsh(big.NewInt(1), uint(48-f48s.LinBits))) > 0 ||
				math.Abs(SbpToFloat64(f48s, w48, 1.0)/x-1.0) > hs48*(1.0+1e-12)+2.0*f64Eps {
				t.Fatalf("SBP48 sweep fail at %g", x)
			}
			passed += 2
			if e >= -42 && e <= 36 {
				w32 := ConvertFormat(f64s, f32s, w64)
				back32 := ConvertFormat(f32s, f64s, w32)
				diff32 := new(big.Int).Abs(new(big.Int).Sub(u64ToBig(back32), u64ToBig(w64)))
				if diff32.Mul(diff32, big.NewInt(2)).Cmp(new(big.Int).Lsh(big.NewInt(1), uint(48-f32s.LinBits))) > 0 ||
					math.Abs(SbpToFloat64(f32s, w32, 1.0)/x-1.0) > hs32*(1.0+1e-12)+2.0*f64Eps {
					t.Fatalf("SBP32 sweep fail at %g", x)
				}
				passed++
			}
		}
	}
	for _, f := range fmts[4:] {
		if f.UnitDiv(f.SmallestPos+1, f.SmallestPos).Word != f.One+1 ||
			f.UnitDiv(f.One+1, f.One).Word != f.One+1 ||
			f.UnitDiv(f.LargestPos, f.LargestPos-1).Word != f.One+1 {
			t.Fatalf("%s uniform step fail", f.Name)
		}
		a, b := f.One+1234567, f.One-765432
		m := f.UnitMul(a, b)
		oa, ob := f.Msb+1234567, f.Msb+765432
		s := f.LogOffsetAdd(oa, ob)
		if m.Rebased || f.UnitDiv(m.Word, b).Word != a || s.Rebased || f.LogOffsetSub(s.Word, ob).Word != oa {
			t.Fatalf("%s two-domain 0-ULP fail", f.Name)
		}
		passed += 5
	}
	for _, f := range fmts {
		if m := f.UnitMul(f.LargestPos, f.LargestPos); !m.Rebased {
			t.Fatalf("%s unitMul hi did not rebase", f.Name)
		}
		if o := f.LogOffsetAdd(f.LargestPos, f.LargestPos); !o.Rebased {
			t.Fatalf("%s logOffsetAdd hi did not rebase", f.Name)
		}
		passed += 2
		for _, tf := range fmts {
			if ConvertFormat(f, tf, f.One) != tf.One ||
				ConvertFormat(f, tf, f.NegOne) != tf.NegOne ||
				ConvertFormat(f, tf, f.Nan) != tf.Nan ||
				ConvertFormat(f, tf, f.Zero) != tf.Zero {
				t.Fatalf("convert %s -> %s failed", f.Name, tf.Name)
			}
			passed += 4
		}
	}
	t.Logf("Berkeley boundary suite (Go): %d assertions PASSED", passed)
}

func ieeeDecodeSmall(bits uint32, eb, mb uint32) float64 {
	frac := bits & ((1 << mb) - 1)
	ex := (bits >> mb) & ((1 << eb) - 1)
	neg := (bits>>(eb+mb))&1 == 1
	bias := (1 << (eb - 1)) - 1
	var v float64
	switch {
	case ex == (1<<eb)-1:
		if frac != 0 {
			v = math.NaN()
		} else {
			v = math.Inf(1)
		}
	case ex == 0:
		v = math.Ldexp(float64(frac), 1-bias-int(mb))
	default:
		v = math.Ldexp(float64(frac|(1<<mb)), int(ex)-bias-int(mb))
	}
	if neg {
		return -v
	}
	return v
}

func TestIEEESmallFloats(t *testing.T) {
	small := []struct {
		name   string
		eb, mb uint32
	}{
		{"binary16", 5, 10},
		{"minifloat8", 4, 3},
		{"minifloat6", 3, 2},
		{"minifloat4", 2, 1},
	}
	fmts := make([]Format, 7)
	for i, pr := range AllPresets {
		fmts[i] = MakeFormat(pr, BaseE)
	}
	var passed uint64
	f64Fmt := fmts[6]
	for _, s := range small {
		half := uint32(1) << (s.eb + s.mb)
		for _, f := range fmts {
			halfStep := math.Expm1(0.5 / float64(f.Rdx))
			step64 := new(big.Int).Lsh(big.NewInt(1), uint(48-f.LinBits))
			var prev uint64
			havePrev := false
			for b := uint32(0); b < half; b++ {
				x := ieeeDecodeSmall(b, s.eb, s.mb)
				w := Float64ToSbp(f, x, 1.0)
				wn := Float64ToSbp(f, ieeeDecodeSmall(b|half, s.eb, s.mb), 1.0)
				y := SbpToFloat64(f, w, 1.0)
				if math.IsNaN(x) {
					if w != f.Nan || wn != f.Nan || !math.IsNaN(y) {
						t.Fatalf("%s/%s NaN failed", s.name, f.Name)
					}
					passed++
					continue
				}
				if wn != f.SbpNeg(w) {
					t.Fatalf("%s/%s sign mirror failed at b=%d", s.name, f.Name, b)
				}
				passed++
				if x == 0.0 {
					if w != f.Zero || y != 0.0 {
						t.Fatalf("%s/%s zero failed", s.name, f.Name)
					}
				} else if math.IsInf(x, 0) {
					if w != f.PosInf || wn != f.NegInf || !math.IsInf(y, 0) {
						t.Fatalf("%s/%s inf failed", s.name, f.Name)
					}
				} else {
					cls := f.Classify(w)
					if cls != ClassFinitePos && cls != ClassZero && cls != ClassPosInf {
						t.Fatalf("%s/%s unexpected class %d", s.name, f.Name, cls)
					}
					if cls == ClassFinitePos {
						w64 := Float64ToSbp(f64Fmt, x, 1.0)
						wnConv := ConvertFormat(f64Fmt, f, w64)
						if f.Classify(wnConv) == ClassFinitePos {
							wBack := ConvertFormat(f, f64Fmt, wnConv)
							diff := new(big.Int).Abs(new(big.Int).Sub(u64ToBig(wBack), u64ToBig(w64)))
							if diff.Mul(diff, big.NewInt(2)).Cmp(step64) > 0 {
								t.Fatalf("%s/%s SBP64 code-space half-ULP fail at x=%g", s.name, f.Name, x)
							}
						}
						if math.Abs(y/x-1.0) > halfStep*(1.0+1e-12)+2.0*2.220446049250313e-16 {
							t.Fatalf("%s/%s roundtrip error too large: x=%g y=%g", s.name, f.Name, x, y)
						}
					}
					if havePrev && w < prev {
						t.Fatalf("%s/%s monotonicity violated", s.name, f.Name)
					}
					prev = w
					havePrev = true
					if f.Width >= 32 && cls != ClassFinitePos {
						t.Fatalf("%s/%s expected finite pos", s.name, f.Name)
					}
				}
				passed++
			}
		}
	}
	t.Logf("IEEE 754 small-float suite (Go): %d assertions PASSED", passed)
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
