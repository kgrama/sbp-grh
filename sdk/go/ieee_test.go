// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import (
	"math"
	"math/big"
	"testing"
)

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
