// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import (
	"math"
	"math/big"
)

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
	sbpLn2Hi        = 0.6931471803691238
	sbpLn2Lo        = 1.9082149292705877e-10
	sbpExpOverflow  = 710.0
	sbpExpUnderflow = -746.0
	dekkerShift32   = 4294967296.0 // 2^32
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
	if approx > sbpExpOverflow {
		if neg {
			return math.Inf(-1)
		}
		return math.Inf(1)
	}
	if approx < sbpExpUnderflow {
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
		hi := big.NewInt(int64(math.Round(float64(e) * sbpLn2Hi * dekkerShift32)))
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

	return clampPosRailInv(f, new(big.Int).Add(u64ToBig(f.One), d), neg, lnBase < 0.0)
}

func SbpToFloat32(f Format, w uint64, lnBase float64) float32 {
	return float32(SbpToFloat64(f, w, lnBase))
}

func Float32ToSbp(f Format, x float32, lnBase float64) uint64 {
	return Float64ToSbp(f, float64(x), lnBase)
}
