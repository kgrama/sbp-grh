// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import "math/big"

// ============================================================================
// LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26)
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
// LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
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
