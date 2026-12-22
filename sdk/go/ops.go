// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import "math/big"

// ============================================================================
// CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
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

// geoOp selects multiplication or division in unit-offset geometric arithmetic.
type geoOp uint8

const (
	geoMul geoOp = iota
	geoDiv
)

// overflowMode selects auto-rebasing vs. rail saturation on finite overflow/underflow.
type overflowMode uint8

const (
	overflowAutoRebase overflowMode = iota
	overflowSaturate
)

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
	kBig := ceilDivBig(new(big.Int).Abs(d), maxD)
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

func unitGeoSpecial(f Format, a, b uint64, op geoOp) (OpResult, bool) {
	if a == f.Nan || b == f.Nan {
		return makeOpResult(f, f.Nan, 1), true
	}
	aInf := a == f.PosInf || a == f.NegInf
	bInf := b == f.PosInf || b == f.NegInf
	aZ, bZ := a == f.Zero, b == f.Zero
	if op == geoDiv {
		if (aZ && bZ) || (aInf && bInf) {
			return makeOpResult(f, f.Nan, 1), true
		}
		if bZ {
			if a < f.Msb {
				return makeOpResult(f, f.NegInf, 1), true
			}
			return makeOpResult(f, f.PosInf, 1), true
		}
		if aZ || bInf {
			return makeOpResult(f, f.Zero, 1), true
		}
	} else {
		if (aZ && bInf) || (aInf && bZ) {
			return makeOpResult(f, f.Nan, 1), true
		}
		if aZ || bZ {
			return makeOpResult(f, f.Zero, 1), true
		}
	}
	if aInf || bInf {
		if (a < f.Msb) != (b < f.Msb) {
			return makeOpResult(f, f.NegInf, 1), true
		}
		return makeOpResult(f, f.PosInf, 1), true
	}
	return OpResult{}, false
}

// Signed geometric unit-offset arithmetic (mirror = One)
func unitGeo(f Format, a, b uint64, op geoOp, mode overflowMode) OpResult {
	A, B := a&f.Mask, b&f.Mask
	if res, handled := unitGeoSpecial(f, A, B, op); handled {
		return res
	}
	negA, negB := A < f.Msb, B < f.Msb
	resNeg := negA != negB
	posA, posB := A, B
	if negA {
		posA = f.SbpNeg(A)
	}
	if negB {
		posB = f.SbpNeg(B)
	}
	one := u64ToBig(f.One)
	da := new(big.Int).Sub(u64ToBig(posA), one)
	db := new(big.Int).Sub(u64ToBig(posB), one)
	var disp *big.Int
	if op == geoDiv {
		disp = new(big.Int).Sub(da, db)
	} else {
		disp = new(big.Int).Add(da, db)
	}
	if mode == overflowAutoRebase {
		return recoverPosDisp(f, disp, resNeg)
	}
	return makeOpResult(f, clampPosRail(f, new(big.Int).Add(one, disp), resNeg), 1)
}

func UnitMul(f Format, a, b uint64) OpResult  { return unitGeo(f, a, b, geoMul, overflowAutoRebase) }
func UnitMulSat(f Format, a, b uint64) uint64 { return unitGeo(f, a, b, geoMul, overflowSaturate).Word }
func UnitDiv(f Format, a, b uint64) OpResult  { return unitGeo(f, a, b, geoDiv, overflowAutoRebase) }
func UnitDivSat(f Format, a, b uint64) uint64 { return unitGeo(f, a, b, geoDiv, overflowSaturate).Word }
func UnitRecip(f Format, a uint64) OpResult   { return UnitDiv(f, f.One, a) }
func UnitRecipSat(f Format, a uint64) uint64  { return UnitDivSat(f, f.One, a) }

func logOffsetSpecial(f Format, a, b uint64) (OpResult, bool) {
	if a == f.Nan || b == f.Nan {
		return makeOpResult(f, f.Nan, 1), true
	}
	aInf := a == f.PosInf || a == f.NegInf
	bInf := b == f.PosInf || b == f.NegInf
	if aInf && bInf {
		if a == b {
			return makeOpResult(f, a, 1), true
		}
		return makeOpResult(f, f.Nan, 1), true
	}
	if aInf {
		return makeOpResult(f, a, 1), true
	}
	if bInf {
		return makeOpResult(f, b, 1), true
	}
	if a == f.Zero {
		return makeOpResult(f, b, 1), true
	}
	if b == f.Zero {
		return makeOpResult(f, a, 1), true
	}
	return OpResult{}, false
}

func rebaseLogOffsetOverflow(f Format, w uint64, resNeg bool) OpResult {
	mpNeg := f.Msb - 1
	var dRes uint64
	if resNeg {
		dRes = (mpNeg - w) & f.Mask
	} else {
		dRes = (w - f.Msb) & f.Mask
	}
	maxD := f.LargestPos - f.Msb
	k := 1 + (dRes-1)/maxD
	q := dRes / k
	r := dRes % k
	if r >= k-r {
		q++
	}
	outFmt := f.Scaled(k)
	var wReb uint64
	if resNeg {
		wReb = mpNeg - q
	} else {
		wReb = f.Msb + q
	}
	return makeOpResult(outFmt, wReb, k)
}

// Virtual sign-mirror offset ops (P00F.vadd across mp_pos=MSB, mp_neg=MSB-1).
// Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (sameSign ^ carry).
func logOffsetAddWithMode(f Format, a, b uint64, mode overflowMode) OpResult {
	mask := f.Mask
	A, B := a&mask, b&mask
	if res, handled := logOffsetSpecial(f, A, B); handled {
		return res
	}
	msb := f.Msb
	sum := A + B
	carry := sum < A || sum > mask
	if !carry && sum == mask {
		return makeOpResult(f, f.Zero, 1)
	}
	sameSign := ((A ^ B) & msb) == 0
	var cin uint64
	if sameSign != carry {
		cin = 1
	}
	w := (sum - msb + cin) & mask
	if !sameSign {
		return makeOpResult(f, w, 1)
	}
	resNeg := A < msb
	inRange := (resNeg && w >= 2 && w < msb) || (!resNeg && w >= msb && w <= f.LargestPos)
	if inRange {
		return makeOpResult(f, w, 1)
	}
	if mode == overflowSaturate {
		if resNeg {
			return makeOpResult(f, f.NegInf, 1)
		}
		return makeOpResult(f, f.PosInf, 1)
	}
	return rebaseLogOffsetOverflow(f, w, resNeg)
}

func LogOffsetAdd(f Format, a, b uint64) OpResult {
	return logOffsetAddWithMode(f, a, b, overflowAutoRebase)
}

func LogOffsetAddSat(f Format, a, b uint64) uint64 {
	return logOffsetAddWithMode(f, a, b, overflowSaturate).Word
}

func LogOffsetNeg(f Format, a uint64) uint64       { return f.SbpNeg(a) }
func LogOffsetSub(f Format, a, b uint64) OpResult  { return LogOffsetAdd(f, a, f.SbpNeg(b)) }
func LogOffsetSubSat(f Format, a, b uint64) uint64 { return LogOffsetAddSat(f, a, f.SbpNeg(b)) }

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
	kBig := ceilDivBig(new(big.Int).Abs(d), maxD)
	k := kBig.Uint64()
	w := new(big.Int).Add(m, RoundHalfAway(d, kBig)).Uint64()
	return makeOpResult(f.Scaled(k), w, k)
}

func overflowRecoverLo(f Format, m *big.Int) *big.Int {
	if m.Cmp(u64ToBig(f.Msb)) >= 0 {
		return u64ToBig(f.SmallestPos)
	}
	return u64ToBig(f.LargestNeg)
}

func OverflowRecoverAdd(f Format, m *big.Int, a, b uint64) RecoverResult {
	return OverflowRecoverOp(f, m, LineAdd(m, u64ToBig(a), u64ToBig(b)), overflowRecoverLo(f, m), u64ToBig(f.LargestPos))
}

func OverflowRecoverSub(f Format, m *big.Int, a, b uint64) RecoverResult {
	return OverflowRecoverOp(f, m, LineSub(m, u64ToBig(a), u64ToBig(b)), overflowRecoverLo(f, m), u64ToBig(f.LargestPos))
}
