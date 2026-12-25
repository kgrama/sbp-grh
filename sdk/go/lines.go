// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// Pure-SBP-Word N01-N33 1D Lines (P00F-only, zero offset decoding, zero IEEE floats).
// Every operation takes and returns Word values and computes strictly via P00F
// primitives (Add/Sub/Mul/Div/Neg/Recip/Classify/WlineAdd/WlineSub/KleinMirror).
package sbp

import "math/bits"

type WDiv struct{ Q, R Word }
type Rat struct{ Num, Den Word }
type Mat2 struct{ M11, M12, M21, M22 Word }
type Triple struct{ A, B, C Word }
type EisInt struct{ A, B Word }
type EisParity struct {
	I, J Word
	Odd  bool
}
type Chi5Polar struct {
	IsZero bool
	Theta  uint64
}
type Chi5ReIm struct{ Re, Im Word }
type EcPointMod struct {
	Inf  bool
	X, Y Word
}
type DffStep struct {
	Num, Den    Word
	IsNonlinear bool
}
type Metric2 struct{ G11, G12, G22 Word }
type Vec2 struct{ V1, V2 Word }

func linesMaskW(w uint8) uint64 {
	if w == 0 {
		return 0
	}
	if w >= 64 {
		return ^uint64(0)
	}
	return (uint64(1) << w) - 1
}

// ============================================================================
// CORE P00F SBP-WORD COMBINATORS (ZERO OFFSET DECODING)
// ============================================================================

func WordMake(f Format, bitsVal uint64) Word { return NewWord(f, bitsVal) }
func wordMakeID(id uint16, bitsVal uint64) Word { return WordFromID(id, bitsVal&FmtGet(id).Mask) }
func wordZeroID(id uint16) Word { return WordFromID(id, FmtGet(id).Zero) }
func wordOneID(id uint16) Word { return WordFromID(id, FmtGet(id).One) }
func wordNegOneID(id uint16) Word { return WordFromID(id, FmtGet(id).NegOne) }
func wordStepID(id uint16) Word { return WordFromID(id, FmtGet(id).Msb+1) }
func wordNanID(id uint16) Word { return WordFromID(id, FmtGet(id).Nan) }
func wlFromStepID(id uint16, k int64) Word { if k == 0 { return wordZeroID(id) }; f := FmtGet(id); if k > 0 { return wordMakeID(id, WlineAdd(f.Width, 0, f.Msb, uint64(k))) }; mag := uint64(-(k+1)) + 1; return wordMakeID(id, WlineSub(f.Width, 0, f.Msb-1, mag)) }
func WordZero(f Format) Word                { return NewWord(f, f.Zero) }
func WordOne(f Format) Word                 { return NewWord(f, f.One) }
func WordNegOne(f Format) Word              { return NewWord(f, f.NegOne) }
func WordStep(f Format) Word                { return NewWord(f, f.Msb+1) }
func WordNan(f Format) Word                 { return NewWord(f, f.Nan) }

func WordIsZero(a Word) bool { return a.Fmt().Classify(a.Bits) == ClassZero }
func WordIsPos(a Word) bool  { return a.Fmt().Classify(a.Bits) == ClassFinitePos }
func WordIsNeg(a Word) bool  { return a.Fmt().Classify(a.Bits) == ClassFiniteNeg }
func WordIsFinite(a Word) bool {
	c := a.Fmt().Classify(a.Bits)
	return c == ClassZero || c == ClassFiniteNeg || c == ClassFinitePos
}

func wlToStep(a Word) int64 {
	v := a.Bits & a.Fmt().Mask
	switch a.Fmt().Classify(a.Bits) {
	case ClassFinitePos:
		return int64(WlineSub(a.Fmt().Width, 0, v, a.Fmt().Msb))
	case ClassFiniteNeg:
		return -int64(WlineSub(a.Fmt().Width, 0, a.Fmt().Msb-1, v))
	default:
		return 0
	}
}

func wlFromStep(f Format, k int64) Word {
	if k == 0 {
		return WordZero(f)
	}
	if k > 0 {
		return NewWord(f, WlineAdd(f.Width, 0, f.Msb, uint64(k)))
	}
	mag := uint64(-(k + 1)) + 1
	return NewWord(f, WlineSub(f.Width, 0, f.Msb-1, mag))
}

func wlFloorDivI64(num, den int64) int64 {
	if den < 0 {
		num, den = -num, -den
	}
	if num >= 0 {
		return num / den
	}
	return -((-num + den - 1) / den)
}

func wlSdivI64(a, b int64) int64 {
	if b == 0 {
		return 0
	}
	if b > 0 {
		return wlFloorDivI64(2*a+b, 2*b)
	}
	return -wlFloorDivI64(2*a-b, -2*b)
}

func wlModEucI64(a, m int64) int64 {
	r := a % m
	if r < 0 {
		return r + m
	}
	return r
}

func wlGcdU64(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func wlClsRank(c WordClass) int {
	switch c {
	case ClassNegInf:
		return -2
	case ClassFiniteNeg:
		return -1
	case ClassFinitePos:
		return 1
	case ClassPosInf:
		return 2
	default:
		return 0
	}
}

func WordCmp(a, b Word) int {
	ca, cb := a.Fmt().Classify(a.Bits), b.Fmt().Classify(b.Bits)
	if ca == ClassNaN || cb == ClassNaN {
		return 0
	}
	if a.FmtID == b.FmtID {
		if ca != cb {
			if wlClsRank(ca) < wlClsRank(cb) {
				return -1
			}
			return 1
		}
		va, vb := a.Bits&a.Fmt().Mask, b.Bits&b.Fmt().Mask
		if va < vb {
			return -1
		}
		if va > vb {
			return 1
		}
		return 0
	}
	d := a.Sub(b)
	switch d.Fmt().Classify(d.Bits) {
	case ClassFinitePos, ClassPosInf:
		return 1
	case ClassFiniteNeg, ClassNegInf:
		return -1
	default:
		return 0
	}
}

func WordAbs(a Word) Word {
	c := a.Fmt().Classify(a.Bits)
	if c == ClassFiniteNeg || c == ClassNegInf {
		return a.Neg()
	}
	return a
}

func WordScaleNat(a Word, n uint64) Word {
	if n == 0 || WordIsZero(a) {
		return wordZeroID(a.FmtID)
	}
	if n == 1 {
		return a
	}
	return wlFromStepID(a.FmtID, wlToStep(a)*int64(n))
}

func WordFromSteps(f Format, k int64) Word { return wlFromStep(f, k) }

func WordDivmod(a, b Word) WDiv {
	if !WordIsFinite(a) || !WordIsPos(b) {
		z := wordZeroID(a.FmtID)
		return WDiv{Q: z, R: z}
	}
	x, y := wlToStep(a), wlToStep(b)
	if y <= 0 {
		z := wordZeroID(a.FmtID)
		return WDiv{Q: z, R: z}
	}
	q := wlFloorDivI64(x, y)
	return WDiv{Q: wlFromStepID(a.FmtID, q), R: wlFromStepID(a.FmtID, x-q*y)}
}

func WordModEuc(a, m Word) Word {
	if !WordIsFinite(a) || !WordIsPos(m) {
		return wordZeroID(a.FmtID)
	}
	mv := wlToStep(m)
	if mv <= 0 {
		return wordZeroID(a.FmtID)
	}
	return wlFromStepID(a.FmtID, wlModEucI64(wlToStep(a), mv))
}

func WordRingMul(a, b Word) Word {
	if !WordIsFinite(a) || !WordIsFinite(b) {
		return wordNanID(a.FmtID)
	}
	return wlFromStepID(a.FmtID, wlToStep(a)*wlToStep(b))
}

func WordRingMulMod(a, b, m Word) Word {
	if !WordIsPos(m) {
		return wordZeroID(m.FmtID)
	}
	mv := wlToStep(m)
	if mv <= 0 {
		return wordZeroID(m.FmtID)
	}
	xv := wlModEucI64(wlToStep(a), mv)
	yv := wlModEucI64(wlToStep(b), mv)
	return wlFromStepID(m.FmtID, (xv*yv)%mv)
}

func WordRingPow(base Word, exp uint64) Word {
	res := int64(1)
	cur := wlToStep(base)
	for exp > 0 {
		if exp&1 == 1 {
			res *= cur
		}
		exp >>= 1
		if exp > 0 {
			cur *= cur
		}
	}
	return wlFromStepID(base.FmtID, res)
}

func WordRingPowMod(base, expW, m Word) Word {
	if !WordIsPos(m) {
		return wordZeroID(m.FmtID)
	}
	mv := wlToStep(m)
	if mv <= 0 {
		return wordZeroID(m.FmtID)
	}
	res := int64(1) % mv
	cur := wlModEucI64(wlToStep(base), mv)
	ev := wlToStep(expW)
	var e uint64
	if ev < 0 {
		e = uint64(-(ev + 1)) + 1
	} else {
		e = uint64(ev)
	}
	for e > 0 {
		if e&1 == 1 {
			res = (res * cur) % mv
		}
		e >>= 1
		if e > 0 {
			cur = (cur * cur) % mv
		}
	}
	return wlFromStepID(m.FmtID, res)
}

func WordSdiv(a, b Word) Word {
	if WordIsZero(b) || !WordIsFinite(a) || !WordIsFinite(b) {
		return wordZeroID(a.FmtID)
	}
	return wlFromStepID(a.FmtID, wlSdivI64(wlToStep(a), wlToStep(b)))
}

func WordSrem(a, b Word) Word {
	if WordIsZero(b) || !WordIsFinite(a) || !WordIsFinite(b) {
		return wordZeroID(a.FmtID)
	}
	x, y := wlToStep(a), wlToStep(b)
	return wlFromStepID(a.FmtID, x-wlSdivI64(x, y)*y)
}

func WordGcd(a, b Word) Word {
	x, y := wlToStep(a), wlToStep(b)
	var ax, ay uint64
	if x < 0 {
		ax = uint64(-(x + 1)) + 1
	} else {
		ax = uint64(x)
	}
	if y < 0 {
		ay = uint64(-(y + 1)) + 1
	} else {
		ay = uint64(y)
	}
	return wlFromStepID(a.FmtID, int64(wlGcdU64(ax, ay)))
}

func WordModInverse(a, m Word) (Word, bool) {
	if !WordIsPos(m) {
		return wordZeroID(m.FmtID), false
	}
	r0, r1 := wlToStep(a), wlToStep(m)
	if r1 <= 0 {
		return wordZeroID(m.FmtID), false
	}
	mv, s0, s1 := r1, int64(1), int64(0)
	for r1 != 0 {
		q := wlSdivI64(r0, r1)
		r0, r1 = r1, r0-q*r1
		s0, s1 = s1, s0-q*s1
	}
	if r0 < 0 {
		r0, s0 = -r0, -s0
	}
	if r0 != 1 {
		return wordZeroID(m.FmtID), false
	}
	return wlFromStepID(m.FmtID, wlModEucI64(s0, mv)), true
}

func wlRadical(n Word) Word {
	x := wlToStep(n)
	if x <= 1 {
		return wordStepID(n.FmtID)
	}
	rad := int64(1)
	for d := int64(2); d <= x/d; d++ {
		if x%d == 0 {
			rad *= d
			for x%d == 0 {
				x /= d
			}
		}
	}
	if x > 1 {
		rad *= x
	}
	return wlFromStepID(n.FmtID, rad)
}

func wlVonMangoldtBase(n Word) Word {
	x := wlToStep(n)
	if x <= 1 {
		return wordStepID(n.FmtID)
	}
	for d := int64(2); d <= x/d; d++ {
		if x%d == 0 {
			for x%d == 0 {
				x /= d
			}
			if x == 1 {
				return wlFromStepID(n.FmtID, d)
			}
			return wordStepID(n.FmtID)
		}
	}
	return wlFromStepID(n.FmtID, x)
}

// ============================================================================
// N01-N08
// ============================================================================

func N01NotSign(c Word) Word { return wordMakeID(c.FmtID, KleinMirror(*c.Fmt(), c.Bits, true, false)) }
func N01NotMult(c Word) Word { return wordMakeID(c.FmtID, KleinMirror(*c.Fmt(), c.Bits, false, true)) }
func N01NotMsb(c Word) Word  { return wordMakeID(c.FmtID, KleinMirror(*c.Fmt(), c.Bits, true, true)) }
func N01Disp2(c Word) Word   { return c.Add(c) }
func N01Chamber2(c Word) uint8 {
	if c.Fmt().Width < 2 {
		return 0
	}
	return uint8(((c.Bits & c.Fmt().Mask) >> (c.Fmt().Width - 2)) & 3)
}
func N01QuarterShift(c Word) Word {
	if c.Fmt().Width < 2 {
		return wordZeroID(c.FmtID)
	}
	return wordMakeID(c.FmtID, WlineAdd(c.Fmt().Width, 0, c.Bits&c.Fmt().Mask, uint64(1)<<(c.Fmt().Width-2)))
}
func N01SignedWord(c Word) Word {
	v := c.Bits & c.Fmt().Mask
	h := c.Fmt().Msb
	if v < h {
		return wordMakeID(c.FmtID, v)
	}
	magOff := WlineSub(c.Fmt().Width, 0, v, h)
	return wordMakeID(c.FmtID, h+magOff).Add(wordStepID(c.FmtID))
}
func N01OfSignedWord(k Word) Word {
	if WordIsNeg(k) {
		return wordMakeID(k.FmtID, k.Bits&k.Fmt().Mask)
	}
	adj := k.Sub(wordStepID(k.FmtID))
	return wordMakeID(k.FmtID, (adj.Bits&k.Fmt().Mask)|k.Fmt().Msb)
}

func N02IsDisk(r Word) bool     { return WordIsPos(r) && WordCmp(r, wordOneID(r.FmtID)) < 0 }
func N02IsExterior(r Word) bool { return WordIsPos(r) && WordCmp(r, wordOneID(r.FmtID)) >= 0 }
func N02RadRecip(r Word) Word   { return r.Recip() }
func N02ScalarToRho(w Word) Word {
	if w.Fmt().Width < 2 {
		return wordZeroID(w.FmtID)
	}
	return wordMakeID(w.FmtID, WlineSub(w.Fmt().Width, 0, w.Bits&w.Fmt().Mask, uint64(1)<<(w.Fmt().Width-2)))
}

func N03PhaseRot90(t Word) Word { return N01QuarterShift(t) }
func N03PhaseConj(t Word) Word  { return N01NotSign(t) }
func N03PhaseNeg(t Word) Word   { return N01NotMsb(t) }
func N03PhaseImag(t Word) Word  { return N01NotMult(t) }
func N03PhaseDisp2(t Word) Word {
	return wordMakeID(t.FmtID, WlineAdd(t.Fmt().Width, 0, WlineAdd(t.Fmt().Width, 0, t.Bits, t.Bits), 1))
}

func N04GrayNotSign(g Word) Word {
	if g.Fmt().Width < 1 {
		return wordZeroID(g.FmtID)
	}
	return wordMakeID(g.FmtID, (g.Bits&g.Fmt().Mask)^(uint64(1)<<(g.Fmt().Width-1)))
}
func N04GrayNotMult(g Word) Word {
	if g.Fmt().Width < 2 {
		return wordZeroID(g.FmtID)
	}
	return wordMakeID(g.FmtID, (g.Bits&g.Fmt().Mask)^(uint64(1)<<(g.Fmt().Width-2)))
}
func N04GrayNotMsb(g Word) Word {
	if g.Fmt().Width < 2 {
		return wordZeroID(g.FmtID)
	}
	top2 := (uint64(1) << (g.Fmt().Width - 1)) | (uint64(1) << (g.Fmt().Width - 2))
	return wordMakeID(g.FmtID, (g.Bits&g.Fmt().Mask)^top2)
}
func N04GrayCircleStepXor(t Word) Word {
	v := t.Bits & t.Fmt().Mask
	return wordMakeID(t.FmtID, GrayEncode(v)^GrayEncode(WlineAdd(t.Fmt().Width, 0, v, 1)))
}

func N05Crebase(m, x, num, den Word) Word {
	if WordIsZero(den) {
		return m
	}
	return m.Add(x.Sub(m).Mul(num).Div(den))
}
func N05Lerp(a, b, num, den Word) Word { return N05Crebase(a, b, num, den) }
func N05MobiusUToR(u Word) Rat {
	one := wordOneID(u.FmtID)
	return Rat{Num: u.Sub(one), Den: u.Add(one)}
}

func N06NotRebase(b Word) Word         { return b.Recip() }
func N06IsFine(b Word) bool            { return N02IsDisk(b) }
func N06IsCoarse(b Word) bool          { return N02IsExterior(b) }
func N06RebaseCompose(b1, b2 Word) Word { return b1.Mul(b2) }
func N06RebaseRatio(b1, b2 Word) Word   { return b1.Div(b2) }

func wlRadIsDisk(w uint8, r uint64) bool {
	if w < 3 {
		return false
	}
	v := r & linesMaskW(w)
	return v >= 2 && v < (uint64(1)<<(w-1))
}
func wlRadIsExt(w uint8, r uint64) bool {
	if w < 3 {
		return false
	}
	m := linesMaskW(w)
	v := r & m
	return v >= (uint64(1)<<(w-1)) && v <= m-2
}
func N07CxSpiralStep(wr, wt uint8, w uint64) uint64 { return WlineAdd(wr+wt, 0, w, 1) }
func N07CxGrayRecip(wr, wt uint8, g uint64) uint64 {
	w := wr + wt
	if w < 1 {
		return 0
	}
	return (g & linesMaskW(w)) ^ (uint64(1) << (w - 1))
}
func N07CxIsDisk(wr, wt uint8, w uint64) bool {
	if wt >= 64 {
		return false
	}
	return wlRadIsDisk(wr, (w&linesMaskW(wr+wt))>>wt)
}
func N07CxIsExterior(wr, wt uint8, w uint64) bool {
	if wt >= 64 {
		return false
	}
	return wlRadIsExt(wr, (w&linesMaskW(wr+wt))>>wt)
}
func N07CxIsSentinel(wr, wt uint8, w uint64) bool {
	return !N07CxIsDisk(wr, wt, w) && !N07CxIsExterior(wr, wt, w)
}

func N08SentNeg(s uint8) uint8 { return Sentinel2Neg(s & 3) }
func N08SentAdd(a, b uint8) uint8 {
	x, y := a&3, b&3
	if x == 3 || y == 3 {
		return 3
	}
	if x == 0 {
		return y
	}
	if y == 0 {
		return x
	}
	if x == y {
		return x
	}
	return 3
}
func N08SentMul(a, b uint8) uint8 {
	x, y := a&3, b&3
	if x == 3 || y == 3 {
		return 3
	}
	if x == 0 && y == 0 {
		return 0
	}
	if x == 0 || y == 0 {
		return 3
	}
	if x == y {
		return 2
	}
	return 1
}
func N08SentRecip(s uint8) uint8 {
	switch s & 3 {
	case 0:
		return 2
	case 1, 2:
		return 0
	default:
		return 3
	}
}
func N08SentEmbed(f Format, s uint8) Word {
	switch s & 3 {
	case 0:
		return WordZero(f)
	case 1:
		return NewWord(f, f.NegInf)
	case 2:
		return NewWord(f, f.PosInf)
	default:
		return WordNan(f)
	}
}
func N08SentProject(w Word) (uint8, bool) {
	c := w.Bits & w.Fmt().Mask
	switch c {
	case w.Fmt().Zero:
		return 0, true
	case w.Fmt().NegInf:
		return 1, true
	case w.Fmt().PosInf:
		return 2, true
	case w.Fmt().Nan:
		return 3, true
	default:
		return 0, false
	}
}

// ============================================================================
// N09-N16
// ============================================================================

func N09RadialDecay(logWord, sn, sd Word) Word {
	if WordIsZero(sd) || !WordIsPos(logWord) {
		return wordNanID(logWord.FmtID)
	}
	if WordCmp(sn, sd) == 0 {
		return logWord.Recip()
	}
	if WordIsZero(sn) {
		return wordOneID(logWord.FmtID)
	}
	if WordCmp(sn, sd.Neg()) == 0 {
		return logWord
	}
	inv := logWord.Recip()
	one := wordOneID(inv.FmtID)
	dInv := inv.Sub(one)
	return one.Add(WordSdiv(WordRingMul(dInv, sn), sd))
}

func N09aSpf(n Word) Word {
	step := wordStepID(n.FmtID)
	if !WordIsPos(n) {
		return wordZeroID(n.FmtID)
	}
	if WordCmp(n, step) == 0 {
		return step
	}
	d := step.Add(step)
	for i := 0; i < 512 && WordCmp(WordRingMul(d, d), n) <= 0; i++ {
		if WordIsZero(WordModEuc(n, d)) {
			return d
		}
		d = d.Add(step)
	}
	return n
}

func N09aIsPrime(n Word) bool {
	step := wordStepID(n.FmtID)
	return WordCmp(n, step.Add(step)) >= 0 && WordCmp(N09aSpf(n), n) == 0
}

func N09aSieveCoprime(primes []Word, n Word) bool {
	for _, p := range primes {
		if WordIsPos(p) && WordIsZero(WordModEuc(n, p)) {
			return false
		}
	}
	return true
}

func N09bSbpRiemannSum(f Format, words []Word) Word {
	acc := WordZero(f)
	for _, w := range words {
		acc = acc.Add(w)
	}
	return acc
}

func N10PhaseOscPolar(f Format, rhoDisp, sn, sd, tn, td Word) Vec2 {
	dr := WordZero(f)
	if !WordIsZero(sd) {
		dr = WordSdiv(WordRingMul(rhoDisp, sn), sd)
	}
	dt := WordZero(f)
	if !WordIsZero(td) {
		dt = WordSdiv(WordRingMul(rhoDisp, tn), td)
	}
	return Vec2{V1: WordOne(f).Sub(dr), V2: dt.Neg()}
}

func N11GaussKernel(tNum, tDen, d Word) Word {
	if WordIsZero(tDen) {
		return wordNanID(tNum.FmtID)
	}
	d2 := WordRingMul(d, d)
	stepD := WordRingMul(d2, wlFromStepID(tNum.FmtID, int64(tNum.Fmt().Rdx)))
	return wordOneID(tNum.FmtID).Sub(WordSdiv(WordRingMul(tNum, stepD), tDen))
}
func N11GaussTimeMirror(tNum, tDen Word) Rat { return Rat{Num: tDen, Den: tNum} }

func N12QlegNegOne(p Word) Word {
	step := wordStepID(p.FmtID)
	two := step.Add(step)
	if WordCmp(p, two) <= 0 || WordIsZero(WordModEuc(p, two)) {
		return wordZeroID(p.FmtID)
	}
	halfPm1 := WordDivmod(p.Sub(step), two).Q
	if WordIsZero(WordModEuc(halfPm1, two)) {
		return wordOneID(p.FmtID)
	}
	return wordNegOneID(p.FmtID)
}

func N12Binom(n, k Word) Word {
	step := wordStepID(n.FmtID)
	if WordIsNeg(k) || WordCmp(k, n) > 0 {
		return wordZeroID(n.FmtID)
	}
	nk := n.Sub(k)
	if WordCmp(k, nk) > 0 {
		k = nk
	}
	res := step
	i := wordZeroID(n.FmtID)
	for iter := 0; iter < 512 && WordCmp(i, k) < 0; iter++ {
		res = WordRingMul(res, n.Sub(i))
		i = i.Add(step)
		res = WordDivmod(res, i).Q
	}
	return res
}

func N13Sdiv(a, b Word) Word { return WordSdiv(a, b) }
func N13Srem(a, b Word) Word { return WordSrem(a, b) }
func N13Mat2Mul(a, b Mat2) Mat2 {
	return Mat2{
		M11: a.M11.Mul(b.M11).Add(a.M12.Mul(b.M21)),
		M12: a.M11.Mul(b.M12).Add(a.M12.Mul(b.M22)),
		M21: a.M21.Mul(b.M11).Add(a.M22.Mul(b.M21)),
		M22: a.M21.Mul(b.M12).Add(a.M22.Mul(b.M22)),
	}
}
func N13Mat2Det(a Mat2) Word   { return a.M11.Mul(a.M22).Sub(a.M12.Mul(a.M21)) }
func N13Mat2Trace(a Mat2) Word { return a.M11.Add(a.M22) }
func N13KuttakaMat(q Word) Mat2 {
	return Mat2{M11: wordZeroID(q.FmtID), M12: wordOneID(q.FmtID), M21: wordOneID(q.FmtID), M22: q.Neg()}
}
func N13Mat2EulerPoly(a Mat2, z Word) Word {
	return wordOneID(z.FmtID).Sub(N13Mat2Trace(a).Mul(z)).Add(N13Mat2Det(a).Mul(z.Mul(z)))
}
func N13bGcfEval(a, b []Word, k int) Rat {
	p0, q0 := b[0], wordOneID(b[0].FmtID)
	if k == 0 {
		return Rat{Num: p0, Den: q0}
	}
	p1, q1 := b[1].Mul(p0).Add(a[1]), b[1]
	for j := 2; j <= k; j++ {
		pn := b[j].Mul(p1).Add(a[j].Mul(p0))
		qn := b[j].Mul(q1).Add(a[j].Mul(q0))
		p0, q0, p1, q1 = p1, q1, pn, qn
	}
	return Rat{Num: p1, Den: q1}
}
func N13cRamExpPade(u, v Word, k int) Rat {
	p0, q0 := wordOneID(u.FmtID), wordZeroID(u.FmtID)
	p1, q1 := WordScaleNat(v, 2), wordOneID(u.FmtID)
	aj := u.Mul(u)
	for j := 1; j <= k; j++ {
		bj := WordScaleNat(v, uint64(4*j+2))
		pn := bj.Mul(p1).Add(aj.Mul(p0))
		qn := bj.Mul(q1).Add(aj.Mul(q0))
		p0, q0, p1, q1 = p1, q1, pn, qn
	}
	uq := u.Mul(q1)
	return Rat{Num: p1.Add(uq), Den: p1.Sub(uq)}
}
func N13dCubicKuttakaStep(a, b, c Word) Triple {
	if WordIsZero(c) {
		return Triple{A: a, B: b, C: wordZeroID(c.FmtID)}
	}
	q2 := wordZeroID(b.FmtID)
	if !WordIsZero(b) {
		q2 = WordSdiv(a, b)
	}
	r2 := a.Sub(WordRingMul(q2, b))
	return Triple{A: b, B: c, C: WordSrem(r2, c)}
}
func N13dPadovan(f Format, k int) Word {
	step := WordStep(f)
	if k <= 2 {
		return step
	}
	p0, p1, p2 := step, step, step
	for i := 3; i <= k; i++ {
		pn := p0.Add(p1)
		p0, p1, p2 = p1, p2, pn
	}
	return p2
}
func N13eDtupleStep(t []Word) {
	d := len(t)
	if d < 2 || WordIsZero(t[d-1]) {
		return
	}
	rem := t[0]
	for i := 1; i+1 < d; i++ {
		if !WordIsZero(t[i]) {
			rem = rem.Sub(WordRingMul(WordSdiv(rem, t[i]), t[i]))
		}
	}
	rNew := WordSrem(rem, t[d-1])
	for i := 0; i+1 < d; i++ {
		t[i] = t[i+1]
	}
	t[d-1] = rNew
}
func N13fCoprimePart(f, m Word) Word {
	if !WordIsPos(m) || !WordIsPos(f) {
		return wordZeroID(m.FmtID)
	}
	step := wordStepID(m.FmtID)
	r := m
	for i := 0; i < 64; i++ {
		g := WordGcd(r, f)
		if WordCmp(g, step) <= 0 {
			break
		}
		r = WordDivmod(r, g).Q
	}
	return r
}
func N13fCoprimeLift(n, f, m Word) Word {
	if !WordIsPos(f) || !WordIsPos(m) {
		return wordZeroID(f.FmtID)
	}
	step := wordStepID(f.FmtID)
	mCop := N13fCoprimePart(f, m)
	n0 := WordModEuc(n, f)
	if WordCmp(mCop, step) <= 0 {
		return n0
	}
	inv, ok := WordModInverse(f, mCop)
	if !ok {
		return n0
	}
	k := WordModEuc(WordRingMul(step.Sub(n0), inv), mCop)
	return n0.Add(WordRingMul(f, k))
}

func N14DivisorCount(n Word) Word {
	if !WordIsPos(n) {
		return wordZeroID(n.FmtID)
	}
	step := wordStepID(n.FmtID)
	two := step.Add(step)
	cnt := wordZeroID(n.FmtID)
	d := step
	for i := 0; i < 512 && WordCmp(WordRingMul(d, d), n) <= 0; i++ {
		dm := WordDivmod(n, d)
		if WordIsZero(dm.R) {
			if WordCmp(dm.Q, d) == 0 {
				cnt = cnt.Add(step)
			} else {
				cnt = cnt.Add(two)
			}
		}
		d = d.Add(step)
	}
	return cnt
}
func N14DivisorSum(n Word) Word {
	if !WordIsPos(n) {
		return wordZeroID(n.FmtID)
	}
	step := wordStepID(n.FmtID)
	sum := wordZeroID(n.FmtID)
	d := step
	for i := 0; i < 512 && WordCmp(WordRingMul(d, d), n) <= 0; i++ {
		dm := WordDivmod(n, d)
		if WordIsZero(dm.R) {
			sum = sum.Add(d)
			if WordCmp(dm.Q, d) != 0 {
				sum = sum.Add(dm.Q)
			}
		}
		d = d.Add(step)
	}
	return sum
}

func N15ChebyshevLcm(x Word) Word {
	step := wordStepID(x.FmtID)
	res := step
	i := step.Add(step)
	for iter := 0; iter < 512 && WordCmp(i, x) <= 0; iter++ {
		g := WordGcd(res, i)
		res = WordRingMul(WordDivmod(res, g).Q, i)
		i = i.Add(step)
	}
	return res
}
func N15ChebyshevThetaPrimorial(x Word) Word {
	step := wordStepID(x.FmtID)
	res := step
	i := step.Add(step)
	for iter := 0; iter < 512 && WordCmp(i, x) <= 0; iter++ {
		if N09aIsPrime(i) {
			res = WordRingMul(res, i)
		}
		i = i.Add(step)
	}
	return res
}
func N15VonMangoldtSbp(baseLogWord, n Word) Word {
	if WordCmp(wlVonMangoldtBase(n), wordStepID(n.FmtID)) > 0 {
		return baseLogWord
	}
	return wordOneID(baseLogWord.FmtID)
}

func N16IsSquarefree(n Word) bool { return WordIsPos(n) && WordCmp(wlRadical(n), n) == 0 }
func N16RadProduct(a, b, c Word) Word {
	step := wordStepID(a.FmtID)
	if !WordIsPos(a) || !WordIsPos(b) || !WordIsPos(c) {
		return step
	}
	r1 := wlRadical(a)
	r12 := WordRingMul(r1, wlRadical(N13fCoprimePart(r1, b)))
	return WordRingMul(r12, wlRadical(N13fCoprimePart(r12, c)))
}

// ============================================================================
// N17-N33
// ============================================================================

func N17aMat2Gram(a Mat2) Metric2 {
	return Metric2{
		G11: a.M11.Mul(a.M11).Add(a.M21.Mul(a.M21)),
		G12: a.M11.Mul(a.M12).Add(a.M21.Mul(a.M22)),
		G22: a.M12.Mul(a.M12).Add(a.M22.Mul(a.M22)),
	}
}
func N17aLatAdj(a Mat2) Mat2 { return Mat2{M11: a.M22, M12: a.M12.Neg(), M21: a.M21.Neg(), M22: a.M11} }
func N17aHeckeNeighbour(p, idx Word) Mat2 {
	if WordIsZero(idx) {
		return Mat2{M11: p, M12: wordZeroID(p.FmtID), M21: wordZeroID(p.FmtID), M22: wordOneID(p.FmtID)}
	}
	return Mat2{M11: wordOneID(p.FmtID), M12: idx.Sub(wordStepID(idx.FmtID)), M21: wordZeroID(p.FmtID), M22: p}
}

func N18GeomSum(nSteps int, x, y Word) Word {
	sum := wordZeroID(x.FmtID)
	ypow := wordOneID(x.FmtID)
	for i := 0; i < nSteps; i++ {
		sum = sum.Mul(x).Add(ypow)
		ypow = ypow.Mul(y)
	}
	return sum
}
func N18QuadEvalHom(a, b, c, p, q Word) Word {
	return a.Mul(p.Mul(p)).Add(b.Mul(p.Mul(q))).Add(c.Mul(q.Mul(q)))
}

func N19FrobPow(p, a, m Word) Word { return WordRingPowMod(a, p, m) }
func N19HenselInvStep(a, u, mSq Word) Word {
	step := wordStepID(a.FmtID)
	return WordModEuc(WordRingMul(u, step.Add(step).Sub(WordRingMul(a, u))), mSq)
}
func N19HenselSqrtStep(d, x, u, mSq Word) Word {
	return WordModEuc(x.Sub(WordRingMul(WordRingMul(x, x).Sub(d), u)), mSq)
}

func N20AffineMat(a, b Word) Mat2 {
	return Mat2{M11: a, M12: b, M21: wordZeroID(a.FmtID), M22: wordOneID(a.FmtID)}
}
func N20Coboundary(m, chiG, u Word) Word {
	return WordModEuc(WordRingMul(chiG.Sub(wordStepID(m.FmtID)), u), m)
}
func N20aCup11(m, chi2G, c1G, c2H Word) Word {
	return WordModEuc(WordRingMul(WordRingMul(c1G, chi2G), c2H), m)
}
func N20aNormSum(m, chiG Word, nSteps int) Word {
	if !WordIsPos(m) {
		return wordZeroID(m.FmtID)
	}
	step := wordStepID(m.FmtID)
	acc := wordZeroID(m.FmtID)
	pw := WordModEuc(step, m)
	ch := WordModEuc(chiG, m)
	for i := 0; i < nSteps; i++ {
		acc = WordModEuc(acc.Add(pw), m)
		pw = WordRingMulMod(pw, ch, m)
	}
	return acc
}

func N21SigmaPow(k uint64, n Word) Word {
	if !WordIsPos(n) {
		return wordZeroID(n.FmtID)
	}
	step := wordStepID(n.FmtID)
	sum := wordZeroID(n.FmtID)
	d := step
	for i := 0; i < 512 && WordCmp(WordRingMul(d, d), n) <= 0; i++ {
		dm := WordDivmod(n, d)
		if WordIsZero(dm.R) {
			sum = sum.Add(WordRingPow(d, k))
			if WordCmp(dm.Q, d) != 0 {
				sum = sum.Add(WordRingPow(dm.Q, k))
			}
		}
		d = d.Add(step)
	}
	return sum
}
func N21UhpCuspSteps(p, q Word) Word {
	step := wordStepID(p.FmtID)
	steps := wordZeroID(p.FmtID)
	for i := 0; i < 128 && !WordIsZero(q); i++ {
		r := WordSrem(p, q)
		p, q = q, r
		steps = steps.Add(step)
	}
	return steps
}
func N21aEisMul(x, y EisInt) EisInt {
	return EisInt{A: x.A.Mul(y.A).Sub(x.B.Mul(y.B)), B: x.A.Mul(y.B).Add(x.B.Mul(y.A)).Sub(x.B.Mul(y.B))}
}
func N21aEisConj(x EisInt) EisInt { return EisInt{A: x.A.Sub(x.B), B: x.B.Neg()} }
func N21aEisIsUnit(x EisInt) bool {
	norm := x.A.Mul(x.A).Sub(x.A.Mul(x.B)).Add(x.B.Mul(x.B))
	return WordCmp(norm, wordOneID(x.A.FmtID)) == 0
}
func N21aEisParityFwd(p EisParity) Vec2 {
	v2 := p.J.Add(p.J)
	if p.Odd {
		v2 = v2.Add(wordStepID(p.I.FmtID))
	}
	return Vec2{V1: p.I.Add(p.J), V2: v2}
}
func N21aEisParityInv(x, y Word) EisParity {
	step := wordStepID(x.FmtID)
	dm := WordDivmod(y, step.Add(step))
	return EisParity{I: x.Sub(dm.Q), J: dm.Q, Odd: !WordIsZero(dm.R)}
}

func N22WalshChar(k, x Word) Word {
	if bits.OnesCount64((k.Bits&x.Bits)&k.Fmt().Mask)&1 == 1 {
		return wordNegOneID(k.FmtID)
	}
	return wordOneID(k.FmtID)
}
func N22HadamardSequency(k, x Word) Word {
	return N22WalshChar(wordMakeID(k.FmtID, GrayEncode(k.Bits&k.Fmt().Mask)), x)
}

func N23IdeleNorm(arch Word, finWords []Word) Word {
	prod := wordOneID(arch.FmtID)
	for _, fw := range finWords {
		prod = prod.Mul(fw)
	}
	return arch.Div(prod)
}
func N23IdeleInv(a Word) Word { return a.Recip() }

func N24SpecMirror(m, t, sigma Word) Vec2 { return Vec2{V1: t, V2: m.Add(m).Sub(sigma)} }
func N24SpecQuadSum(f Format, cs []Word) Word {
	acc := WordZero(f)
	for _, c := range cs {
		acc = acc.Add(c.Mul(c))
	}
	return acc
}
func N24IdeleEven(w Word) Word { return w.Add(w.Neg()) }

func N25RayNorm2(lr, li Word) Word { return lr.Mul(lr).Add(li.Mul(li)) }
func N25AbelSumParts(f Format, a, w []Word) Word {
	n := len(a)
	if len(w) < n {
		n = len(w)
	}
	if n == 0 {
		return WordZero(f)
	}
	A, acc := WordZero(f), WordZero(f)
	for k := 0; k+1 < n; k++ {
		A = A.Add(a[k])
		acc = acc.Add(A.Mul(w[k].Sub(w[k+1])))
	}
	A = A.Add(a[n-1])
	return acc.Add(A.Mul(w[n-1]))
}

func N26Chi5Polar(wt uint8, n Word) Chi5Polar {
	step := wordStepID(n.FmtID)
	w1, w2 := step, step.Add(step)
	w3 := w2.Add(step)
	w5 := w3.Add(w2)
	r := WordModEuc(n, w5)
	if WordIsZero(r) {
		return Chi5Polar{IsZero: true, Theta: 0}
	}
	if wt < 2 {
		return Chi5Polar{IsZero: false, Theta: 0}
	}
	q := uint64(1) << (wt - 2)
	switch {
	case WordCmp(r, w1) == 0:
		return Chi5Polar{Theta: 0}
	case WordCmp(r, w2) == 0:
		return Chi5Polar{Theta: q}
	case WordCmp(r, w3) == 0:
		return Chi5Polar{Theta: 3 * q}
	default:
		return Chi5Polar{Theta: 2 * q}
	}
}
func N26Chi5ReIm(n Word) Chi5ReIm {
	step := wordStepID(n.FmtID)
	w1, w2 := step, step.Add(step)
	w3 := w2.Add(step)
	w5 := w3.Add(w2)
	r := WordModEuc(n, w5)
	z, o, no := wordZeroID(n.FmtID), wordOneID(n.FmtID), wordNegOneID(n.FmtID)
	switch {
	case WordCmp(r, w1) == 0:
		return Chi5ReIm{Re: o, Im: z}
	case WordCmp(r, w2) == 0:
		return Chi5ReIm{Re: z, Im: o}
	case WordCmp(r, w3) == 0:
		return Chi5ReIm{Re: z, Im: no}
	case WordIsZero(r):
		return Chi5ReIm{Re: z, Im: z}
	default:
		return Chi5ReIm{Re: no, Im: z}
	}
}
func N26Chi5PartialSum(n Word) Vec2 {
	step := wordStepID(n.FmtID)
	sr, si, k := wordZeroID(n.FmtID), wordZeroID(n.FmtID), step
	for i := 0; i < 512 && WordCmp(k, n) <= 0; i++ {
		c := N26Chi5ReIm(k)
		sr, si = sr.Add(c.Re), si.Add(c.Im)
		k = k.Add(step)
	}
	return Vec2{V1: sr, V2: si}
}

func N27DiscDiff(xs []Word, i int) Word { return xs[i+1].Sub(xs[i]) }
func N27CayleyU(a, b Word) Rat          { return Rat{Num: b.Sub(a), Den: b.Add(a)} }

func N28PellNorm(d, p, q Word) Word { return p.Mul(p).Sub(d.Mul(q.Mul(q))) }
func N28PellMul(d, p1, q1, p2, q2 Word) Vec2 {
	return Vec2{V1: p1.Mul(p2).Add(d.Mul(q1.Mul(q2))), V2: p1.Mul(q2).Add(q1.Mul(p2))}
}
func N28SinhOffset(w Word) Word { return w.Sub(w.Recip()) }
func N28LambertTanhCf(u, v Word, k int) Rat {
	p0, q0 := wordOneID(u.FmtID), wordZeroID(u.FmtID)
	p1, q1 := v, wordOneID(u.FmtID)
	aj := u.Mul(u)
	for j := 1; j <= k; j++ {
		bj := WordScaleNat(v, uint64(2*j+1))
		pn := bj.Mul(p1).Add(aj.Mul(p0))
		qn := bj.Mul(q1).Add(aj.Mul(q0))
		p0, q0, p1, q1 = p1, q1, pn, qn
	}
	return Rat{Num: u.Mul(q1), Den: p1}
}
func ramAtanhPq(a, b Word, k int) (Word, Word) {
	p0, q0 := wordOneID(a.FmtID), wordZeroID(a.FmtID)
	p1, q1 := b, wordOneID(a.FmtID)
	a2 := a.Mul(a)
	for j := 1; j <= k; j++ {
		bj := WordScaleNat(b, uint64(2*j+1))
		aj := WordScaleNat(a2, uint64(j*j)).Neg()
		pn := bj.Mul(p1).Add(aj.Mul(p0))
		qn := bj.Mul(q1).Add(aj.Mul(q0))
		p0, q0, p1, q1 = p1, q1, pn, qn
	}
	return p1, q1
}
func N28bRamAtanhCf(a, b Word, k int) Rat {
	p, q := ramAtanhPq(a, b, k)
	return Rat{Num: b.Mul(q), Den: p}
}
func N28bRamLnRatio(aVal, bVal Word, k int) Rat {
	a, b := bVal.Sub(aVal), bVal.Add(aVal)
	p, q := ramAtanhPq(a, b, k)
	return Rat{Num: WordScaleNat(a, 2).Mul(q), Den: p}
}

func N29PythagTriple(m, n Word) Triple {
	mm, nn := m.Mul(m), n.Mul(n)
	return Triple{A: mm.Sub(nn), B: WordScaleNat(m.Mul(n), 2), C: mm.Add(nn)}
}
func N29CurveGenus(d Word) Word {
	step := wordStepID(d.FmtID)
	two := step.Add(step)
	if WordCmp(d, step) < 0 {
		return wordZeroID(d.FmtID)
	}
	return WordDivmod(WordRingMul(d.Sub(step), d.Sub(two)), two).Q
}
func N29StereoCircle(p, q Word) Triple {
	pp, qq := p.Mul(p), q.Mul(q)
	return Triple{A: qq.Sub(pp), B: WordScaleNat(p.Mul(q), 2), C: qq.Add(pp)}
}
func N29StereoHyp(p, q Word) Triple {
	pp, qq := p.Mul(p), q.Mul(q)
	return Triple{A: qq.Add(pp), B: WordScaleNat(p.Mul(q), 2), C: qq.Sub(pp)}
}

func N30EcJInv(a, b Word) Rat {
	a34 := WordScaleNat(a.Mul(a).Mul(a), 4)
	return Rat{Num: WordScaleNat(a34, 1728), Den: a34.Add(WordScaleNat(b.Mul(b), 27))}
}
func N30EcOnCurve(a, b, x, y Word) bool {
	return WordCmp(y.Mul(y), x.Mul(x).Mul(x).Add(a.Mul(x)).Add(b)) == 0
}
func N30EcAddMod(p, a Word, p1, p2 EcPointMod) EcPointMod {
	z := wordZeroID(p.FmtID)
	inf := EcPointMod{Inf: true, X: z, Y: z}
	if p1.Inf {
		return p2
	}
	if p2.Inf {
		return p1
	}
	if WordCmp(p, wordStepID(p.FmtID)) <= 0 {
		return inf
	}
	x1, y1 := WordModEuc(p1.X, p), WordModEuc(p1.Y, p)
	x2, y2 := WordModEuc(p2.X, p), WordModEuc(p2.Y, p)
	var num, den Word
	if WordCmp(x1, x2) == 0 {
		if WordIsZero(WordModEuc(y1.Add(y2), p)) {
			return inf
		}
		num = WordModEuc(WordScaleNat(WordRingMul(x1, x1), 3).Add(a), p)
		den = WordModEuc(y1.Add(y1), p)
	} else {
		num = WordModEuc(y2.Sub(y1), p)
		den = WordModEuc(x2.Sub(x1), p)
	}
	inv, ok := WordModInverse(den, p)
	if !ok {
		return inf
	}
	lam := WordRingMulMod(num, inv, p)
	x3 := WordModEuc(WordRingMul(lam, lam).Sub(x1).Sub(x2), p)
	y3 := WordModEuc(WordRingMul(lam, x1.Sub(x3)).Sub(y1), p)
	return EcPointMod{Inf: false, X: x3, Y: y3}
}
func N30AgmGeo(a, b Word) Word {
	if !WordIsPos(a) || !WordIsPos(b) {
		return wordNanID(a.FmtID)
	}
	one := u64ToBig(a.Fmt().One)
	prodPos := LineAdd(one, u64ToBig(a.Bits&a.Fmt().Mask), u64ToBig(b.Bits&b.Fmt().Mask))
	return wordMakeID(a.FmtID, LineIntegrate(one, FloorDiv(LineSub(bigZero, prodPos, one), u64ToBig(2))).Uint64())
}
func N30aFamilyACurve(u0, v0 Word) Vec2 {
	uu := u0.Mul(u0)
	return Vec2{V1: WordScaleNat(uu, 3).Neg(), V2: v0.Mul(v0).Add(WordScaleNat(uu.Mul(u0), 2))}
}

func N31Mat2FrobNormSq(a Mat2) Word {
	return a.M11.Mul(a.M11).Add(a.M12.Mul(a.M12)).Add(a.M21.Mul(a.M21)).Add(a.M22.Mul(a.M22))
}
func N31Mat2RankMod(p Word, a Mat2) uint8 {
	if WordCmp(p, wordStepID(p.FmtID)) <= 0 {
		return 0
	}
	if WordIsZero(WordModEuc(a.M11, p)) && WordIsZero(WordModEuc(a.M12, p)) &&
		WordIsZero(WordModEuc(a.M21, p)) && WordIsZero(WordModEuc(a.M22, p)) {
		return 0
	}
	det := WordRingMul(a.M11, a.M22).Sub(WordRingMul(a.M12, a.M21))
	if WordIsZero(WordModEuc(det, p)) {
		return 1
	}
	return 2
}
func N31Mat2FpImageSize(p Word, a Mat2) Word {
	switch N31Mat2RankMod(p, a) {
	case 0:
		return wordStepID(p.FmtID)
	case 1:
		return p
	default:
		return WordRingMul(p, p)
	}
}

func N32DualReadingStep(state, target Word) Word { return state.Add(target.Sub(state)) }
func N32GeoReadingStep(state, target Word) Word  { return state.Mul(target.Div(state)) }
func N32LinSolverStep(muNum, muDen, m0, b, x Word) Word {
	if WordIsZero(muDen) {
		return x
	}
	num := muDen.Sub(muNum).Mul(b.Sub(x).Mul(muDen).Sub(muNum.Mul(x.Sub(m0))))
	return x.Add(num.Div(muDen.Mul(muDen)))
}
func N32Mat2Mobius(m Mat2, xn, xd Word) Rat {
	return Rat{Num: m.M11.Mul(xn).Add(m.M12.Mul(xd)), Den: m.M21.Mul(xn).Add(m.M22.Mul(xd))}
}
func N32DffSwitchStep(s, sth, m0, b, bb, c, xn, xd Word) DffStep {
	if WordCmp(s, sth) < 0 {
		return DffStep{Num: xn.Add(WordScaleNat(b, 2).Add(m0).Mul(xd)), Den: WordScaleNat(xd, 4), IsNonlinear: false}
	}
	return DffStep{Num: bb.Mul(c).Mul(xd), Den: xn.Add(c.Mul(xd)), IsNonlinear: true}
}

func N33M2PosDef(g Metric2) bool {
	return WordIsPos(g.G11) && WordIsPos(g.G11.Mul(g.G22).Sub(g.G12.Mul(g.G12)))
}
func N33M2Eval(g Metric2, v, w Vec2) Word {
	return g.G11.Mul(v.V1).Mul(w.V1).Add(g.G12.Mul(v.V1.Mul(w.V2).Add(v.V2.Mul(w.V1)))).Add(g.G22.Mul(v.V2).Mul(w.V2))
}
func N33M2Flat(g Metric2, v Vec2) Vec2 {
	return Vec2{V1: g.G11.Mul(v.V1).Add(g.G12.Mul(v.V2)), V2: g.G12.Mul(v.V1).Add(g.G22.Mul(v.V2))}
}
func N33M2AdjSharp(g Metric2, a Vec2) Vec2 {
	return Vec2{V1: g.G22.Mul(a.V1).Sub(g.G12.Mul(a.V2)), V2: g.G12.Mul(a.V1).Neg().Add(g.G11.Mul(a.V2))}
}
func N33M2ContractNum(g, t Metric2) Word {
	return g.G22.Mul(t.G11).Sub(WordScaleNat(g.G12.Mul(t.G12), 2)).Add(g.G11.Mul(t.G22))
}
func N33M2Pullback(j Mat2, g Metric2) Metric2 {
	g11 := g.G11.Mul(j.M11.Mul(j.M11)).Add(WordScaleNat(g.G12.Mul(j.M11.Mul(j.M21)), 2)).Add(g.G22.Mul(j.M21.Mul(j.M21)))
	cross := j.M11.Mul(j.M22).Add(j.M12.Mul(j.M21))
	g12 := g.G11.Mul(j.M11.Mul(j.M12)).Add(g.G12.Mul(cross)).Add(g.G22.Mul(j.M21.Mul(j.M22)))
	g22 := g.G11.Mul(j.M12.Mul(j.M12)).Add(WordScaleNat(g.G12.Mul(j.M12.Mul(j.M22)), 2)).Add(g.G22.Mul(j.M22.Mul(j.M22)))
	return Metric2{G11: g11, G12: g12, G22: g22}
}
func N33Einstein4dTrace(r, lambda Word) Word { return WordScaleNat(lambda, 4).Sub(r) }
