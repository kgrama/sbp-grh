// Package sbp — Core P00F_TwoReadings & P00J_PolarMirrorCylinder API (Go 1.22+).
// Zero float, zero double, zero hardcoded bit widths.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
package sbp

func TrEmod(a, n int32) int32 {
	if n <= 0 {
		return 0
	}
	r := a % n
	if r < 0 {
		r += n
	}
	return r
}
func TrMsb(i, l int32) int32       { return 1 << (i + l - 1) }
func TrOne(i, l int32) int32       { return TrMsb(i, l) + (1 << (i + l - 2)) }
func TrMirrorGap(i, l int32) int32 { return TrOne(i, l) - TrMsb(i, l) }

func TrSadd(i, l, a, b int32) int32        { return a + b - TrMsb(i, l) }
func TrSsub(i, l, a, b int32) int32        { return a - b + TrMsb(i, l) }
func TrLinNeg(i, l, a int32) int32         { return 2*TrMsb(i, l) - a }
func TrMadd(i, l, a, b int32) int32        { return a + b - TrOne(i, l) }
func TrMsub(i, l, a, b int32) int32        { return a - b + TrOne(i, l) }
func TrGeoRec(i, l, a int32) int32         { return 2*TrOne(i, l) - a }
func TrVadd(i, l, a, bEff, cin int32) int32 { return a + bEff - TrMsb(i, l) + cin }
func TrGeoHalveK(i, l, a, k int32) int32    { o := TrOne(i, l); return o + ((a - o) >> k) }
func TrGeoSquareK(i, l, a, k int32) int32   { o := TrOne(i, l); return o + ((a - o) << k) }
func TrSaddHS(i, l, a, b, k int32) int32 {
	return TrGeoSquareK(i, l, TrMadd(i, l, TrGeoHalveK(i, l, a, k), TrGeoHalveK(i, l, b, k)), k)
}

type TrPt struct{ Rho, Theta int32 }

func TrFt(wt int32) int32                { return 1 << wt }
func TrQt(wt int32) int32                { return 1 << (wt - 2) }
func TrFr(wr int32) int32                { return 1 << wr }
func TrPolarTurn(wt, dth int32, p TrPt) TrPt { return TrPt{p.Rho, TrEmod(p.Theta+dth, TrFt(wt))} }
func TrPolarRot90(wt int32, p TrPt) TrPt { return TrPolarTurn(wt, TrQt(wt), p) }
func TrPolarConj(wt int32, p TrPt) TrPt  { return TrPt{p.Rho, (TrFt(wt) - 1) - p.Theta} }
func TrPolarNeg(wt int32, p TrPt) TrPt   { return TrPt{p.Rho, p.Theta ^ (1 << (wt - 1))} }
func TrPolarRad(wr int32, p TrPt) TrPt   { return TrPt{(TrFr(wr) - 1) - p.Rho, p.Theta} }
