// sim_cylinders.go — All 10 Two-Reading SBP & Polar Mirror Cylinders (Go).
// Matches Coq/Rocq-extracted hardware_specs/sim_cylinders.ml verbatim.
// Zero float, zero double, zero hardcoded bit widths.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
package sbpscience

func Emod(a, n int32) int32 {
	if n <= 0 {
		return 0
	}
	r := a % n
	if r < 0 {
		r += n
	}
	return r
}
func Msb(i, l int32) int32 { return 1 << (i + l - 1) }
func One(i, l int32) int32 { return Msb(i, l) + (1 << (i + l - 2)) }
func Ft(wt int32) int32    { return 1 << wt }
func Qt(wt int32) int32    { return 1 << (wt - 2) }
func Fr(wr int32) int32    { return 1 << wr }

func LinAdd(i, l, a, b int32) int32       { return a + b - Msb(i, l) }
func LinSub(i, l, a, b int32) int32       { return a - b + Msb(i, l) }
func LinNeg(i, l, a int32) int32          { return 2*Msb(i, l) - a }
func GeoMul(i, l, a, b int32) int32       { return a + b - One(i, l) }
func GeoDiv(i, l, a, b int32) int32       { return a - b + One(i, l) }
func GeoRec(i, l, a int32) int32          { return 2*One(i, l) - a }
func Vadd(i, l, a, bEff, cin int32) int32 { return a + bEff - Msb(i, l) + cin }
func MirrorGap(i, l int32) int32          { return One(i, l) - Msb(i, l) }

type Pt struct{ Rho, Theta int32 }

func PolarTurn(wt, dtheta int32, p Pt) Pt { return Pt{p.Rho, Emod(p.Theta+dtheta, Ft(wt))} }
func PolarRot90(wt int32, p Pt) Pt        { return PolarTurn(wt, Qt(wt), p) }
func PolarConj(wt int32, p Pt) Pt         { return Pt{p.Rho, (Ft(wt) - 1) - p.Theta} }
func PolarNeg(wt int32, p Pt) Pt          { return Pt{p.Rho, p.Theta ^ (1 << (wt - 1))} }
func PolarRad(wr int32, p Pt) Pt          { return Pt{(Fr(wr) - 1) - p.Rho, p.Theta} }

type ProtostarCyl struct{ Rho, Temp int32; B, V Pt; Beta int32 }
type FusionCyl struct{ R, Z int32; B, Iota Pt; Beta int32 }
type KineticsCyl struct{ A, B, C, Beta int32 }
type GrayScottCyl struct{ U, V, Beta int32 }
type QuantumCyl struct{ Psi Pt; Pot int32 }
type MdCyl struct{ X, Y, Z int32; Vxy Pt; Vz, Pe, Beta int32 }
type EqCyl struct{ Ph, Ka, V, Beta int32 }
type Af2Cyl struct{ Dist, Beta int32; Phi, Psi, Omega Pt }
type FluidCyl struct{ Vel Pt; P, D, Beta int32 }
type KerrCyl struct{ R, Z int32; Orb, Spin Pt; Beta int32 }

func PmStep(i, l, wt, dr, dt, db, dv int32, c ProtostarCyl) ProtostarCyl {
	return ProtostarCyl{LinAdd(i, l, c.Rho, dr), LinAdd(i, l, c.Temp, dt), PolarTurn(wt, db, c.B), PolarTurn(wt, dv, c.V), c.Beta}
}
func FlStep(i, l, wt, dr, dz, dth int32, c FusionCyl) FusionCyl {
	return FusionCyl{LinAdd(i, l, c.R, dr), LinAdd(i, l, c.Z, dz), PolarTurn(wt, dth, c.B), PolarTurn(wt, dth, c.Iota), c.Beta}
}
func KnStep(i, l, r1, r2, r3 int32, c KineticsCyl) KineticsCyl {
	return KineticsCyl{LinAdd(i, l, c.A, LinSub(i, l, r3, r1)), LinAdd(i, l, c.B, LinSub(i, l, LinSub(i, l, r1, r2), r3)), LinAdd(i, l, c.C, r2), c.Beta}
}
func GsStep(i, l, du, dv int32, c GrayScottCyl) GrayScottCyl {
	return GrayScottCyl{LinAdd(i, l, c.U, du), LinAdd(i, l, c.V, dv), c.Beta}
}
func GsReactUvv(i, l int32, c GrayScottCyl) int32 {
	return GeoMul(i, l, c.U, GeoMul(i, l, c.V, c.V))
}
func QmPhaseStep(wt, dphase int32, c QuantumCyl) QuantumCyl {
	return QuantumCyl{PolarTurn(wt, dphase, c.Psi), c.Pot}
}
func MdStep(i, l, wt, dx, dy, dz, dth, dvz, dpe int32, c MdCyl) MdCyl {
	return MdCyl{LinAdd(i, l, c.X, dx), LinAdd(i, l, c.Y, dy), LinAdd(i, l, c.Z, dz), PolarTurn(wt, dth, c.Vxy), LinAdd(i, l, c.Vz, dvz), LinAdd(i, l, c.Pe, dpe), c.Beta}
}
func EqMmStep(i, l, vmax, s, km int32, c EqCyl) EqCyl {
	den := LinAdd(i, l, km, s)
	num := GeoMul(i, l, vmax, s)
	return EqCyl{c.Ph, c.Ka, GeoDiv(i, l, num, den), c.Beta}
}
func Af2Rotate(wt, dphi, dpsi, dom int32, c Af2Cyl) Af2Cyl {
	return Af2Cyl{c.Dist, c.Beta, PolarTurn(wt, dphi, c.Phi), PolarTurn(wt, dpsi, c.Psi), PolarTurn(wt, dom, c.Omega)}
}
func FfStep(i, l, wt, swirl, dp, dd int32, c FluidCyl) FluidCyl {
	return FluidCyl{PolarTurn(wt, swirl, c.Vel), LinAdd(i, l, c.P, dp), LinAdd(i, l, c.D, dd), c.Beta}
}
func KbStep(i, l, wt, dr, dz, dth, fd int32, c KerrCyl) KerrCyl {
	return KerrCyl{LinAdd(i, l, c.R, dr), LinAdd(i, l, c.Z, dz), PolarTurn(wt, dth+fd, c.Orb), c.Spin, c.Beta}
}
