// Package sbpscience implements the packed SBP16 & Polar16(8:8) AlphaFold Cylinder.
// Matches Coq/Rocq-extracted hardware_specs/alphafold_cylinder.ml verbatim.
package sbpscience

const (
	Sbp16MSB  uint16 = 0x8000
	Sbp16One  uint16 = 0xC000
	Sbp16Q    uint16 = 0x1000
	Sbp16Mask uint16 = 0xFFFF
	P16RMid   int32  = 128
	P16RMax   int32  = 255
	P16RHalf  int32  = 128
	P16TMod   int32  = 256
)

func ZMod(a, n int32) int32 { r := a % n; if r < 0 { r += n }; return r }
func rebase(raw, minW, maxW, stride int32) (uint16, int32) {
	var beta int32
	for raw > maxW { raw -= stride; beta++ }
	for raw < minW { raw += stride; beta-- }
	return uint16(raw & 0xFFFF), beta
}
func Sbp16Mul(a, b uint16) (uint16, int32) {
	return rebase(int32(a)+int32(b)-int32(Sbp16One), int32(Sbp16MSB), int32(Sbp16Mask), int32(Sbp16Q))
}
func Sbp16Neg(a uint16) uint16 { return uint16((2*uint32(Sbp16MSB) - 1 - uint32(a)) & uint32(Sbp16Mask)) }
func Sbp16Add(a, b uint16) (uint16, int32) {
	var da, db int32
	if a >= Sbp16MSB { da = int32(a - Sbp16MSB) } else { da = -int32(Sbp16MSB - 1 - a) }
	if b >= Sbp16MSB { db = int32(b - Sbp16MSB) } else { db = -int32(Sbp16MSB - 1 - b) }
	s := da + db
	raw := int32(Sbp16MSB-1) + s
	if s >= 0 { raw = int32(Sbp16MSB) + s }
	return rebase(raw, 0, int32(Sbp16Mask), int32(Sbp16MSB))
}
func Sbp16Sub(a, b uint16) (uint16, int32) { return Sbp16Add(a, Sbp16Neg(b)) }
func WordHistShift(m uint16, scores []uint16) []uint16 {
	out := make([]uint16, len(scores))
	for i, s := range scores { out[i], _ = Sbp16Sub(s, m) }
	return out
}
func WordHistSum(scores []uint16) uint16 {
	acc := Sbp16MSB
	for i := len(scores) - 1; i >= 0; i-- { acc, _ = Sbp16Add(scores[i], acc) }
	return acc
}
func P16Pack(rho, theta int32) uint16 { return uint16((ZMod(rho, 256) << 8) | ZMod(theta, 256)) }
func P16Rho(w uint16) int32           { return int32((w >> 8) & 0xFF) }
func P16Theta(w uint16) int32         { return int32(w & 0xFF) }
func P16Mul(a, b uint16) (uint16, int32) {
	rr, bb := rebase(P16Rho(a)+P16Rho(b)-P16RMid, 0, P16RMax, P16RHalf)
	return P16Pack(int32(rr), ZMod(P16Theta(a)+P16Theta(b), P16TMod)), bb
}

type AlphaFoldWordCyl struct {
	DistSbp16, PhiP16, PsiP16, OmegaP16 uint16
	Beta                                int32
	HistSbp16                           []uint16
}

func Intercept(d uint16, b int32, phi, psi, om uint16, hist []uint16) AlphaFoldWordCyl {
	return AlphaFoldWordCyl{DistSbp16: d, Beta: b, PhiP16: phi, PsiP16: psi, OmegaP16: om, HistSbp16: hist}
}
func Rotate(dp, dq, dw int32, c AlphaFoldWordCyl) AlphaFoldWordCyl {
	c.PhiP16, _ = P16Mul(c.PhiP16, P16Pack(P16RMid, dp))
	c.PsiP16, _ = P16Mul(c.PsiP16, P16Pack(P16RMid, dq))
	c.OmegaP16, _ = P16Mul(c.OmegaP16, P16Pack(P16RMid, dw))
	return c
}
func Rebase(sc, m uint16, c AlphaFoldWordCyl) AlphaFoldWordCyl {
	dw, db := Sbp16Mul(c.DistSbp16, sc)
	c.DistSbp16 = dw
	c.Beta += db
	c.HistSbp16 = WordHistShift(m, c.HistSbp16)
	return c
}
