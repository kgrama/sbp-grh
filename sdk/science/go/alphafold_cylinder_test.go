package sbpscience

import "testing"

func TestAlphaFoldCylinderParity(t *testing.T) {
	c := Intercept(0xC100, 0, P16Pack(140, 40), P16Pack(130, -60), P16Pack(128, 128), []uint16{0x8010, 0x8020, 0x8018, 0x8008})
	r := Rotate(10, -5, 0, c)
	b := Rebase(0xC080, 0x8004, r)
	if b.DistSbp16 != 0xC180 || b.Beta != 0 || b.PhiP16 != 0x8C32 || b.PsiP16 != 0x82BF || b.OmegaP16 != 0x8080 || WordHistSum(b.HistSbp16) != 0x8040 {
		t.Fatalf("parity mismatch: %+v hsum=0x%04X", b, WordHistSum(b.HistSbp16))
	}
}
