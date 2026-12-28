package sbpml

import "testing"

func TestSbpMlParity(t *testing.T) {
	var b int32
	a, c := P8_44Pack(10, 3), P8_44Pack(9, 5)
	if got := P8_44Div(P8_44Mul(a, c, &b), c, &b); got != a || b != 0 {
		t.Fatalf("p8_44 round-trip failed: got=%d beta=%d", got, b)
	}
	if P16_88Rho(P16_88Rot90(P16_88Pack(160, 37))) != 160 {
		t.Fatalf("p16_88 rot90 failed")
	}
	sq := uint16(Sbp16One + 200)
	rt := Sbp16Sqrt(sq)
	if Sbp16Mul(rt, rt, &b) != sq {
		t.Fatalf("sbp16 sqrt^2 failed")
	}
	st71 := AdamWState8{W: P8_71Pack(0, 64), M: P8_71Pack(0, 64), V: P8_71Pack(0, 56)}
	sts16 := AdamWState16{W: uint16(Sbp16One), M: uint16(Sbp16MSB), V: uint16(Sbp16MSB + 10)}
	for i := 0; i < 500; i++ {
		AdamWStepP8_71(&st71, P8_71Pack(0, 60), P8_71Pack(0, 63), P8_71Pack(0, 56),
			P8_71Pack(0, 64), P8_71Pack(0, 50), P8_71Pack(0, 56), P8_71Pack(0, 63), P8_71Pack(0, 40))
		AdamWStepSbp16(&sts16, uint16(Sbp16One-64), uint16(Sbp16One-16), uint16(Sbp16One-256),
			uint16(Sbp16One-4), uint16(Sbp16One-512), uint16(Sbp16One-256), uint16(Sbp16One-8), uint16(Sbp16One-1024))
	}
	if st71.W != 0xCE || st71.BetaW != 49 || st71.BetaM != 85 || st71.BetaV != 172 {
		t.Fatalf("p8_71 adamw mismatch: %+v", st71)
	}
	if sts16.W != 0x2E02 || sts16.BetaW != -1919 || sts16.BetaM != 243 || sts16.BetaV != 461 {
		t.Fatalf("sbp16 adamw mismatch: %+v", sts16)
	}
}
