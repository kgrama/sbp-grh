package sbp

import "testing"

func TestPureSbpWordN01N33Lines(t *testing.T) {
	for _, base := range []Base{BaseE, Base2, BasePhi, BasePlastic} {
		f8 := MakeFormat(SBP8, base)
		f16 := MakeFormat(SBP16, base)
		z8, o8 := WordZero(f8), WordOne(f8)
		z16, o16, no16 := WordZero(f16), WordOne(f16), WordNegOne(f16)
		c8 := WordMake(f8, 0xC3)
		if N01NotSign(c8).Bits != 0x3C || N01NotMult(c8).Bits != 0xBC || N01NotMsb(c8).Bits != 0x43 {
			t.Fatal("N01 Klein-4 mismatch")
		}
		if N01Disp2(WordFromSteps(f16, 5)).Bits != WordFromSteps(f16, 10).Bits {
			t.Fatal("N01 disp2 mismatch")
		}
		if N01OfSignedWord(N01SignedWord(WordMake(f8, 0x80))).Bits != 0x80 {
			t.Fatal("N01 signed roundtrip mismatch")
		}
		if !N02IsDisk(WordMake(f8, f8.One-4)) || !N02IsExterior(WordMake(f8, f8.One+4)) {
			t.Fatal("N02 mismatch")
		}
		if N03PhaseRot90(WordMake(f8, 0x10)).Bits != 0x50 || N03PhaseDisp2(WordMake(f8, 0xFF)).Bits != 0xFF {
			t.Fatal("N03 mismatch")
		}
		gx := N04GrayCircleStepXor(WordMake(f8, 0xFF)).Bits
		if gx == 0 || (gx&(gx-1)) != 0 {
			t.Fatal("N04 mismatch")
		}
		if N05Lerp(o16, o16, o16, o16).Bits != o16.Bits || N05MobiusUToR(o16).Num.Bits != z16.Bits {
			t.Fatal("N05 mismatch")
		}
		b1, b2 := WordMake(f8, f8.One+5), WordMake(f8, f8.One+3)
		bc := N06RebaseCompose(b1, b2)
		if bc.Bits != f8.One+8 || N06RebaseRatio(bc, b2).Bits != b1.Bits {
			t.Fatal("N06 mismatch")
		}
		if N07CxSpiralStep(4, 4, 0xFF) != 0 || N07CxGrayRecip(4, 4, 0x12) != 0x92 || !N07CxIsDisk(4, 4, 0x30) {
			t.Fatal("N07 mismatch")
		}
		for s := uint8(0); s < 4; s++ {
			got, ok := N08SentProject(N08SentEmbed(f8, s))
			if !ok || got != s {
				t.Fatalf("N08 mismatch %d", s)
			}
		}
		w8p := WordMake(f8, f8.One+8)
		if N09RadialDecay(w8p, WordFromSteps(f8, 1), WordFromSteps(f8, 2)).Bits != f8.One-4 ||
			N09RadialDecay(w8p, WordFromSteps(f8, 1), WordFromSteps(f8, 1)).Bits != f8.One-8 ||
			N09RadialDecay(w8p, z8, WordFromSteps(f8, 3)).Bits != f8.One ||
			N09RadialDecay(w8p, WordFromSteps(f8, -3), WordFromSteps(f8, 3)).Bits != w8p.Bits ||
			N09RadialDecay(z8, WordFromSteps(f8, 1), WordFromSteps(f8, 1)).Bits != f8.Nan {
			t.Fatal("N09 mismatch")
		}
		if WordCmp(N09aSpf(WordFromSteps(f16, 91)), WordFromSteps(f16, 7)) != 0 || !N09aIsPrime(WordFromSteps(f16, 97)) {
			t.Fatal("N09a mismatch")
		}
		if N09bSbpRiemannSum(f8, []Word{WordMake(f8, 0xC3), WordMake(f8, 0xC5)}).Bits != 0xC4 {
			t.Fatal("N09b mismatch")
		}
		po := N10PhaseOscPolar(f16, WordFromSteps(f16, 8), WordFromSteps(f16, 1), WordFromSteps(f16, 2), WordFromSteps(f16, 1), WordFromSteps(f16, 4))
		if po.V1.Bits != f16.One-4 || WordCmp(po.V2, WordFromSteps(f16, -2)) != 0 {
			t.Fatal("N10 mismatch")
		}
		if N11GaussKernel(WordFromSteps(f16, 1), WordFromSteps(f16, 2), z16).Bits != f16.One {
			t.Fatal("N11 mismatch")
		}
		if N12QlegNegOne(WordFromSteps(f16, 5)).Bits != o16.Bits || N12QlegNegOne(WordFromSteps(f16, 7)).Bits != no16.Bits ||
			WordCmp(N12Binom(WordFromSteps(f16, 10), WordFromSteps(f16, 3)), WordFromSteps(f16, 120)) != 0 {
			t.Fatal("N12 mismatch")
		}
		if WordCmp(N13Sdiv(WordFromSteps(f16, -5), WordFromSteps(f16, 3)), WordFromSteps(f16, -2)) != 0 ||
			WordCmp(N13Srem(WordFromSteps(f16, -5), WordFromSteps(f16, 3)), WordFromSteps(f16, 1)) != 0 {
			t.Fatal("N13 sdiv/srem mismatch")
		}
		km := N13KuttakaMat(WordMake(f16, f16.One+3))
		if N13Mat2Det(km).Bits != no16.Bits || WordCmp(N13dPadovan(f16, 7), WordFromSteps(f16, 5)) != 0 {
			t.Fatal("N13 mat/padovan mismatch")
		}
		if WordCmp(N13fCoprimeLift(WordFromSteps(f16, 2), WordFromSteps(f16, 3), WordFromSteps(f16, 12)), WordFromSteps(f16, 5)) != 0 {
			t.Fatal("N13f mismatch")
		}
		if WordCmp(N14DivisorSum(WordFromSteps(f16, 12)), WordFromSteps(f16, 28)) != 0 ||
			WordCmp(N15ChebyshevLcm(WordFromSteps(f16, 6)), WordFromSteps(f16, 60)) != 0 ||
			WordCmp(N16RadProduct(WordFromSteps(f16, 4), WordFromSteps(f16, 9), WordFromSteps(f16, 6)), WordFromSteps(f16, 6)) != 0 {
			t.Fatal("N14-N16 mismatch")
		}
		if WordCmp(N19HenselInvStep(WordFromSteps(f16, 3), WordFromSteps(f16, 2), WordFromSteps(f16, 25)), WordFromSteps(f16, 17)) != 0 ||
			WordCmp(N19HenselSqrtStep(WordFromSteps(f16, 2), WordFromSteps(f16, 3), WordFromSteps(f16, 6), WordFromSteps(f16, 49)), WordFromSteps(f16, 10)) != 0 {
			t.Fatal("N19 mismatch")
		}
		if !WordIsZero(N20aNormSum(WordFromSteps(f16, 7), WordFromSteps(f16, 2), 3)) ||
			WordCmp(N21UhpCuspSteps(WordFromSteps(f16, 7), WordFromSteps(f16, 3)), WordFromSteps(f16, 2)) != 0 {
			t.Fatal("N20-N21 mismatch")
		}
		ew := EisInt{A: z16, B: o16}
		if !N21aEisIsUnit(ew) || N21aEisMul(ew, ew).A.Bits != no16.Bits {
			t.Fatal("N21a mismatch")
		}
		if N22WalshChar(WordMake(f8, 3), WordMake(f8, 5)).Bits != f8.NegOne ||
			N23IdeleNorm(WordMake(f8, f8.One+7), []Word{WordMake(f8, f8.One+2), WordMake(f8, f8.One+5)}).Bits != o8.Bits ||
			N24IdeleEven(WordMake(f8, f8.One+7)).Bits != z8.Bits ||
			N28SinhOffset(o8).Bits != z8.Bits {
			t.Fatal("N22-N28 mismatch")
		}
		if N26Chi5Polar(8, WordFromSteps(f16, 2)).Theta != 64 || !N26Chi5Polar(8, WordFromSteps(f16, 5)).IsZero {
			t.Fatal("N26 mismatch")
		}
		ep3 := N30EcAddMod(WordFromSteps(f16, 17), WordFromSteps(f16, 2),
			EcPointMod{X: WordFromSteps(f16, 5), Y: WordFromSteps(f16, 1)},
			EcPointMod{X: WordFromSteps(f16, 6), Y: WordFromSteps(f16, 3)})
		if ep3.Inf || WordCmp(ep3.X, WordFromSteps(f16, 10)) != 0 || WordCmp(ep3.Y, WordFromSteps(f16, 6)) != 0 {
			t.Fatal("N30 EC mismatch")
		}
		if N30AgmGeo(WordMake(f16, f16.One+4), WordMake(f16, f16.One+12)).Bits != f16.One+8 {
			t.Fatal("N30 AGM mismatch")
		}
		sm := Mat2{M11: WordFromSteps(f16, 1), M12: WordFromSteps(f16, 2), M21: z16, M22: WordFromSteps(f16, 5)}
		if N31Mat2RankMod(WordFromSteps(f16, 5), sm) != 1 {
			t.Fatal("N31 mismatch")
		}
		if N32DualReadingStep(WordMake(f8, 0x85), WordMake(f8, 0x8A)).Bits != 0x8A ||
			N32GeoReadingStep(WordMake(f8, f8.One+3), WordMake(f8, f8.One+8)).Bits != f8.One+8 {
			t.Fatal("N32 mismatch")
		}
		gm := Metric2{G11: WordMake(f16, f16.One+2), G12: WordMake(f16, f16.One+1), G22: WordMake(f16, f16.One+3)}
		if !N33M2PosDef(gm) || N33M2Pullback(Mat2{M11: z16, M12: o16, M21: o16, M22: z16}, gm).G11.Bits != gm.G22.Bits {
			t.Fatal("N33 mismatch")
		}
	}
}
