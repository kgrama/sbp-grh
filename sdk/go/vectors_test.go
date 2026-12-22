// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import (
	"encoding/json"
	"os"
	"testing"
)

func TestRocq911VectorsJSON(t *testing.T) {
	data, err := os.ReadFile("../vectors.json")
	if err != nil {
		t.Fatalf("read vectors.json: %v", err)
	}
	var vec struct {
		Presets []struct {
			Name       string `json:"name"`
			Msb        string `json:"msb"`
			One        string `json:"one"`
			NegOne     string `json:"negOne"`
			LargestPos string `json:"largestPos"`
			PosInf     string `json:"posInf"`
			Nan        string `json:"nan"`
		} `json:"presets"`
		LineOps []struct {
			M       string `json:"M"`
			P       string `json:"p"`
			Q       string `json:"q"`
			Add     string `json:"add"`
			Sub     string `json:"sub"`
			Reflect string `json:"reflect"`
			ScaleN  uint64 `json:"scaleN"`
			Scale   string `json:"scale"`
		} `json:"line_ops"`
		Klein []struct {
			Preset  string `json:"preset"`
			W       string `json:"w"`
			NotSign string `json:"notSign"`
			NotMult string `json:"notMult"`
			NotMsb  string `json:"notMsb"`
		} `json:"klein"`
		Vadd []struct {
			Preset      string `json:"preset"`
			A           string `json:"a"`
			B           string `json:"b"`
			Word        string `json:"word"`
			ScaleFactor string `json:"scaleFactor"`
		} `json:"vadd"`
		UnitOps []struct {
			Preset      string `json:"preset"`
			Op          string `json:"op"`
			A           string `json:"a"`
			B           string `json:"b"`
			Word        string `json:"word"`
			ScaleFactor string `json:"scaleFactor"`
		} `json:"unit_ops"`
		Cx []struct {
			Wr    uint8  `json:"wr"`
			Wt    uint8  `json:"wt"`
			W     string `json:"w"`
			Recip string `json:"recip"`
			Conj  string `json:"conj"`
			Rad   string `json:"rad"`
			Neg   string `json:"neg"`
			Imag  string `json:"imag"`
			Rot90 string `json:"rot90"`
		} `json:"cx"`
		Polar []struct {
			Wr       uint8  `json:"wr"`
			Wt       uint8  `json:"wt"`
			W1       string `json:"w1"`
			W2       string `json:"w2"`
			Mul      string `json:"mul"`
			Div      string `json:"div"`
			Add      string `json:"add"`
			Sub      string `json:"sub"`
			Conj1    string `json:"conj1"`
			Recip1   string `json:"recip1"`
			Identity string `json:"identity"`
		} `json:"polar"`
		Gray []struct {
			X string `json:"x"`
			G string `json:"g"`
		} `json:"gray"`
		Qleg []struct {
			P   string `json:"p"`
			N   string `json:"n"`
			Val string `json:"val"`
		} `json:"qleg"`
		DivConvQleg []struct {
			P   string `json:"p"`
			N   string `json:"n"`
			Val string `json:"val"`
		} `json:"div_conv_qleg"`
		Radical []struct {
			N   string `json:"n"`
			Val string `json:"val"`
		} `json:"radical"`
		Eisenstein []struct {
			A   string `json:"a"`
			B   string `json:"b"`
			Val string `json:"val"`
		} `json:"eisenstein"`
	}
	if err := json.Unmarshal(data, &vec); err != nil {
		t.Fatalf("unmarshal vectors.json: %v", err)
	}

	checks := 0
	for _, p := range vec.Presets {
		pr, ok := PresetFromName(p.Name)
		if !ok {
			t.Fatalf("unknown preset %s", p.Name)
		}
		f := MakeFormat(pr, BaseE)
		if f.Msb != parseU64(t, p.Msb) || f.One != parseU64(t, p.One) || f.NegOne != parseU64(t, p.NegOne) ||
			f.LargestPos != parseU64(t, p.LargestPos) || f.PosInf != parseU64(t, p.PosInf) || f.Nan != parseU64(t, p.Nan) {
			t.Fatalf("preset mismatch for %s", p.Name)
		}
		checks += 6
	}
	for _, v := range vec.LineOps {
		m, p, q := parseBig(t, v.M), parseBig(t, v.P), parseBig(t, v.Q)
		if LineAdd(m, p, q).Cmp(parseBig(t, v.Add)) != 0 ||
			LineSub(m, p, q).Cmp(parseBig(t, v.Sub)) != 0 ||
			LineReflect(m, p).Cmp(parseBig(t, v.Reflect)) != 0 ||
			LineScale(m, v.ScaleN, p).Cmp(parseBig(t, v.Scale)) != 0 {
			t.Fatalf("line_ops mismatch for M=%s p=%s q=%s", v.M, v.P, v.Q)
		}
		checks += 4
	}
	for _, v := range vec.Klein {
		pr, _ := PresetFromName(v.Preset)
		f := MakeFormat(pr, BaseE)
		w := parseU64(t, v.W)
		if f.KleinMirror(w, true, false) != parseU64(t, v.NotSign) ||
			f.KleinMirror(w, false, true) != parseU64(t, v.NotMult) ||
			f.KleinMirror(w, true, true) != parseU64(t, v.NotMsb) {
			t.Fatalf("klein mismatch for %s w=%d", v.Preset, w)
		}
		checks += 3
	}
	for _, v := range vec.Vadd {
		pr, _ := PresetFromName(v.Preset)
		f := MakeFormat(pr, BaseE)
		r := f.LogOffsetAdd(parseU64(t, v.A), parseU64(t, v.B))
		if r.Word != parseU64(t, v.Word) || r.ScaleFactor != parseU64(t, v.ScaleFactor) {
			t.Fatalf("vadd %s mismatch for a=%s b=%s: got word=%d sf=%d", v.Preset, v.A, v.B, r.Word, r.ScaleFactor)
		}
		checks += 2
	}
	for _, v := range vec.UnitOps {
		pr, _ := PresetFromName(v.Preset)
		f := MakeFormat(pr, BaseE)
		a, b := parseU64(t, v.A), parseU64(t, v.B)
		var r OpResult
		switch v.Op {
		case "mul":
			r = f.UnitMul(a, b)
		case "div":
			r = f.UnitDiv(a, b)
		default:
			r = f.UnitRecip(a)
		}
		if r.Word != parseU64(t, v.Word) || r.ScaleFactor != parseU64(t, v.ScaleFactor) {
			t.Fatalf("unit_ops %s mismatch for op=%s a=%d b=%d", v.Preset, v.Op, a, b)
		}
		checks += 2
	}
	for _, v := range vec.Cx {
		w := parseU64(t, v.W)
		if CxRecip(v.Wr, v.Wt, w) != parseU64(t, v.Recip) ||
			CxConj(v.Wr, v.Wt, w) != parseU64(t, v.Conj) ||
			CxRad(v.Wr, v.Wt, w) != parseU64(t, v.Rad) ||
			CxNeg(v.Wr, v.Wt, w) != parseU64(t, v.Neg) ||
			CxImag(v.Wr, v.Wt, w) != parseU64(t, v.Imag) ||
			CxRot90(v.Wr, v.Wt, w) != parseU64(t, v.Rot90) {
			t.Fatalf("cx %d:%d mismatch for w=%d", v.Wr, v.Wt, w)
		}
		checks += 6
	}
	for _, v := range vec.Polar {
		w1, w2 := parseU64(t, v.W1), parseU64(t, v.W2)
		if PolarMul(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Mul) ||
			PolarDiv(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Div) ||
			PolarAdd(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Add) ||
			PolarSub(v.Wr, v.Wt, w1, w2) != parseU64(t, v.Sub) ||
			PolarConj(v.Wr, v.Wt, w1) != parseU64(t, v.Conj1) ||
			PolarRecip(v.Wr, v.Wt, w1) != parseU64(t, v.Recip1) ||
			PolarMul(v.Wr, v.Wt, w1, PolarRecip(v.Wr, v.Wt, w1)) != parseU64(t, v.Identity) {
			t.Fatalf("polar %d:%d mismatch for w1=%d w2=%d", v.Wr, v.Wt, w1, w2)
		}
		checks += 7
	}
	for _, v := range vec.Gray {
		x, g := parseU64(t, v.X), parseU64(t, v.G)
		if GrayEncode(x) != g || GrayDecode(g) != x {
			t.Fatalf("gray mismatch for x=%d g=%d", x, g)
		}
		checks += 2
	}
	for _, v := range vec.Qleg {
		if int64(Qleg(parseI64(t, v.P), parseI64(t, v.N))) != parseI64(t, v.Val) {
			t.Fatalf("qleg mismatch for p=%s n=%s", v.P, v.N)
		}
		checks++
	}
	for _, v := range vec.DivConvQleg {
		if DivisorConvQleg(parseI64(t, v.P), parseI64(t, v.N)) != parseI64(t, v.Val) {
			t.Fatalf("div_conv_qleg mismatch for p=%s n=%s", v.P, v.N)
		}
		checks++
	}
	for _, v := range vec.Radical {
		if Radical(parseI64(t, v.N)) != parseI64(t, v.Val) {
			t.Fatalf("radical mismatch for n=%s", v.N)
		}
		checks++
	}
	for _, v := range vec.Eisenstein {
		if EisensteinNorm(parseI64(t, v.A), parseI64(t, v.B)).Cmp(parseBig(t, v.Val)) != 0 {
			t.Fatalf("eisenstein mismatch for a=%s b=%s", v.A, v.B)
		}
		checks++
	}
	if checks != 379 {
		t.Fatalf("expected 379 Rocq assertions, got %d", checks)
	}
	t.Logf("Rocq 9.1.1 vectors: %d/379 assertions PASSED", checks)
}
