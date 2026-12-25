// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
package sbp

import (
	"math/big"
	"sync"
	"sync/atomic"
)

const fmtRegCap = 1024

var (
	fmtReg   [fmtRegCap]atomic.Pointer[Format]
	fmtCount atomic.Uint32
	fmtMu    sync.Mutex
)

var builtinPresets = [7]Preset{SBP4, SBP6, SBP8, SBP16, SBP32, SBP48, SBP64}

func ensureBuiltinFmts() {
	if fmtCount.Load() >= uint32(len(builtinPresets)) {
		return
	}
	fmtMu.Lock()
	defer fmtMu.Unlock()
	if fmtCount.Load() < uint32(len(builtinPresets)) {
		for i, p := range builtinPresets {
			f := MakeFormat(p, BaseE)
			fmtReg[i].Store(&f)
		}
		fmtCount.Store(uint32(len(builtinPresets)))
	}
}

func sameFormatScale(f1, f2 Format) bool {
	if f1.Width != f2.Width || f1.IdxBits != f2.IdxBits {
		return false
	}
	lhs := new(big.Int).Mul(f1.Base.ScaleNum, f2.Base.ScaleDen)
	rhs := new(big.Int).Mul(f2.Base.ScaleNum, f1.Base.ScaleDen)
	return lhs.Cmp(rhs) == 0
}

func chooseWiderFormatID(id1, id2 uint16) uint16 {
	f1, f2 := FmtGet(id1), FmtGet(id2)
	if f1.Width != f2.Width {
		if f1.Width > f2.Width {
			return id1
		}
		return id2
	}
	s1 := new(big.Int).Mul(new(big.Int).Abs(f1.Base.ScaleNum), new(big.Int).Abs(f2.Base.ScaleDen))
	s1.Mul(s1, u64ToBig(f1.Quarter))
	s2 := new(big.Int).Mul(new(big.Int).Abs(f2.Base.ScaleNum), new(big.Int).Abs(f1.Base.ScaleDen))
	s2.Mul(s2, u64ToBig(f2.Quarter))
	if s1.Cmp(s2) >= 0 {
		return id1
	}
	return id2
}

// FmtIntern registers a Format in the global lock-free-read registry and returns its compact uint16 ID.
// Slots 0..6 are pre-assigned to base-e SBP4..SBP64.
func FmtIntern(f Format) uint16 {
	ensureBuiltinFmts()
	if f.Base.ScaleNum.Cmp(bigOne) == 0 && f.Base.ScaleDen.Cmp(bigOne) == 0 && int(f.Preset) >= 0 && int(f.Preset) < len(builtinPresets) {
		if bf := fmtReg[int(f.Preset)].Load(); bf != nil && bf.Width == f.Width && bf.IdxBits == f.IdxBits {
			return uint16(f.Preset)
		}
	}
	n := fmtCount.Load()
	for i := uint32(0); i < n; i++ {
		if existing := fmtReg[i].Load(); existing != nil && sameFormatScale(*existing, f) {
			return uint16(i)
		}
	}
	fmtMu.Lock()
	defer fmtMu.Unlock()
	n = fmtCount.Load()
	for i := uint32(0); i < n; i++ {
		if existing := fmtReg[i].Load(); existing != nil && sameFormatScale(*existing, f) {
			return uint16(i)
		}
	}
	if n >= fmtRegCap {
		if int(f.Preset) >= 0 && int(f.Preset) < len(builtinPresets) {
			return uint16(f.Preset)
		}
		return 0
	}
	cp := f
	fmtReg[n].Store(&cp)
	fmtCount.Store(n + 1)
	return uint16(n)
}

// FmtGet returns a pointer to the registered Format for id via a single atomic load.
func FmtGet(id uint16) *Format {
	if int(id) < fmtRegCap {
		if f := fmtReg[id].Load(); f != nil {
			return f
		}
	}
	ensureBuiltinFmts()
	return fmtReg[0].Load()
}

// Word is a compact 16-byte SBP word carrying (FmtID, Bits) across auto-rebases and format alignments.
type Word struct {
	FmtID uint16
	Bits  uint64
}

func NewWord(f Format, bits uint64) Word {
	return Word{FmtID: FmtIntern(f), Bits: bits & f.Mask}
}

func WordFromID(id uint16, bits uint64) Word {
	return Word{FmtID: id, Bits: bits}
}

func (w Word) Fmt() *Format { return FmtGet(w.FmtID) }

func alignWords(lhs, rhs Word, convert func(Format, Format, uint64) uint64) (uint16, uint64, uint64) {
	if lhs.FmtID == rhs.FmtID {
		f := FmtGet(lhs.FmtID)
		return lhs.FmtID, lhs.Bits & f.Mask, rhs.Bits & f.Mask
	}
	wid := chooseWiderFormatID(lhs.FmtID, rhs.FmtID)
	cf := FmtGet(wid)
	fa, fb := FmtGet(lhs.FmtID), FmtGet(rhs.FmtID)
	a := lhs.Bits & fa.Mask
	if lhs.FmtID != wid {
		a = convert(*fa, *cf, a)
	}
	b := rhs.Bits & fb.Mask
	if rhs.FmtID != wid {
		b = convert(*fb, *cf, b)
	}
	return wid, a, b
}

func alignGeo(lhs, rhs Word) (uint16, uint64, uint64) { return alignWords(lhs, rhs, ConvertFormat) }
func alignOff(lhs, rhs Word) (uint16, uint64, uint64) {
	return alignWords(lhs, rhs, ConvertOffsetFormat)
}

func (w Word) Add(rhs Word) Word {
	cfID, a, b := alignOff(w, rhs)
	r := LogOffsetAdd(*FmtGet(cfID), a, b)
	outID := cfID
	if r.Rebased {
		outID = FmtIntern(r.Fmt)
	}
	return Word{FmtID: outID, Bits: r.Word & FmtGet(outID).Mask}
}

func (w Word) Sub(rhs Word) Word {
	cfID, a, b := alignOff(w, rhs)
	r := LogOffsetSub(*FmtGet(cfID), a, b)
	outID := cfID
	if r.Rebased {
		outID = FmtIntern(r.Fmt)
	}
	return Word{FmtID: outID, Bits: r.Word & FmtGet(outID).Mask}
}

func (w Word) Mul(rhs Word) Word {
	cfID, a, b := alignGeo(w, rhs)
	r := UnitMul(*FmtGet(cfID), a, b)
	outID := cfID
	if r.Rebased {
		outID = FmtIntern(r.Fmt)
	}
	return Word{FmtID: outID, Bits: r.Word & FmtGet(outID).Mask}
}

func (w Word) Div(rhs Word) Word {
	cfID, a, b := alignGeo(w, rhs)
	r := UnitDiv(*FmtGet(cfID), a, b)
	outID := cfID
	if r.Rebased {
		outID = FmtIntern(r.Fmt)
	}
	return Word{FmtID: outID, Bits: r.Word & FmtGet(outID).Mask}
}

func (w Word) Neg() Word {
	f := w.Fmt()
	return Word{FmtID: w.FmtID, Bits: f.SbpNeg(w.Bits) & f.Mask}
}

func (w Word) Recip() Word {
	r := UnitRecip(*w.Fmt(), w.Bits)
	outID := w.FmtID
	if r.Rebased {
		outID = FmtIntern(r.Fmt)
	}
	return Word{FmtID: outID, Bits: r.Word & FmtGet(outID).Mask}
}

func (w Word) Gray() Word {
	f := w.Fmt()
	return Word{FmtID: w.FmtID, Bits: GrayEncode(w.Bits & f.Mask)}
}

func (w Word) ToFloat64() float64 {
	f := w.Fmt()
	return SbpToFloat64(*f, w.Bits, f.Base.LnBase)
}

// EqualsGeo compares two Words in the geometric domain (aligns via ConvertFormat around 1.0).
func (w Word) EqualsGeo(other Word) bool {
	_, a, b := alignGeo(w, other)
	return a == b
}

// EqualsOffset compares two Words in the virtual sign-mirror offset domain (aligns via ConvertOffsetFormat around MSB).
func (w Word) EqualsOffset(other Word) bool {
	_, a, b := alignOff(w, other)
	return a == b
}

// Equals compares two Words in the geometric domain (alias for EqualsGeo).
func (w Word) Equals(other Word) bool {
	return w.EqualsGeo(other)
}
