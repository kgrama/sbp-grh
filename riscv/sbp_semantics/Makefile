COQC       ?= coqc
ENGINE_DIR ?= ../../engine
COQFLAGS   := -R $(ENGINE_DIR) SBP -Q . ""

SRCS := \
	SBP_MirrorAdder.v \
	SBP_RebasingMirrorAdder.v \
	SBP_Line_Core.v \
	SBP_Line_Analysis.v \
	SBP_Line_Algebra.v \
	SBP_SingletonALU.v \
	SBP_ALU_ISA.v \
	SBP_ALU_Core.v \
	SBP_ALU_Analysis.v \
	SBP_ALU_Algebra.v \
	SBP_ALU_Encoding.v \
	SBP_Ibex.v \
	SBP_Ibex_Microcode.v \
	SBP_Ibex_UcodeSeqs.v \
	SBP_VerilogLower.v

VOS := $(SRCS:.v=.vo)

.PHONY: all check verilog clean

all: $(VOS)

SBP_MirrorAdder.vo: SBP_MirrorAdder.v
	$(COQC) $(COQFLAGS) $<

SBP_RebasingMirrorAdder.vo: SBP_RebasingMirrorAdder.v SBP_MirrorAdder.vo
	$(COQC) $(COQFLAGS) $<

SBP_Line_Core.vo: SBP_Line_Core.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo
	$(COQC) $(COQFLAGS) $<

SBP_Line_Analysis.vo: SBP_Line_Analysis.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo
	$(COQC) $(COQFLAGS) $<

SBP_Line_Algebra.vo: SBP_Line_Algebra.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo
	$(COQC) $(COQFLAGS) $<

SBP_SingletonALU.vo: SBP_SingletonALU.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo SBP_Line_Analysis.vo SBP_Line_Algebra.vo
	$(COQC) $(COQFLAGS) $<

SBP_ALU_ISA.vo: SBP_ALU_ISA.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo SBP_SingletonALU.vo
	$(COQC) $(COQFLAGS) $<

SBP_ALU_Core.vo: SBP_ALU_Core.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo SBP_SingletonALU.vo SBP_ALU_ISA.vo
	$(COQC) $(COQFLAGS) $<

SBP_ALU_Analysis.vo: SBP_ALU_Analysis.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo SBP_Line_Analysis.vo SBP_SingletonALU.vo SBP_ALU_ISA.vo
	$(COQC) $(COQFLAGS) $<

SBP_ALU_Algebra.vo: SBP_ALU_Algebra.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo SBP_Line_Algebra.vo SBP_SingletonALU.vo SBP_ALU_ISA.vo
	$(COQC) $(COQFLAGS) $<

SBP_ALU_Encoding.vo: SBP_ALU_Encoding.v SBP_MirrorAdder.vo SBP_ALU_ISA.vo
	$(COQC) $(COQFLAGS) $<

SBP_Ibex.vo: SBP_Ibex.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo SBP_SingletonALU.vo SBP_ALU_ISA.vo SBP_ALU_Encoding.vo
	$(COQC) $(COQFLAGS) $<

SBP_Ibex_Microcode.vo: SBP_Ibex_Microcode.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_Line_Core.vo SBP_SingletonALU.vo SBP_ALU_ISA.vo SBP_ALU_Encoding.vo SBP_Ibex.vo
	$(COQC) $(COQFLAGS) $<

SBP_Ibex_UcodeSeqs.vo: SBP_Ibex_UcodeSeqs.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_ALU_ISA.vo SBP_ALU_Encoding.vo SBP_Ibex.vo SBP_Ibex_Microcode.vo
	$(COQC) $(COQFLAGS) $<

SBP_VerilogLower.vo: SBP_VerilogLower.v SBP_MirrorAdder.vo SBP_RebasingMirrorAdder.vo SBP_ALU_Encoding.vo
	$(COQC) $(COQFLAGS) $<

verilog: SBP_VerilogLower.vo gen_driver.ml
	mkdir -p ../sbp_rtl
	ocamlopt -o gen_verilog sbp_verilog_gen.mli sbp_verilog_gen.ml gen_driver.ml
	./gen_verilog $(or $(W),32) ../sbp_rtl

check: all
	@! grep -nE 'Admitted|Axiom|Parameter|Conjecture' $(SRCS) | grep -v '(\*' | grep -v 'zero Admitted'
	@echo "OK: zero admits/axioms/parameters/conjectures"

clean:
	rm -f *.vo *.vos *.vok *.glob .*.aux
