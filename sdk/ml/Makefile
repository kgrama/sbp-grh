# SBP model quantizer and runner. sbp_rebase.h comes from Rocq: make extract.
#   build/sbp_quant models/qwen2.top MODEL.gguf out.sbp
#   build/sbp_infer run out.sbp "text" --chat
CC      ?= gcc
CFLAGS  ?= -O3 -march=native
override CFLAGS += -std=gnu11 -Wall -Wextra -fopenmp
LDLIBS  += -lm
BUILD   ?= build
SHARED  := sbp_ops.c sbp_codesum.c sbp_model.c sbp_tok.c sbp_top.c sbp_engine.c sbp_nodes.c sbp_image.c
HDRS    := sbp_rebase.h sbp_ops.h sbp_line8.h sbp_model.h sbp_tok.h sbp_src.h sbp_json.h sbp_top.h sbp_engine.h

.PHONY: all extract test clean
all: $(BUILD)/sbp_quant $(BUILD)/sbp_infer

$(BUILD)/sbp_quant: sbp_quant.c sbp_src.c sbp_json.c $(SHARED) $(HDRS)
	@mkdir -p $(BUILD)
	$(CC) $(CFLAGS) $(filter %.c,$^) -o $@ $(LDLIBS)

$(BUILD)/sbp_infer: sbp_infer.c $(SHARED) $(HDRS)
	@mkdir -p $(BUILD)
	$(CC) $(CFLAGS) $(filter %.c,$^) -o $@ $(LDLIBS)

# Rocq definitions -> JSON -> C. Needs the engine compiled up to P12K.
extract:
	@mkdir -p $(BUILD)
	cd $(BUILD) && coqc -R ../../../engine SBP -o $(abspath $(BUILD))/P12Y_RebaseInferExtractC.vo \
	  $(abspath ../../engine)/P12Y_RebaseInferExtractC.v
	python3 ../../hardware_specs/rocq_json_to_c.py $(BUILD)/sbp_rebase.json sbp_rebase.h

# The C loops against the OCaml extraction of P12G to P12K, with and without AVX2.
test:
	@mkdir -p $(BUILD)
	cp test/oracle.v test/cases.ml $(BUILD)
	cd $(BUILD) && coqc -R ../../../engine SBP oracle.v && \
	  ocamlfind ocamlopt -w -a oracle.mli oracle.ml cases.ml -o cases
	cd $(BUILD) && for s in 41 42 43 44 45 46 47 48; do ./cases $$s 63 > cases.$$s.txt & done; wait
	cat $(BUILD)/cases.4?.txt > $(BUILD)/cases.txt
	$(CC) $(CFLAGS) test/test_ops.c sbp_ops.c sbp_codesum.c -o $(BUILD)/test_ops
	$(CC) -O2 -std=gnu11 -fopenmp test/test_ops.c sbp_ops.c sbp_codesum.c -o $(BUILD)/test_ops_scalar
	$(BUILD)/test_ops < $(BUILD)/cases.txt
	$(BUILD)/test_ops_scalar < $(BUILD)/cases.txt

clean:
	rm -rf $(BUILD)
