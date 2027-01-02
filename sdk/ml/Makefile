# SBP model quantizer and runner. sbp_rebase.h comes from Rocq: make extract.
#   build/sbp_quant models/qwen2.top MODEL.gguf out.sbp
#   build/sbp_infer run out.sbp "text" --chat
CC      ?= gcc
CFLAGS  ?= -O3 -march=native
WARN    := -std=gnu11 -Wall -Wextra -fopenmp
override CFLAGS += $(WARN)
LDLIBS  += -lm
BUILD   ?= build
OPS     := sbp_ops.c sbp_blocks.c sbp_codesum.c sbp_pairs.c sbp_gemm.c sbp_util.c
SHARED  := $(OPS) sbp_model.c sbp_tok.c sbp_top.c sbp_engine.c sbp_fuse.c sbp_oracle.c sbp_tree.c sbp_nodes.c sbp_attend.c sbp_experts.c sbp_image.c
SOURCE  := sbp_src.c sbp_gguf.c sbp_folder.c sbp_json.c
HDRS    := sbp_rebase.h sbp_ops.h sbp_line8.h sbp_sum8.h sbp_util.h sbp_model.h sbp_tok.h sbp_src.h sbp_src_parts.h sbp_json.h sbp_top.h sbp_engine.h sbp_pass.h sbp_talk.h
CHECK   := -O1 -g -march=native -fsanitize=address,undefined -fno-sanitize-recover=undefined $(WARN)
SEEDS   := 41 42 43 44 45 46 47 48 49 50 51 52
ROUNDS  := 42

.PHONY: all extract test test-words test-files clean
all: $(BUILD)/sbp_quant $(BUILD)/sbp_infer

$(BUILD)/sbp_quant: sbp_quant.c $(SOURCE) $(SHARED) $(HDRS)
	@mkdir -p $(BUILD)
	$(CC) $(CFLAGS) $(filter %.c,$^) -o $@ $(LDLIBS)

$(BUILD)/sbp_infer: sbp_infer.c $(SHARED) $(HDRS)
	@mkdir -p $(BUILD)
	$(CC) $(CFLAGS) $(filter %.c,$^) -o $@ $(LDLIBS)

# Rocq definitions -> JSON -> C. Needs the engine compiled up to P12L.
extract:
	@mkdir -p $(BUILD)
	cd $(BUILD) && coqc -R ../../../engine SBP -o $(abspath $(BUILD))/P12Y_RebaseInferExtractC.vo \
	  $(abspath ../../engine)/P12Y_RebaseInferExtractC.v
	python3 ../../hardware_specs/rocq_json_to_c.py $(BUILD)/sbp_rebase.json sbp_rebase.h

test: test-files test-words

# The C loops against the OCaml extraction of P12G to P12L, with and without AVX2.
test-words:
	@mkdir -p $(BUILD)
	cp test/oracle.v test/cases.ml $(BUILD)
	cd $(BUILD) && coqc -R ../../../engine SBP oracle.v && \
	  ocamlfind ocamlopt -w -a oracle.mli oracle.ml cases.ml -o cases
	cd $(BUILD) && for s in $(SEEDS); do ./cases $$s $(ROUNDS) > cases.$$s.txt & done; wait
	cat $(SEEDS:%=$(BUILD)/cases.%.txt) > $(BUILD)/cases.txt
	$(CC) $(CFLAGS) test/test_ops.c $(OPS) -o $(BUILD)/test_ops
	$(CC) -O2 $(WARN) test/test_ops.c $(OPS) -o $(BUILD)/test_ops_scalar
	$(BUILD)/test_ops $(words $(SEEDS)) < $(BUILD)/cases.txt
	$(BUILD)/test_ops_scalar $(words $(SEEDS)) < $(BUILD)/cases.txt

# Files, tokenizer, model files, components and the two programs, with every
# memory access and overflow checked.
test-files:
	@mkdir -p $(BUILD)/files
	$(CC) $(CHECK) test/test_files.c test/test_make.c $(SOURCE) $(SHARED) -o $(BUILD)/test_files $(LDLIBS)
	$(CC) $(CHECK) test/test_nodes.c test/test_make.c $(SHARED) -o $(BUILD)/test_nodes $(LDLIBS)
	$(CC) $(CHECK) test/test_talk.c test/test_make.c $(SHARED) -o $(BUILD)/test_talk $(LDLIBS)
	$(CC) $(CHECK) sbp_quant.c $(SOURCE) $(SHARED) -o $(BUILD)/quant_checked $(LDLIBS)
	$(CC) $(CHECK) sbp_infer.c $(SHARED) -o $(BUILD)/infer_checked $(LDLIBS)
	$(BUILD)/test_files $(BUILD)/files
	$(BUILD)/test_nodes $(BUILD)/files
	$(BUILD)/test_talk
	test/programs.sh $(BUILD)/quant_checked $(BUILD)/infer_checked $(BUILD)/files

clean:
	rm -rf $(BUILD)
