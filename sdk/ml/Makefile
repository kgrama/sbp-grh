# Clean Rocq-Verified SBP ML Library Makefile (ZERO -lm, ZERO floats)
CC       ?= gcc
CFLAGS   := -std=c11 -O3 -Wall -Wextra -Werror -fopenmp -I. -I../c
AVX2_FL  := -mavx2 -march=native
SCAL_FL  := -mno-avx2
SRCS     := sbp_ml.c ../c/sbp.c

.PHONY: all test bench purity clean

all: test

test:
	$(CC) $(CFLAGS) $(AVX2_FL) test_sbp_ml.c $(SRCS) -o /tmp/test_sbp_ml_avx2
	$(CC) $(CFLAGS) $(SCAL_FL) test_sbp_ml.c $(SRCS) -o /tmp/test_sbp_ml_scalar
	@H1=$$(/tmp/test_sbp_ml_avx2 | tee /dev/stderr | grep -o 'checksum=0x[0-9A-F]*'); \
	 H2=$$(/tmp/test_sbp_ml_scalar | tee /dev/stderr | grep -o 'checksum=0x[0-9A-F]*'); \
	 test "$$H1" = "$$H2" && echo "BIT-EXACT AVX2 == SCALAR VERIFIED ($$H1)"

bench:
	$(CC) $(CFLAGS) $(AVX2_FL) ../../examples/bench_sbp_ml.c $(SRCS) -o /tmp/bench_sbp_ml_avx2
	$(CC) $(CFLAGS) $(SCAL_FL) ../../examples/bench_sbp_ml.c $(SRCS) -o /tmp/bench_sbp_ml_scalar
	/tmp/bench_sbp_ml_avx2
	/tmp/bench_sbp_ml_scalar

purity: test
	@! ldd /tmp/test_sbp_ml_avx2 | grep -q libm && echo "LDD ZERO libm OK"
	@! nm -u /tmp/test_sbp_ml_avx2 | grep -E "\b(exp|expf|log|logf|sqrt|sqrtf|sin|cos|tanh|pow|fma)\b" && echo "NM ZERO math syms OK"
	@echo -n "AVX2 ymm vector ops: " && objdump -d /tmp/test_sbp_ml_avx2 | grep -E "vpaddd|vpsubd|vpsrad|vpblendvb" | grep "%ymm" | wc -l

clean:
	rm -f /tmp/test_sbp_ml_avx2 /tmp/test_sbp_ml_scalar /tmp/bench_sbp_ml_avx2 /tmp/bench_sbp_ml_scalar
