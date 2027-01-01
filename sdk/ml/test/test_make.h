/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* What the tests share: counting, files, random numbers and small models. */
#ifndef TEST_MAKE_H
#define TEST_MAKE_H
#include "../sbp_engine.h"

/* Counts a check, and prints what failed. */
#define EXPECT(ok) test_expect((ok) != 0, #ok, __FILE__, __LINE__)
int test_expect(int ok, const char *what, const char *file, int line);
/* Prints the totals; the exit code of the test. */
int test_done(const char *name);

/* Bytes put together one value at a time. */
typedef struct { uint8_t b[1 << 16]; size_t n; } blob;
void blob_put(blob *o, const void *x, size_t n);
void blob_int(blob *o, uint64_t v, int bytes);
/* A GGUF string: 8 bytes of length, then the text. */
void blob_str(blob *o, const char *s);

/* DIR/NAME, in a buffer that the next call uses again. */
const char *test_path(const char *dir, const char *name);
void test_write(const char *path, const void *x, size_t n);

/* The same sequence on every run. */
double test_random(double from, double to);

/* A model from a top-level file's text; weights come from test_weight. */
int test_model(sbp_model *m, const char *top);
/* Adds rows * cols random numbers as a weight; val, if not NULL, gets the
   numbers the stored words stand for. */
void test_weight(sbp_model *m, sbp_weight like, double *val);
#endif
