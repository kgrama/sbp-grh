/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* What the readers of GGUF files and safetensors folders share. */
#ifndef SBP_SRC_PARTS_H
#define SBP_SRC_PARTS_H
#include "sbp_src.h"

/* More entries than any tensor has; products of sizes stay inside 64 bits. */
#define SRC_MOST ((int64_t)1 << 40)

/* Prints a message and returns -1. */
int src_fail(const char *what, const char *why);
/* A file as read-only memory; p is NULL if it is empty or cannot be read. */
src_map src_map_file(const char *path);
/* The same, held until the source is closed. */
src_map src_hold(sbp_src *s, const char *path);
/* A new tensor at the end of the list, or NULL. */
src_tensor *src_add(sbp_src *s);
/* Bytes of a tensor's data; it must be of a float type. */
int64_t src_bytes(const src_tensor *t);

/* Each fills a source, and leaves what it has made so far if it fails. */
int src_open_gguf(sbp_src *s, const char *path);
int src_open_folder(sbp_src *s, const char *path);
#endif
