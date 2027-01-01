/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Helpers the other files share. None of them ends the program. */
#ifndef SBP_UTIL_H
#define SBP_UTIL_H
#include <stddef.h>
#include <stdint.h>

/* Zeroed room for n items, at least one. NULL, with a message, if there is none. */
void *sbp_grab(size_t n, size_t size);
/* Room for item n of a list that grows by one, always a power of two of them.
   NULL, with a message, if there is none; p then stays as it was. */
void *sbp_more(void *p, int n, size_t size);
/* A copy of n bytes with a 0 after them, or NULL. */
char *sbp_copy(const char *s, size_t n);
/* Writes a code point as UTF-8, up to 4 bytes, and returns the end. */
char *sbp_put_utf8(char *o, uint32_t c);
#endif
