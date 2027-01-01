/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_util.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *sbp_grab(size_t n, size_t size) {
    void *p = calloc(n ? n : 1, size);
    if (!p) fprintf(stderr, "out of memory\n");
    return p;
}

void *sbp_more(void *p, int n, size_t size) {
    if (n & (n - 1)) return p;
    void *q = realloc(p, (n ? 2 * (size_t)n : 1) * size);
    if (!q) fprintf(stderr, "out of memory\n");
    return q;
}

char *sbp_copy(const char *s, size_t n) {
    char *d = sbp_grab(n + 1, 1);
    if (d) memcpy(d, s, n);
    return d;
}

char *sbp_put_utf8(char *o, uint32_t c) {
    if (c < 0x80) { *o++ = (char)c; return o; }
    if (c < 0x800) *o++ = (char)(0xC0 | c >> 6);
    else {
        if (c < 0x10000) *o++ = (char)(0xE0 | c >> 12);
        else { *o++ = (char)(0xF0 | c >> 18); *o++ = (char)(0x80 | (c >> 12 & 63)); }
        *o++ = (char)(0x80 | (c >> 6 & 63));
    }
    *o++ = (char)(0x80 | (c & 63));
    return o;
}
