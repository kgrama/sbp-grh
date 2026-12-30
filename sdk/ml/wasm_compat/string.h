#ifndef WASM_COMPAT_STRING_H
#define WASM_COMPAT_STRING_H
#include <stddef.h>
void *memset(void *dst, int c, size_t n);
void *memcpy(void *dst, const void *src, size_t n);
#endif
