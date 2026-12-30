#ifndef WASM_COMPAT_STDLIB_H
#define WASM_COMPAT_STDLIB_H
#include <stddef.h>
void *calloc(size_t nmemb, size_t size);
void free(void *ptr);
#endif
