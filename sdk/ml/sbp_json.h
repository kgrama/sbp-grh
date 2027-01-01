/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* A small JSON reader for config.json, tokenizer.json and safetensors headers. */
#ifndef SBP_JSON_H
#define SBP_JSON_H
#include <stddef.h>

typedef enum { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } json_kind;

/* str is the UTF-8 text of a string; num the value of a number or bool.
   Members of an array or object are linked from child by next. */
typedef struct json {
    json_kind kind;
    char *key, *str;
    size_t len;
    double num;
    struct json *child, *next;
} json;

/* NULL if the text is not JSON. */
json *json_parse(const char *text, size_t n);
void json_free(json *j);
/* Member key of an object, or NULL. */
const json *json_get(const json *j, const char *key);
double json_num(const json *j, const char *key, double otherwise);
#endif
