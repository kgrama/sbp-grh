#ifndef SBP_WASM_LIBC_MATH_H
#define SBP_WASM_LIBC_MATH_H

#define INFINITY (__builtin_inf())
#define NAN      (__builtin_nan(""))
#define isnan(x)    __builtin_isnan(x)
#define isinf(x)    __builtin_isinf(x)
#define isfinite(x) __builtin_isfinite(x)

double fabs(double x);
double floor(double x);
double trunc(double x);
double sqrt(double x);
double exp(double x);
double expm1(double x);
double log(double x);
double log1p(double x);
double sin(double x);
double cos(double x);
double atan2(double y, double x);
double frexp(double x, int *exp_out);
double ldexp(double x, int e);
long long llround(double x);

#endif
