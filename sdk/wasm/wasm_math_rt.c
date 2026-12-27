/*
 * Minimal freestanding libc/libm runtime for compiling unmodified sdk/c/sbp.c &
 * sdk/c/sbp_ieee.c to wasm32 with -nostdlib (zero host imports).
 */
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include "wasm_libc/math.h"
#include "wasm_libc/stdio.h"
#include "wasm_libc/string.h"

static inline uint64_t f64_to_u64(double x) {
    uint64_t u;
    __builtin_memcpy(&u, &x, sizeof(u));
    return u;
}

static inline double u64_to_f64(uint64_t u) {
    double x;
    __builtin_memcpy(&x, &u, sizeof(x));
    return x;
}

void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) d[i] = (uint8_t)c;
    return dst;
}

int strcmp(const char *a, const char *b) {
    while (*a && (*a == *b)) { a++; b++; }
    return (int)(unsigned char)*a - (int)(unsigned char)*b;
}

/* Handles the single format used by sbp.c: "%s^%" PRIu64 */
int snprintf(char *buf, size_t n, const char *fmt, ...) {
    if (!buf || n == 0) return 0;
    va_list ap;
    va_start(ap, fmt);
    size_t pos = 0;
    for (size_t i = 0; fmt[i] && pos + 1 < n; i++) {
        if (fmt[i] == '%' && fmt[i + 1] == 's') {
            const char *s = va_arg(ap, const char *);
            if (!s) s = "(null)";
            while (*s && pos + 1 < n) buf[pos++] = *s++;
            i++;
        } else if (fmt[i] == '%' && fmt[i + 1] == 'l' && fmt[i + 2] == 'l' && fmt[i + 3] == 'u') {
            uint64_t v = va_arg(ap, uint64_t);
            char tmp[24];
            int len = 0;
            if (v == 0) tmp[len++] = '0';
            while (v > 0 && len < 24) { tmp[len++] = (char)('0' + (v % 10ULL)); v /= 10ULL; }
            while (len > 0 && pos + 1 < n) buf[pos++] = tmp[--len];
            i += 3;
        } else {
            buf[pos++] = fmt[i];
        }
    }
    buf[pos] = '\0';
    va_end(ap);
    return (int)pos;
}

double fabs(double x)  { return __builtin_fabs(x); }
double floor(double x) { return __builtin_floor(x); }
double trunc(double x) { return __builtin_trunc(x); }
double sqrt(double x)  { return __builtin_sqrt(x); }

long long llround(double x) {
    if (x >= 0.0) return (long long)(x + 0.5);
    return (long long)(x - 0.5);
}

double frexp(double x, int *exp_out) {
    uint64_t u = f64_to_u64(x);
    uint64_t sign = u & 0x8000000000000000ULL;
    int e = (int)((u >> 52) & 0x7FFULL);
    uint64_t mant = u & 0x000FFFFFFFFFFFFFULL;
    if (e == 0) {
        if (mant == 0) { *exp_out = 0; return x; }
        /* Subnormal: normalize */
        double y = u64_to_f64(u) * 18014398509481984.0; /* 2^54 */
        u = f64_to_u64(y);
        e = (int)((u >> 52) & 0x7FFULL) - 54;
        mant = u & 0x000FFFFFFFFFFFFFULL;
    } else if (e == 0x7FF) {
        *exp_out = 0;
        return x;
    }
    *exp_out = e - 1022;
    return u64_to_f64(sign | (1022ULL << 52) | mant);
}

double ldexp(double x, int e) {
    if (x == 0.0 || !isfinite(x)) return x;
    int cur = 0;
    double m = frexp(x, &cur);
    int ne = cur + e;
    if (ne > 1024) return x < 0.0 ? -INFINITY : INFINITY;
    if (ne < -1074) return x < 0.0 ? -0.0 : 0.0;
    while (ne > 1023) { m *= 0x1.0p512; ne -= 512; }
    while (ne < -1022) { m *= 0x1.0p-512; ne += 512; }
    uint64_t u = f64_to_u64(m);
    uint64_t sign = u & 0x8000000000000000ULL;
    uint64_t mant = u & 0x000FFFFFFFFFFFFFULL;
    return u64_to_f64(sign | ((uint64_t)(ne + 1022) << 52) | mant);
}

static const double LN2_HI = 0.6931471803691238;
static const double LN2_LO = 1.9082149292705877e-10;
static const double INV_LN2 = 1.44269504088896340736;
static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;

double exp(double x) {
    if (isnan(x)) return x;
    if (x > 709.782712893384) return INFINITY;
    if (x < -745.1332191019412) return 0.0;
    double kf = floor(x * INV_LN2 + 0.5);
    int k = (int)kf;
    double r = (x - kf * LN2_HI) - kf * LN2_LO;
    /* Degree-12 Taylor on |r| <= ln(2)/2 ~ 0.3466: error < 1e-16 */
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 +
               r * (1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 +
               r * (1.0 / 40320.0 + r * (1.0 / 362880.0 + r * (1.0 / 3628800.0 +
               r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0))))))))))));
    return ldexp(p, k);
}

double expm1(double x) {
    if (isnan(x)) return x;
    if (fabs(x) < 0.25) {
        double r = x;
        return r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 +
               r * (1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 +
               r * (1.0 / 40320.0 + r * (1.0 / 362880.0 + r * (1.0 / 3628800.0 +
               r * (1.0 / 39916800.0)))))))))));
    }
    return exp(x) - 1.0;
}

double log(double x) {
    if (isnan(x) || x < 0.0) return NAN;
    if (x == 0.0) return -INFINITY;
    if (isinf(x)) return INFINITY;
    int e = 0;
    double m = frexp(x, &e);
    if (m < 0.70710678118654752440) { m *= 2.0; e -= 1; }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    /* 2*t * sum_{k=0..9} t^(2k)/(2k+1) on |t| <= 0.1716: error < 1e-16 */
    double s = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 +
               t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 * (1.0 / 13.0 +
               t2 * (1.0 / 15.0 + t2 * (1.0 / 17.0 + t2 * (1.0 / 19.0)))))))));
    return (double)e * LN2_HI + ((double)e * LN2_LO + 2.0 * t * s);
}

double log1p(double x) {
    if (isnan(x) || x < -1.0) return NAN;
    if (x == -1.0) return -INFINITY;
    if (fabs(x) < 0.25) {
        double t = x / (2.0 + x);
        double t2 = t * t;
        double s = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 +
                   t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 * (1.0 / 13.0 +
                   t2 * (1.0 / 15.0 + t2 * (1.0 / 17.0))))))));
        return 2.0 * t * s;
    }
    return log(1.0 + x);
}

static void reduce_trig(double x, double *r_out, int *q_out) {
    double kf = floor(x / HALF_PI + 0.5);
    int q = (int)((long long)kf & 3LL);
    *q_out = q;
    *r_out = x - kf * HALF_PI;
}

static double poly_sin(double r) {
    double r2 = r * r;
    return r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0 + r2 * (-1.0 / 5040.0 +
           r2 * (1.0 / 362880.0 + r2 * (-1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0)))))));
}

static double poly_cos(double r) {
    double r2 = r * r;
    return 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 + r2 * (-1.0 / 720.0 +
           r2 * (1.0 / 40320.0 + r2 * (-1.0 / 3628800.0 + r2 * (1.0 / 479001600.0))))));
}

double sin(double x) {
    double r; int q;
    reduce_trig(x, &r, &q);
    switch (q) {
        case 0: return poly_sin(r);
        case 1: return poly_cos(r);
        case 2: return -poly_sin(r);
        default: return -poly_cos(r);
    }
}

double cos(double x) {
    double r; int q;
    reduce_trig(x, &r, &q);
    switch (q) {
        case 0: return poly_cos(r);
        case 1: return -poly_sin(r);
        case 2: return -poly_cos(r);
        default: return poly_sin(r);
    }
}

static double poly_atan(double z) {
    /* |z| <= tan(pi/8) ~ 0.4142 */
    double z2 = z * z;
    return z * (1.0 + z2 * (-1.0 / 3.0 + z2 * (1.0 / 5.0 + z2 * (-1.0 / 7.0 +
           z2 * (1.0 / 9.0 + z2 * (-1.0 / 11.0 + z2 * (1.0 / 13.0 +
           z2 * (-1.0 / 15.0 + z2 * (1.0 / 17.0)))))))));
}

static double atan_pos(double x) {
    if (x > 2.414213562373095) return HALF_PI - poly_atan(1.0 / x);
    if (x > 0.414213562373095) return 0.7853981633974483 + poly_atan((x - 1.0) / (x + 1.0));
    return poly_atan(x);
}

double atan2(double y, double x) {
    if (x > 0.0) {
        double a = atan_pos(fabs(y) / x);
        return y < 0.0 ? -a : a;
    }
    if (x < 0.0) {
        double a = PI_VAL - atan_pos(fabs(y) / (-x));
        return y < 0.0 ? -a : a;
    }
    if (y > 0.0) return HALF_PI;
    if (y < 0.0) return -HALF_PI;
    return 0.0;
}

/* Minimal compiler-rt helpers for __int128 used by unmodified sdk/c/sbp.c on wasm32 */
__extension__ typedef __int128 rt_i128;
__extension__ typedef unsigned __int128 rt_u128;

typedef struct { uint64_t lo; uint64_t hi; } rt_u128_parts_t;

static inline rt_u128 rt_from_parts(uint64_t lo, uint64_t hi) {
    rt_u128_parts_t p = { lo, hi };
    rt_u128 r;
    __builtin_memcpy(&r, &p, sizeof(r));
    return r;
}

static inline rt_u128_parts_t rt_to_parts(rt_u128 x) {
    rt_u128_parts_t p;
    __builtin_memcpy(&p, &x, sizeof(p));
    return p;
}

rt_u128 __ashlti3(rt_u128 a, int b) {
    if (b <= 0) return a;
    rt_u128_parts_t p = rt_to_parts(a);
    if (b >= 128) return rt_from_parts(0, 0);
    if (b >= 64)  return rt_from_parts(0, p.lo << (b - 64));
    return rt_from_parts(p.lo << b, (p.hi << b) | (p.lo >> (64 - b)));
}

rt_u128 __lshrti3(rt_u128 a, int b) {
    if (b <= 0) return a;
    rt_u128_parts_t p = rt_to_parts(a);
    if (b >= 128) return rt_from_parts(0, 0);
    if (b >= 64)  return rt_from_parts(p.hi >> (b - 64), 0);
    return rt_from_parts((p.lo >> b) | (p.hi << (64 - b)), p.hi >> b);
}

static rt_u128 rt_udivmodti4(rt_u128 num, rt_u128 den, rt_u128 *rem_out) {
    if (den == 0) {
        if (rem_out) *rem_out = 0;
        return 0;
    }
    if (num < den) {
        if (rem_out) *rem_out = num;
        return 0;
    }
    if (den == 1) {
        if (rem_out) *rem_out = 0;
        return num;
    }
    rt_u128_parts_t np = rt_to_parts(num);
    rt_u128_parts_t q = { 0, 0 };
    rt_u128 r = 0;
    for (int i = 127; i >= 0; i--) {
        uint64_t bit = (i >= 64) ? ((np.hi >> (i - 64)) & 1ULL) : ((np.lo >> i) & 1ULL);
        rt_u128_parts_t rp = rt_to_parts(r);
        r = rt_from_parts((rp.lo << 1) | bit, (rp.hi << 1) | (rp.lo >> 63));
        if (r >= den) {
            r -= den;
            if (i >= 64) q.hi |= (1ULL << (i - 64));
            else         q.lo |= (1ULL << i);
        }
    }
    if (rem_out) *rem_out = r;
    return rt_from_parts(q.lo, q.hi);
}

rt_u128 __udivti3(rt_u128 a, rt_u128 b) { return rt_udivmodti4(a, b, NULL); }
rt_u128 __umodti3(rt_u128 a, rt_u128 b) { rt_u128 r = 0; (void)rt_udivmodti4(a, b, &r); return r; }

rt_i128 __divti3(rt_i128 a, rt_i128 b) {
    int neg = ((a < 0) != (b < 0));
    rt_u128 ua = a < 0 ? (rt_u128)(-(a + 1)) + (rt_u128)1U : (rt_u128)a;
    rt_u128 ub = b < 0 ? (rt_u128)(-(b + 1)) + (rt_u128)1U : (rt_u128)b;
    rt_u128 q = rt_udivmodti4(ua, ub, NULL);
    return neg ? -(rt_i128)q : (rt_i128)q;
}

rt_i128 __multi3(rt_i128 a, rt_i128 b) {
    rt_u128_parts_t ap = rt_to_parts((rt_u128)a);
    rt_u128_parts_t bp = rt_to_parts((rt_u128)b);
    uint64_t a0 = ap.lo & 0xFFFFFFFFULL, a1 = ap.lo >> 32;
    uint64_t b0 = bp.lo & 0xFFFFFFFFULL, b1 = bp.lo >> 32;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    uint64_t lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
    uint64_t hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32) + ap.lo * bp.hi + ap.hi * bp.lo;
    return (rt_i128)rt_from_parts(lo, hi);
}

double __floatuntidf(rt_u128 a) {
    rt_u128_parts_t p = rt_to_parts(a);
    if (p.hi == 0) return (double)p.lo;
    return (double)p.hi * 18446744073709551616.0 + (double)p.lo;
}

double __floattidf(rt_i128 a) {
    if (a < 0) {
        rt_u128 mag = (rt_u128)(-(a + 1)) + (rt_u128)1U;
        return -__floatuntidf(mag);
    }
    return __floatuntidf((rt_u128)a);
}

rt_i128 __fixdfti(double x) {
    if (!isfinite(x)) return 0;
    int neg = x < 0.0;
    double ax = fabs(x);
    if (ax < 18446744073709551616.0) {
        rt_u128 v = rt_from_parts((uint64_t)ax, 0);
        return neg ? -(rt_i128)v : (rt_i128)v;
    }
    double hi_d = floor(ax / 18446744073709551616.0);
    double lo_d = ax - hi_d * 18446744073709551616.0;
    uint64_t hi = (hi_d >= 9223372036854775808.0) ? 0x7FFFFFFFFFFFFFFFULL : (uint64_t)hi_d;
    uint64_t lo = (uint64_t)lo_d;
    rt_u128 v = rt_from_parts(lo, hi);
    return neg ? -(rt_i128)v : (rt_i128)v;
}
