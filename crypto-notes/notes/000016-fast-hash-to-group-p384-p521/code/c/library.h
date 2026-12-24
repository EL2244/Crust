/* What field.h calls: the routines in field/, symbol.c and runs.c, under names without curve or backend.
 * Build with -DCURVE=384 or 521 and one of -DBACKEND_PORTABLE, _ADX, _IFMA (x86-64), _A64.
 * The contracts are in field/routines.h; W words make an element, L bytes encode it. */
#ifndef LIBRARY_H
#define LIBRARY_H
#include "field/routines.h"
#include "symbol.h"

#define JOIN_(a, b, c) a##b##c
#define JOIN(a, b, c) JOIN_(a, b, c)
#if CURVE == 384
#define W 6
#define L 48
#define WIDE 72
#else
#define W 9
#define L 66
#define WIDE 98
#endif

#if defined(BACKEND_PORTABLE)
#define LIB(f) JOIN(fastp, CURVE, _##f##_portable)
#elif defined(BACKEND_A64)
#define LIB(f) JOIN(fastp, CURVE, _##f##_a64)
#else
#define LIB(f) JOIN(fastp, CURVE, _##f##_x86)
#endif
/* On x86-64 the last reductions and the zero test are the portable C. */
#if defined(BACKEND_A64)
#define REDUCE LIB
#else
#define REDUCE(f) JOIN(fastp, CURVE, _##f##_portable)
#endif

#define lib_mul LIB(fe_mul)
#define lib_sqr LIB(fe_sqr)
#define lib_add LIB(fe_add)
#define lib_sub LIB(fe_sub)
#define lib_tighten REDUCE(fe_tighten)
#define lib_is_zero REDUCE(fe_is_zero)
#define lib_to_words REDUCE(fe_to_words)
#define lib_from_words LIB(fe_from_words)
#define lib_words_from_bytes LIB(words_from_bytes)
#define lib_words_to_bytes LIB(words_to_bytes)
#define lib_is_square JOIN(p, CURVE, _is_square)
#define lib_is_square2 JOIN(p, CURVE, _is_square2)
#define lib_invert_is_square JOIN(p, CURVE, _invert_is_square)

/* runs.c.  r = a^(2^n), 1 <= n <= 1024; a of magnitude 1, r of magnitude 3; r is not a. */
#define run_sqr JOIN(h2g, CURVE, _run_sqr)
void run_sqr(uint64_t r[W], const uint64_t a[W], uint64_t n);

/* runs.c.  Two elements side by side, in PAIR words, aligned to 64 bytes, whose form is the backend's.  pair_load takes magnitude 8 and
 * pair_store gives 3; pair_run_sqr takes what pair_load or pair_mul gave; r overlaps no argument. */
#if !defined(BACKEND_IFMA)
#define PAIR (2 * W)
#elif CURVE == 384
#define PAIR 16
#else
#define PAIR 56
#endif
#define pair_load JOIN(h2g, CURVE, _pair_load)
#define pair_store JOIN(h2g, CURVE, _pair_store)
#define pair_mul JOIN(h2g, CURVE, _pair_mul)
#define pair_run_sqr JOIN(h2g, CURVE, _pair_run_sqr)
void pair_load(uint64_t r[PAIR], const uint64_t a[W], const uint64_t b[W]);
void pair_store(uint64_t a[W], uint64_t b[W], const uint64_t x[PAIR]);
void pair_mul(uint64_t r[PAIR], const uint64_t x[PAIR], const uint64_t y[PAIR]);
void pair_run_sqr(uint64_t r[PAIR], const uint64_t x[PAIR], uint64_t n);
#endif
