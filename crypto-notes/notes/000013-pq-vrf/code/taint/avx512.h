// The AVX-512 intrinsics that the ring VRF's prototype uses, each as two AVX2 halves, so that Valgrind can run them.
// Build with -march=broadwell -maes -include avx512.h. Only lane indices choose addresses.
#pragma once
#include <immintrin.h>
#include <string.h>
#define __AVX512F__ 1
typedef union { __m512i z; __m256i y[2]; long long q[8]; } Halves;
#define HALF static inline __attribute__((always_inline))
#define BOTH(expr) ({ Halves r; for (int h = 0; h < 2; h++) r.y[h] = (expr); r.z; })
#define Y(a) ((Halves){a}).y[h]
HALF __m512i half_load(const void *p) { __m512i a; memcpy(&a, p, 64); return a; }
HALF __m512i half_align(__m512i a, __m512i b, int n) { Halves v[2] = {{b}, {a}}; return half_load(v->q + n); }
// Masks, from bits to lanes and back.
HALF __m512i lanes64(unsigned k) { __m256i bit = {1, 2, 4, 8}; return BOTH(_mm256_cmpeq_epi64(_mm256_set1_epi64x(k >> 4 * h) & bit, bit)); }
HALF __m512i blend(__m512i mask, __m512i old, __m512i new) { return old ^ ((old ^ new) & mask); }
HALF unsigned signs64(__m512i a) { Halves v = {a}; return _mm256_movemask_pd((__m256d)v.y[0]) | _mm256_movemask_pd((__m256d)v.y[1]) << 4; }
HALF unsigned zero64(__m512i a) { return signs64(BOTH(_mm256_cmpeq_epi64(Y(a), _mm256_setzero_si256()))); }
HALF unsigned long long nonzero8(__m512i a) {
  Halves v = {BOTH(_mm256_cmpeq_epi8(Y(a), _mm256_setzero_si256()))};
  return ~((unsigned)_mm256_movemask_epi8(v.y[0]) | (unsigned long long)_mm256_movemask_epi8(v.y[1]) << 32);
}

#undef _mm512_alignr_epi64
#define _mm512_alignr_epi64 half_align
#define _mm512_mask_xor_epi64(old, k, a, b) blend(lanes64(k), old, (a) ^ (b))
#define _mm512_maskz_set1_epi64(k, a) (lanes64(k) & (long long)(a))
#define _mm512_set1_epi64(a) ((__m512i){0} + (long long)(a))
#define _mm512_set1_epi8(a) ((__m512i)((__v64qi){0} + (char)(a)))
#define _mm512_test_epi8_mask(a, b) nonzero8((a) & (b))
#define _mm512_testn_epi64_mask(a, b) zero64((a) & (b))
