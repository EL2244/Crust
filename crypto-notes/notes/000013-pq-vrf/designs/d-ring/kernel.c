// Arithmetic in K = F_2^128 for ref.py and bench.c.
#include <immintrin.h>
#include <string.h>
typedef __m128i K;
typedef struct { K lo, mid, hi; } Acc;
#define CL _mm_clmulepi64_si128
static inline void mac(Acc *s, K a, K b) { s->lo ^= CL(a,b,0); s->hi ^= CL(a,b,17); s->mid ^= CL(a,b,1) ^ CL(a,b,16); }
static inline K red(Acc s) {
  K p = _mm_set_epi64x(0, 0x87), m = s.mid ^ _mm_slli_si128(s.hi, 8) ^ CL(s.hi, p, 1);
  return s.lo ^ _mm_slli_si128(m, 8) ^ CL(m, p, 1);
}
static inline K kmul(K a, K b) { Acc s = {0}; mac(&s, a, b); return red(s); }
void products(K *out, const K *a, const K *b, long n) { while (n--) out[n] = kmul(a[n], b[n]); }
