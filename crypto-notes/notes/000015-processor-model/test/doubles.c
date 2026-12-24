/* doubles N: prints operands and what this processor makes of them under MXCSR 0x1fbf: a, b, c, a+b, a-b, a*b, ab+c, ab-c, -ab+c, -ab-c.  For lean/sail/DoublesTest.lean. */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint64_t s = 1;
static uint64_t next(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
/* finite: exponents at the ends, near 1, near that of near, or anywhere; mantissas of few or many bits */
static uint64_t pick(int near) {
	static const int edge[] = {0, 0, 1, 2, 52, 53, 511, 512, 970, 971, 1022, 1023, 1024, 1075, 1535, 2045, 2046};
	int k = next() % 4, e = k == 0 ? edge[next() % 17] : k == 1 ? near + (int)(next() % 121) - 60 : k == 2 ? 993 + next() % 60 : next() % 2047;
	uint64_t m = next() >> 12, t = next() % 53;
	switch (next() % 6) { case 0: m = 0; break; case 1: m = m >> t << t; break; case 2: m |= (1ull << t) - 1; break; case 3: m >>= t; break; }
	return next() << 63 | (uint64_t)(e < 0 ? 0 : e > 2046 ? 2046 : e) << 52 | (m & ((1ull << 52) - 1));
}
#define out(v) printf(" %llu", (unsigned long long)_mm256_extract_epi64(_mm256_castpd_si256(v), 0))
int main(int argc, char **argv) {
	_mm_setcsr(0x1fbf);
	for (long n = atol(argv[1]); n--;) {
		uint64_t a = pick(1023), b = next() % 8 ? pick(a >> 52 & 2047) : a ^ (next() & 0x8000000000000003), c = pick((a >> 52 & 2047) + (b >> 52 & 2047) - 1023);
		volatile __m256d x = _mm256_castsi256_pd(_mm256_set1_epi64x(a)), y = _mm256_castsi256_pd(_mm256_set1_epi64x(b)), z = _mm256_castsi256_pd(_mm256_set1_epi64x(c));
		if (next() % 8 == 0) z = _mm256_mul_pd(x, y), c = _mm256_extract_epi64(_mm256_castpd_si256(z), 0);
		if ((c >> 52 & 2047) == 2047) continue;
		printf("%llu %llu %llu", (unsigned long long)a, (unsigned long long)b, (unsigned long long)c);
		out(_mm256_add_pd(x, y)); out(_mm256_sub_pd(x, y)); out(_mm256_mul_pd(x, y));
		out(_mm256_fmadd_pd(x, y, z)); out(_mm256_fmsub_pd(x, y, z)); out(_mm256_fnmadd_pd(x, y, z)); out(_mm256_fnmsub_pd(x, y, z));
		puts("");
	}
	return _mm_getcsr() != 0x1fbf;
}
