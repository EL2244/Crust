// The sums that trace.py fills, the start and end mark, and the C library's memory calls.
#include <nmmintrin.h>
#include <stdio.h>
#include <string.h>
unsigned long T[16]; static int on, compares;
int mark(int signal) {
    if (on) printf("%lu blocks, branches %08lx, addresses %08lx, masks %08lx, compares %d ", T[3], T[0], T[1], T[2], compares), fflush(stdout);
    on = !on; T[0] = T[1] = T[2] = 1; T[3] = compares = 0; return 0;
}
static void see(const void *a, const void *b, size_t n) { T[1] = _mm_crc32_u64(_mm_crc32_u64(_mm_crc32_u64(T[1], (size_t)a), (size_t)b), n); }
void *seen_memcpy(void *a, const void *b, size_t n) { see(a, b, n); return memcpy(a, b, n); }
void *seen_memmove(void *a, const void *b, size_t n) { see(a, b, n); return memmove(a, b, n); }
void *seen_memset(void *a, int c, size_t n) { see(a, 0, n); return memset(a, c, n); }
int seen_memcmp(const void *a, const void *b, size_t n) { compares++; return memcmp(a, b, n); }
int seen_bcmp(const void *a, const void *b, size_t n) { compares++; return memcmp(a, b, n); }
