// Wrappers that tools/watch.py puts around functions of the C library. The checksum starts at the first read or calloc after getpid.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
uint64_t watch_sum, watch_rax;
static int phase;
#define ADD(x) (watch_sum = __builtin_ia32_crc32di(watch_sum, (uint64_t)(x)))
void *watch_memcpy(void *d, const void *s, size_t n) { ADD(d); ADD(s); ADD(n); return memmove(d, s, n); }
void *watch_memset(void *d, int c, size_t n) { ADD(d); ADD(n); return memset(d, c, n); }
int watch_memcmp(const unsigned char *a, const unsigned char *b, size_t n) {
    size_t i = 0;
    while (i < n && a[i] == b[i]) i++;
    ADD(a); ADD(b); ADD(n); ADD(i); return i < n ? a[i] - b[i] : 0;
}
void *watch_malloc(size_t n) { ADD(n); return malloc(n); }
static void start(void) { if (phase == 1) phase = 2, watch_sum = 0; }
void *watch_calloc(size_t k, size_t n) { start(); ADD(k * n); return calloc(k, n); }
void watch_free(void *p) { ADD(p); free(p); }
// A fixed number, since the checksum would otherwise depend on the number of digits of the process id.
int watch_getpid(void) { phase = 1; return 100000; }
ssize_t watch_read(int f, void *b, size_t n) {
    start();
    ADD(f); ADD(b); ADD(n); return read(f, b, n);
}
ssize_t watch_write(int f, const void *b, size_t n) { ADD(f); ADD(b); ADD(n); return write(f, b, n); }
__attribute__((destructor)) static void end(void) { fprintf(stderr, "digest %08lx\n", watch_sum); }
