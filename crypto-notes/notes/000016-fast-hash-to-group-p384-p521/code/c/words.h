/* Helpers on 64-bit words, with the names and meanings of those in field/helpers.h, in the forms that the maps and the symbol need. */
#ifndef WORDS_H
#define WORDS_H
#include <stddef.h>
#include <stdint.h>

#define INLINE static inline __attribute__((always_inline, unused))
__extension__ typedef unsigned __int128 u128;

/* Hides a value from the optimiser, so that masks are not turned into branches. */
INLINE uint64_t hide(uint64_t x) { __asm__("" : "+r"(x)); return x; }
INLINE uint64_t choose(uint64_t mask, uint64_t a, uint64_t b) { return b ^ (mask & (a ^ b)); }
INLINE uint64_t shrd(uint64_t lo, uint64_t hi, int n) { return lo >> n | hi << (64 - n); }
INLINE u128 mulw(uint64_t a, uint64_t b) { return (u128)a * b; }

#ifndef UNROLL
#define UNROLL _Pragma("GCC unroll 11")
#endif

/* a[i].  On x86-64 through an index register: on Ice Lake the time of a plain load depends on words stored before. */
INLINE uint64_t ld(const uint64_t *a, size_t i) {
#if defined(__x86_64__) && defined(__OPTIMIZE__)
  uint64_t x;
  if (__builtin_constant_p(i)) __asm__("movq %c2(,%1,1), %0" : "=r"(x) : "l"(a), "i"(8 * i), "m"(a[i]));
  else __asm__("movq (%1,%2,8), %0" : "=r"(x) : "r"(a), "l"(i), "m"(a[i]));
  return x;
#else
  return a[i];
#endif
}

/* On Zen 3 and 4 time can follow secret words where a loaded word becomes an address.  So the address of an array in
 * the frame is made anew for each use (here), and other addresses wait in vector registers (hold, take). */
#if defined(__x86_64__) && defined(__OPTIMIZE__)
typedef uint64_t two __attribute__((vector_size(16)));
#define here(p) __extension__({ __typeof__(&*(p)) here_; __asm__ volatile("lea %1, %0" : "=r"(here_) : "m"(*(p))); here_; })
#ifdef __AVX__
#define MOVQ "vmovq %1, %0"
#else
#define MOVQ "movq %1, %0"
#endif
#define hold(p) two p##_held; __asm__ volatile(MOVQ : "=x"(p##_held) : "r"(p))
#define take(p) __asm__ volatile(MOVQ : "=r"(p) : "x"(p##_held))
#else
#define here(p) (p)
#define hold(p) (void)0
#define take(p) (void)0
#endif
#endif
