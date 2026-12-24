/* Helpers on 64-bit words for portable.c.  Each has one meaning, that of its plain C form; the forms in assembly only
 * steer gcc and clang towards short carry chains, and away from branches and plain loads. */
#ifndef HELPERS_H
#define HELPERS_H
#include <stddef.h>
#include <stdint.h>
#include "routines.h"

/* Relied upon, as gcc and clang define them: conversion to a signed type wraps, >> of a negative number keeps the sign. */
typedef uint8_t u8;
typedef uint64_t u64;
__extension__ typedef unsigned __int128 u128;
typedef unsigned char carry;
typedef uint64_t two __attribute__((vector_size(16), may_alias, aligned(8))); /* two words side by side */
typedef union { u64 h[2]; u128 w; } halves;                                   /* (on x86-64 only) */
#if defined(__x86_64__) && !defined(__clang__)
#define FASTP_GCC_X86
#endif
#define FASTP_INLINE static inline __attribute__((always_inline, unused))
#define FASTP_LAYER __attribute__((noinline, visibility("hidden")))

/* ---- masks and shifts ---- */
/* Hides a value from the optimiser, so that masks are not turned into branches. */
FASTP_INLINE u64 hide(u64 x) { __asm__("" : "+r"(x)); return x; }
FASTP_INLINE u64 is_negative(u64 x) { return hide((u64)((int64_t)x >> 63)); }
FASTP_INLINE u64 is_zero(u64 x) { return is_negative(~x & (x - 1)); }
FASTP_INLINE u64 bit_mask(u64 x, int i) { return i ? is_negative(x << (63 - i)) : hide(0 - (x & 1)); }
FASTP_INLINE u64 carry_mask(carry c) { return hide(0 - (u64)c); }
FASTP_INLINE u64 choose(u64 mask, u64 a, u64 b) { return b ^ (mask & (a ^ b)); }
#if defined(FASTP_GCC_X86) && defined(__OPTIMIZE__) /* (gcc would copy lo first) */
FASTP_INLINE u64 shrd(u64 lo, u64 hi, int n) { __asm__("shld{q|} {%2, %1, %0|%0, %1, %2}" : "+r"(hi) : "r"(lo), "J"(64 - n) : "cc"); return hi; }
#else
FASTP_INLINE u64 shrd(u64 lo, u64 hi, int n) { return lo >> n | hi << (64 - n); }
#endif

/* ---- products ---- */
#ifdef FASTP_GCC_X86
/* gcc wants a double word in a fixed pair of registers and copies much; the two results of one instruction it keeps apart. */
FASTP_INLINE u128 mulw(u64 a, u64 b) {
  halves r;
  __asm__("mul{q|} %3" : "=a"(r.h[0]), "=d"(r.h[1]) : "0"(b), "rm"(a) : "cc");
  return r.w;
}
#else
FASTP_INLINE u128 mulw(u64 a, u64 b) { return (u128)a * b; }
#endif
/* Hints on the order of instructions, for speed only: a running sum stays in registers, factors are read
 * from memory where they are multiplied. */
FASTP_INLINE u64 keep(u64 x) { __asm__ volatile("" : "+r"(x) : : "memory"); return x; }
FASTP_INLINE u128 keep128(u128 x) {
#ifdef FASTP_GCC_X86
  halves r;
  r.w = x;
  __asm__ volatile("" : "+r"(r.h[0]), "+r"(r.h[1]) : : "memory");
  return r.w;
#elif defined(__x86_64__)
  __asm__ volatile("" : "+r"(x) : : "memory");
  return x;
#else
  u64 lo = (u64)x, hi = (u64)(x >> 64);
  __asm__ volatile("" : "+r"(lo), "+r"(hi) : : "memory");
  return ((u128)hi << 64) | lo;
#endif
}
FASTP_INLINE void in_memory(void *p) { __asm__ volatile("" : : "r"(p) : "memory"); }
/* s + a b, with the hint of keep128.  Left to themselves on x86-64, compilers add s to the product and copy. */
FASTP_INLINE u128 mac(u128 s, u64 a, u64 b) {
#ifdef __x86_64__
  halves r;
  u64 top;
  r.w = s;
  __asm__ volatile("mul %4\n\tadd {%2, %0|%0, %2}\n\tadc {%3, %1|%1, %3}"
                   : "+r"(r.h[0]), "+r"(r.h[1]), "+a"(b), "=&d"(top) : "r"(a) : "cc", "memory");
  return r.w;
#else
  return keep128(s + mulw(a, b));
#endif
}

/* ---- carries ---- */
/* a + b + *c and a - b - *c; *c becomes the carry or borrow. */
#if defined(__x86_64__) && defined(__clang__)
FASTP_INLINE u64 addc(carry *c, u64 a, u64 b) {
  unsigned long long r;
  *c = __builtin_ia32_addcarryx_u64(*c, a, b, &r);
  return r;
}
FASTP_INLINE u64 subb(carry *c, u64 a, u64 b) {
  unsigned long long r;
  *c = __builtin_ia32_subborrow_u64(*c, a, b, &r);
  return r;
}
#elif defined(__x86_64__)
/* (gcc would hold a register at zero for the ends of the chains) */
FASTP_INLINE u64 addc(carry *c, u64 a, u64 b) {
  unsigned long long r;
  if (__builtin_constant_p(b) && b == 0) {
    r = hide(a + *c);
    *c = r < a;
    return r;
  }
  *c = __builtin_ia32_addcarryx_u64(*c, a, b, &r);
  return r;
}
FASTP_INLINE u64 subb(carry *c, u64 a, u64 b) {
  unsigned long long r;
  if (__builtin_constant_p(b) && b == 0) {
    r = hide(a - *c);
    *c = r > a;
    return r;
  }
  *c = __builtin_ia32_sbb_u64(*c, a, b, &r);
  return r;
}
#elif defined(__aarch64__) && !defined(__clang__)
FASTP_INLINE u64 addc(carry *c, u64 a, u64 b) { /* gcc makes no chain of carries here */
  u64 r;
  unsigned o;
  if (__builtin_constant_p(b) && b == 0) o = (r = hide(a + *c)) < a;
  else if (__builtin_constant_p(*c) && !*c) __asm__("adds %0, %x2, %x3" : "=r"(r), "=@cccs"(o) : "r"(a), "r"(b));
  else __asm__("cmp %w4, 1\n\tadcs %0, %x2, %x3" : "=r"(r), "=@cccs"(o) : "rZ"(a), "rZ"(b), "r"((unsigned)*c));
  *c = (carry)o;
  return r;
}
FASTP_INLINE u64 subb(carry *c, u64 a, u64 b) {
  u64 r;
  unsigned o;
  if (__builtin_constant_p(b) && b == 0) o = (r = hide(a - *c)) > a;
  else if (__builtin_constant_p(*c) && !*c) __asm__("subs %0, %x2, %x3" : "=r"(r), "=@cccc"(o) : "r"(a), "r"(b));
  else __asm__("cmp wzr, %w4\n\tsbcs %0, %x2, %x3" : "=r"(r), "=@cccc"(o) : "rZ"(a), "rZ"(b), "r"((unsigned)*c));
  *c = (carry)o;
  return r;
}
#elif defined(__clang__)
FASTP_INLINE u64 addc(carry *c, u64 a, u64 b) {
  unsigned long long o, r = __builtin_addcll(a, b, *c, &o);
  *c = (carry)o;
  return r;
}
FASTP_INLINE u64 subb(carry *c, u64 a, u64 b) {
  unsigned long long o, r = __builtin_subcll(a, b, *c, &o);
  *c = (carry)o;
  return r;
}
#else
FASTP_INLINE u64 addc(carry *c, u64 a, u64 b) {
  u128 t = (u128)a + b + *c;
  *c = (carry)(t >> 64);
  return (u64)t;
}
FASTP_INLINE u64 subb(carry *c, u64 a, u64 b) {
  u128 t = (u128)a - b - *c;
  *c = (carry)(t >> 64) & 1;
  return (u64)t;
}
#endif
/* Two to six links of a chain: *r = a + b + *c as by addc, one after the other.  gcc for AArch64 keeps a carry in the
 * flags within one statement only. */
#if defined(__aarch64__) && !defined(__clang__)
FASTP_INLINE void adds2(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1) {
  unsigned o;
  __asm__(".ifc %w7,wzr\nadds %x0, %x3, %x4\n.else\ncmp %w7, 1\nadcs %x0, %x3, %x4\n.endif\n"
      "adcs %x1, %x5, %x6"
      : "=&r"(*r0), "=&r"(*r1), "=@cccs"(o) : "rZ"(a0), "rZ"(b0), "rZ"(a1), "rZ"(b1), "rZ"((unsigned)*c));
  *c = (carry)o;
}
FASTP_INLINE void adds3(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2) {
  unsigned o;
  __asm__(".ifc %w10,wzr\nadds %x0, %x4, %x5\n.else\ncmp %w10, 1\nadcs %x0, %x4, %x5\n.endif\n"
      "adcs %x1, %x6, %x7\nadcs %x2, %x8, %x9"
      : "=&r"(*r0), "=&r"(*r1), "=&r"(*r2), "=@cccs"(o) : "rZ"(a0), "rZ"(b0), "rZ"(a1), "rZ"(b1), "rZ"(a2),
              "rZ"(b2), "rZ"((unsigned)*c));
  *c = (carry)o;
}
FASTP_INLINE void adds4(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3) {
  unsigned o;
  __asm__(".ifc %w13,wzr\nadds %x0, %x5, %x6\n.else\ncmp %w13, 1\nadcs %x0, %x5, %x6\n.endif\n"
      "adcs %x1, %x7, %x8\nadcs %x2, %x9, %x10\nadcs %x3, %x11, %x12"
      : "=&r"(*r0), "=&r"(*r1), "=&r"(*r2), "=&r"(*r3), "=@cccs"(o) : "rZ"(a0), "rZ"(b0), "rZ"(a1), "rZ"(b1),
              "rZ"(a2), "rZ"(b2), "rZ"(a3), "rZ"(b3), "rZ"((unsigned)*c));
  *c = (carry)o;
}
FASTP_INLINE void adds5(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3, u64 *r4, u64 a4, u64 b4) {
  unsigned o;
  __asm__(".ifc %w16,wzr\nadds %x0, %x6, %x7\n.else\ncmp %w16, 1\nadcs %x0, %x6, %x7\n.endif\n"
      "adcs %x1, %x8, %x9\nadcs %x2, %x10, %x11\nadcs %x3, %x12, %x13\nadcs %x4, %x14, %x15"
      : "=&r"(*r0), "=&r"(*r1), "=&r"(*r2), "=&r"(*r3), "=&r"(*r4), "=@cccs"(o) : "rZ"(a0), "rZ"(b0),
              "rZ"(a1), "rZ"(b1), "rZ"(a2), "rZ"(b2), "rZ"(a3), "rZ"(b3), "rZ"(a4), "rZ"(b4),
              "rZ"((unsigned)*c));
  *c = (carry)o;
}
FASTP_INLINE void adds6(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3, u64 *r4, u64 a4, u64 b4, u64 *r5, u64 a5, u64 b5) {
  unsigned o;
  __asm__(".ifc %w19,wzr\nadds %x0, %x7, %x8\n.else\ncmp %w19, 1\nadcs %x0, %x7, %x8\n.endif\n"
      "adcs %x1, %x9, %x10\nadcs %x2, %x11, %x12\nadcs %x3, %x13, %x14\nadcs %x4, %x15, %x16\nadcs %x5, %x17, %x18"
      : "=&r"(*r0), "=&r"(*r1), "=&r"(*r2), "=&r"(*r3), "=&r"(*r4), "=&r"(*r5), "=@cccs"(o) : "rZ"(a0),
              "rZ"(b0), "rZ"(a1), "rZ"(b1), "rZ"(a2), "rZ"(b2), "rZ"(a3), "rZ"(b3), "rZ"(a4), "rZ"(b4),
              "rZ"(a5), "rZ"(b5), "rZ"((unsigned)*c));
  *c = (carry)o;
}
FASTP_INLINE void subs4(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3) {
  unsigned o;
  __asm__(".ifc %w13,wzr\nsubs %x0, %x5, %x6\n.else\ncmp wzr, %w13\nsbcs %x0, %x5, %x6\n.endif\n"
      "sbcs %x1, %x7, %x8\nsbcs %x2, %x9, %x10\nsbcs %x3, %x11, %x12"
      : "=&r"(*r0), "=&r"(*r1), "=&r"(*r2), "=&r"(*r3), "=@cccc"(o) : "rZ"(a0), "rZ"(b0), "rZ"(a1), "rZ"(b1),
              "rZ"(a2), "rZ"(b2), "rZ"(a3), "rZ"(b3), "rZ"((unsigned)*c));
  *c = (carry)o;
}
FASTP_INLINE void subs6(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3, u64 *r4, u64 a4, u64 b4, u64 *r5, u64 a5, u64 b5) {
  unsigned o;
  __asm__(".ifc %w19,wzr\nsubs %x0, %x7, %x8\n.else\ncmp wzr, %w19\nsbcs %x0, %x7, %x8\n.endif\n"
      "sbcs %x1, %x9, %x10\nsbcs %x2, %x11, %x12\nsbcs %x3, %x13, %x14\nsbcs %x4, %x15, %x16\nsbcs %x5, %x17, %x18"
      : "=&r"(*r0), "=&r"(*r1), "=&r"(*r2), "=&r"(*r3), "=&r"(*r4), "=&r"(*r5), "=@cccc"(o) : "rZ"(a0),
              "rZ"(b0), "rZ"(a1), "rZ"(b1), "rZ"(a2), "rZ"(b2), "rZ"(a3), "rZ"(b3), "rZ"(a4), "rZ"(b4),
              "rZ"(a5), "rZ"(b5), "rZ"((unsigned)*c));
  *c = (carry)o;
}
#else
FASTP_INLINE void adds2(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1) {
  *r0 = addc(c, a0, b0); *r1 = addc(c, a1, b1);
}
FASTP_INLINE void adds3(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2) {
  *r0 = addc(c, a0, b0); *r1 = addc(c, a1, b1); *r2 = addc(c, a2, b2);
}
FASTP_INLINE void adds4(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3) {
  *r0 = addc(c, a0, b0); *r1 = addc(c, a1, b1); *r2 = addc(c, a2, b2); *r3 = addc(c, a3, b3);
}
FASTP_INLINE void adds5(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3, u64 *r4, u64 a4, u64 b4) {
  *r0 = addc(c, a0, b0); *r1 = addc(c, a1, b1); *r2 = addc(c, a2, b2); *r3 = addc(c, a3, b3); *r4 = addc(c,
          a4, b4);
}
FASTP_INLINE void adds6(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3, u64 *r4, u64 a4, u64 b4, u64 *r5, u64 a5, u64 b5) {
  *r0 = addc(c, a0, b0); *r1 = addc(c, a1, b1); *r2 = addc(c, a2, b2); *r3 = addc(c, a3, b3); *r4 = addc(c,
          a4, b4); *r5 = addc(c, a5, b5);
}
FASTP_INLINE void subs4(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3) {
  *r0 = subb(c, a0, b0); *r1 = subb(c, a1, b1); *r2 = subb(c, a2, b2); *r3 = subb(c, a3, b3);
}
FASTP_INLINE void subs6(carry *c, u64 *r0, u64 a0, u64 b0, u64 *r1, u64 a1, u64 b1, u64 *r2, u64 a2, u64 b2,
        u64 *r3, u64 a3, u64 b3, u64 *r4, u64 a4, u64 b4, u64 *r5, u64 a5, u64 b5) {
  *r0 = subb(c, a0, b0); *r1 = subb(c, a1, b1); *r2 = subb(c, a2, b2); *r3 = subb(c, a3, b3); *r4 = subb(c,
          a4, b4); *r5 = subb(c, a5, b5);
}
#endif

/* ---- memory ---- */
/* a[i].  On x86-64 through an index register: on some cores the time of a plain load depends on words stored before. */
FASTP_INLINE u64 ld(const u64 *a, size_t i) {
#if defined(__x86_64__) && defined(__OPTIMIZE__)
  u64 x;
  if (__builtin_constant_p(i)) __asm__("mov{q %c2(,%1,1), %0| %0, [%1 * 1 + %c2]}" : "=r"(x) : "l"(a), "i"(8 * i), "m"(a[i]));
  else __asm__("mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}" : "=r"(x) : "r"(a), "l"(i), "m"(a[i]));
  return x;
#else
  return a[i];
#endif
}
/* On Zen 3 and 4 time can follow secret words where a loaded word becomes an address.  So addresses wait in vector
 * registers (hold, take), and those of arrays in the frame are made anew (here, room). */
#if defined(__x86_64__) && defined(__OPTIMIZE__)
#if defined(__AVX__)
#define FASTP_MOVQ "vmovq {%1, %0|%0, %1}"
#elif defined(__clang__)
#define FASTP_MOVQ "movq {%1, %0|%0, %1}"
#else
#define FASTP_MOVQ "%vmovq {%1, %0|%0, %1}"
#endif
#define hold(p) two p##_held; __asm__ volatile(FASTP_MOVQ : "=x"(p##_held) : "r"(p))
#define take(p) __asm__ volatile(FASTP_MOVQ : "=r"(p) : "x"(p##_held))
#define here(p) __extension__({ __typeof__(&*(p)) here_; __asm__ volatile("lea {%1, %0|%0, %1}" : "=r"(here_) : "m"(*(p))); \
  (__typeof__(here_))__builtin_assume_aligned(here_, sizeof(p) > 8 ? __alignof__(p) : 1); })
#define room(a, n) u64 a##_room[n], *a = here(a##_room)
#else
#define hold(p) (void)0
#define take(p) (void)0
#define here(p) (p)
#define room(a, n) u64 a[n]
#endif
/* Eight big-endian bytes. */
FASTP_INLINE u64 load_be64(const u8 *p) {
  return (u64)p[0] << 56 | (u64)p[1] << 48 | (u64)p[2] << 40 | (u64)p[3] << 32 | (u64)p[4] << 24 | (u64)p[5] << 16 | (u64)p[6] << 8 | p[7];
}
FASTP_INLINE void store_be64(u8 *p, u64 x) {
  p[0] = (u8)(x >> 56), p[1] = (u8)(x >> 48), p[2] = (u8)(x >> 40), p[3] = (u8)(x >> 32);
  p[4] = (u8)(x >> 24), p[5] = (u8)(x >> 16), p[6] = (u8)(x >> 8), p[7] = (u8)x;
}
FASTP_INLINE void copy(u64 *d, const u64 *s, size_t n) {
  size_t i = 0;
#ifdef __SSE2__ /* two words at a time */
  for (; i + 1 < n; i += 2) {
    two x = *(const two *)(s + i);
    __asm__("" : "+x"(x));
    *(two *)(d + i) = x;
  }
#endif
  for (; i < n; i++) d[i] = hide(s[i]); /* (hidden, so that it does not become a call of memcpy) */
}
#endif
