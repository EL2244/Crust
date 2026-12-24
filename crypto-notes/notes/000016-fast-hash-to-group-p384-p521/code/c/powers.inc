/* Addition chains, written once: powers.h reads them for one element and for two side by side.
 * xk is a^(2^k - 1), a run of k ones in the exponent; yk has the pattern 01 repeated k times.
 * a has magnitude 1, r magnitude 3; r is not a. */

/* r = a^(2^n) b */
STEP void CHAIN(step)(T r, const T a, uint64_t n, const T b) {
  T t;
  SQRN(t, a, n);
  MUL(r, t, b);
}

#if CURVE == 384
/* The common top of (p + 1)/4, (p + 1)/8 and (p - 3)/4: 255 ones, a zero, 32 ones. */
STEP void CHAIN(top)(T r, T x30, const T a) {
  T x2, x3, x6, x12, x15, x60, x120, x240, x255, t;
  CHAIN(step)(x2, a, 1, a);
  CHAIN(step)(x3, x2, 1, a);
  CHAIN(step)(x6, x3, 3, x3);
  CHAIN(step)(x12, x6, 6, x6);
  CHAIN(step)(x15, x12, 3, x3);
  CHAIN(step)(x30, x15, 15, x15);
  CHAIN(step)(x60, x30, 30, x30);
  CHAIN(step)(x120, x60, 60, x60);
  CHAIN(step)(x240, x120, 120, x120);
  CHAIN(step)(x255, x240, 15, x15);
  CHAIN(step)(t, x255, 31, x30);
  CHAIN(step)(r, t, 2, x2);
}
STEP void CHAIN(p1d4)(T r, const T a) {
  T t, u, x30;
  CHAIN(top)(t, x30, a);
  CHAIN(step)(u, t, 64, a);
  SQRN(r, u, 30);
}
STEP void CHAIN(p1d8)(T r, const T a) {
  T t, u, x30;
  CHAIN(top)(t, x30, a);
  CHAIN(step)(u, t, 64, a);
  SQRN(r, u, 29);
}
STEP void CHAIN(m3d4)(T r, const T a) {
  T t, x30;
  CHAIN(top)(t, x30, a);
  CHAIN(step)(r, t, 94, x30);
}
STEP void CHAIN(m7d8)(T r, const T a) {
  T x2, x4, x8, x16, x24, x28, x29, x57, x85, x170, x255, t, u;
  CHAIN(step)(x2, a, 1, a);
  CHAIN(step)(x4, x2, 2, x2);
  CHAIN(step)(x8, x4, 4, x4);
  CHAIN(step)(x16, x8, 8, x8);
  CHAIN(step)(x24, x16, 8, x8);
  CHAIN(step)(x28, x24, 4, x4);
  CHAIN(step)(x29, x28, 1, a);
  CHAIN(step)(x57, x29, 28, x28);
  CHAIN(step)(x85, x57, 28, x28);
  CHAIN(step)(x170, x85, 85, x85);
  CHAIN(step)(x255, x170, 85, x85);
  CHAIN(step)(t, x255, 29, x28);
  CHAIN(step)(u, t, 4, x4);
  CHAIN(step)(r, u, 93, x29);
}
/* The common top of (p + 1)/12 and (p - 11)/12. */
STEP void CHAIN(top12)(T r, T y15, const T a) {
  T y2, y3, y6, y12, y16, y32, y48, y96, y112, y127, t;
  CHAIN(step)(y2, a, 2, a);
  CHAIN(step)(y3, y2, 2, a);
  CHAIN(step)(y6, y3, 6, y3);
  CHAIN(step)(y12, y6, 12, y6);
  CHAIN(step)(y15, y12, 6, y3);
  CHAIN(step)(y16, y15, 2, a);
  CHAIN(step)(y32, y16, 32, y16);
  CHAIN(step)(y48, y32, 32, y16);
  CHAIN(step)(y96, y48, 96, y48);
  CHAIN(step)(y112, y96, 32, y16);
  CHAIN(step)(y127, y112, 30, y15);
  CHAIN(step)(t, y127, 34, y16);
  CHAIN(step)(r, t, 63, y48);
}
STEP void CHAIN(p1d12)(T r, const T a) {
  T t, u, y15;
  CHAIN(top12)(t, y15, a);
  CHAIN(step)(u, t, 1, a);
  SQRN(r, u, 30);
}
STEP void CHAIN(m11d12)(T r, const T a) {
  T t, u, y15;
  CHAIN(top12)(t, y15, a);
  CHAIN(step)(u, t, 30, y15);
  CHAIN(step)(r, u, 1, y15);
}
#else
STEP void CHAIN(p1d4)(T r, const T a) { SQRN(r, a, 519); }
STEP void CHAIN(p1d8)(T r, const T a) { SQRN(r, a, 518); }
STEP void CHAIN(ones512)(T r, const T x8) {
  T x16, x32, x64, x128, x256;
  CHAIN(step)(x16, x8, 8, x8);
  CHAIN(step)(x32, x16, 16, x16);
  CHAIN(step)(x64, x32, 32, x32);
  CHAIN(step)(x128, x64, 64, x64);
  CHAIN(step)(x256, x128, 128, x128);
  CHAIN(step)(r, x256, 256, x256);
}
STEP void CHAIN(m3d4)(T r, const T a) { /* 519 ones */
  T x2, x3, x6, x7, x8, x512;
  CHAIN(step)(x2, a, 1, a);
  CHAIN(step)(x3, x2, 1, a);
  CHAIN(step)(x6, x3, 3, x3);
  CHAIN(step)(x7, x6, 1, a);
  CHAIN(step)(x8, x7, 1, a);
  CHAIN(ones512)(x512, x8);
  CHAIN(step)(r, x512, 7, x7);
}
STEP void CHAIN(m7d8)(T r, const T a) { /* 518 ones */
  T x2, x4, x6, x8, x512;
  CHAIN(step)(x2, a, 1, a);
  CHAIN(step)(x4, x2, 2, x2);
  CHAIN(step)(x6, x4, 2, x2);
  CHAIN(step)(x8, x6, 2, x2);
  CHAIN(ones512)(x512, x8);
  CHAIN(step)(r, x512, 6, x6);
}
#endif
