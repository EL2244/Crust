/* Reads cases, has a processor take one step on each, and prints the results. The formats are those of lean/tools/Bytes.lean.
   Data lie at 0x10000 (8 kB), code at 0x12000. The including file defines NREG and step(), and calls front(). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef unsigned char u8;
#define DATA 0x10000ul
#define CODE 0x12000ul
struct state { u64 r[32], ip, flags; u128 v[32]; };
static int step(struct state *s); /* 0, or not 0 for a fault */
static u128 num(const char *s) { u128 v = 0; for (; *s; s++) v = v << 4 | (u128)(*s % 16 + 9 * (*s > '9')); return v; }
static void put(u128 v) { if (v >> 64) printf(" %lx%016lx", (u64)(v >> 64), (u64)v); else printf(" %lx", (u64)v); }
/* m: the bytes from DATA on. The code page holds traps but for the instruction. */
static void front(u8 *m) {
  static u8 ref[0x2000], traps[0x1000]; char *line = 0, *f[70]; size_t cap = 0;
  for (u64 a = DATA; a < CODE; a++) ref[a - DATA] = (u8)(a % 8 < 5 || a / 64 % 2 == 0 ? a * 167 + a / 256 * 13 + 5 : 0);
  memcpy(m, ref, 0x2000);
  for (int k = 0; k < 0x1000; k++) traps[k] = NREG == 16 ? 0xcc : "\0\0\x20\xd4"[k % 4];
  while (getline(&line, &cap, stdin) > 0) {
    int c = 0; struct state s;
    for (char *t = strtok(line, " \n"); t && c < 70; t = strtok(0, " \n")) f[c++] = t;
    size_t n = strlen(f[0]) / 2; memcpy(m + 0x2000, traps, 0x1000); /* an earlier case may have stored here */
    for (size_t k = 0; k < n; k++) { char b[3] = {f[0][2 * k], f[0][2 * k + 1], 0}; m[0x2000 + k] = (u8)num(b); }
    s.ip = CODE; s.flags = (u64)num(f[3]);
    for (int k = 0; k < NREG; k++) { s.r[k] = (u64)num(f[4 + k]); s.v[k] = num(f[4 + NREG + k]); }
    int e = step(&s);
    if (e) { printf("fault %d\n", e); memcpy(m, ref, 0x2000); continue; }
    printf("ok %lx", s.ip);
    for (int k = 0; k < NREG; k++) put(s.r[k]);
    for (int k = 0; k < NREG; k++) put(s.v[k]);
    printf(" m:");
    if (memcmp(m, ref, 0x2000)) for (int a = 0; a < 0x2000; a++) if (m[a] != ref[a]) { printf("%lx=%x,", DATA + a, m[a]); m[a] = ref[a]; }
    printf(" | %lx -\n", s.flags);
  }
}
