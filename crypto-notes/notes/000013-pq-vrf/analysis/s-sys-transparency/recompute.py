#!/usr/bin/env python3
"""Sizes from the README's algorithms. Imports nothing from the design."""
import math, numpy as np
rng = np.random.default_rng(1); up = lambda n: math.ceil(math.log2(n))
def plain(l, d, msgs=0): return 11*l//8 + (d+3+msgs)*(312+128)//8 + 16*{9: 106, 15: 109}[d] + 11*32 + 16+16+4
def lean(l, d, tau, b): return 16*b + tau*(17+(l-128)//8) + 55*(d+3) + math.ceil(b/8) + 4 + 16
def messages(nu, layers): return sum(2*nu + 2*up(g) + 3 for g in layers)
LISTS = dict(ascon=(1024, 9, 18, [320]*24), aes=(2176, 15, 18, [32*g for g in (9, 3, 6, 18)]*10), anchor=(512, 9, 18, [320]*12+[640]*12+[320]*12),
             carry=(1024, 9, 16, [960]*12+[1280]*12+[640]*12+[480, 160]))
size = {}
for k, (l, d, nu, layers) in LISTS.items(): size[k] = plain(l, d, messages(nu, layers))/2**nu; print(k, sum(layers), "ANDs,", plain(l, d, messages(nu, layers)), "B")
EV = {"ascon": plain(512+960, 9)+120, "aes": plain(1088+960, 15)+48, "ascon lean": lean(1472, 9, 9, 113)+120,
      "aes lean": lean(2048, 15, 10, 115)+48, "ascon, one": plain(832, 9)+40, "aes, one": plain(1408, 15)+16}; print(EV)
N = 22528; leaves = N + 11*rng.integers(0, 2048, (40000, 11)) + np.arange(11)
opened = np.array([len({int(p) >> t for p in row for t in range(int(p).bit_length())}) - 21 for row in leaves])
for T, g, d in ((106, 9, 9), (109, 10, 15)): print(f"T = {T}: {2**g/np.mean(opened <= T):.0f} hashes to grind; error 2^{math.log2(d)-121-g:.2f}")
def walk(n, present, label):
    "Mean bytes of a trie path: nonempty siblings, a bitmap with its length, and for absence any leaf that is met."
    out = []
    for _ in range(20000):
        m, sib, depth = int(n), 0, 0
        while m > (0 if present else 1): k = rng.binomial(m, .5); sib += k < m; m = k; depth += 1
        out.append(32*sib + 1 + math.ceil(depth/8) + (32 + label - depth//8 if m else 0))
    return np.mean(out)
names, month = 3e9, 1250*30*86400; P, A, A32 = walk(names+month, 1, 40), walk(names+month, 0, 40), walk(names+month, 0, 32); EP = 4
print(f"monthly tree: presence {P:.0f}, absence {A:.0f}")
print(f"anchored: one update {80 + P+16 + P+16+16+EP + A:.0f}; none {40 + P+16 + 32+16+EP + A:.0f}; each more {P+16+32+EP:.0f}; absent {EV['ascon, one']+A:.0f}")
chain = P+16+32 + P+16+16+EP + A32; print(f"pointers: ECVRF {80+chain:.0f}, Ascon {3464+chain:.0f}, lattice {886+chain:.0f}")
P, A = walk(1e11, 1, 40), walk(1e11, 0, 40); paths = P+32+EP + P+16+EP + A
print("lasting tree:", {k: round(v+paths) for k, v in dict(EV, ecvrf=144).items() if "one" not in k})
rows = 2*names+month; print(f"anchored rotation: {(names*(160+40+size['anchor']) + rows*(20+size['carry']))/1e12:.2f} TB")
print(f"Theorem 4's factor for a month of updates: 2^{math.log2(2*month):.1f}; for all entries of a generation 2^{math.log2(2*(names+month)):.1f}")
