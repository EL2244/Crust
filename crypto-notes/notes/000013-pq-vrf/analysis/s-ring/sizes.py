"""Sizes from the descriptions in the READMEs of d-ring and d-symmetric: listed, recomputed, and their difference.
Tree openings are simulated. Uses neither calc.py nor the shared model."""
import math, numpy as np
from functools import lru_cache
rng = np.random.default_rng(7)
@lru_cache(None)
def opened(tau, b):
    "Distribution of the number of seeds that open one heap with interleaved groups."
    lo, big = divmod(b, tau); leaves = (tau+big) << lo; h = np.zeros(400)
    for _ in range(16 if tau < 14 else 3):
        j = np.stack([rng.integers(1 << lo+(i < big), size=1 << 17) for i in range(tau)], 1)
        p = leaves + np.arange(tau) + np.minimum(j, 1 << lo)*tau + np.maximum(j-(1 << lo), 0)*big
        D = (2*leaves-1).bit_length()-1; deep = p >> D > 0; n = deep.sum(1); p = np.sort(np.where(deep, p >> 1, p), 1).astype(np.int32)
        for s in range(D): n += 1 + (np.diff(p >> s, axis=1) > 0).sum(1)
        h += np.bincount(n+1-2*tau, minlength=400)
    return h.cumsum()/h.sum()
def proof(l, d, stock=False, fast=False):
    out = []
    for tau in ((16, 17) if fast else (11, 12)):
        for b in range(119, 129):
            g = max(0, math.ceil(128+math.log2(d/3))-b); work = 387 if fast else 5527
            if (tau+b % tau) << b//tau > (3072 if fast else 22528) or 2**g > work: continue
            T = int(np.argmax(opened(tau, b)*work >= 2**g))
            out.append(16*T + 32*tau + math.ceil(tau*l/8) + (tau*(16*d+2) if stock else 55*(d+3)) + 20 + 16)
    return min(out)
@lru_cache(None)
def sel(N, t): return N-1 if t == 1 or N == 1 else min(b-1+sel(-(-N//b), t-1) for b in range(2, int(N**(1/t))+3))
F = {"ascon": (160+64+960, 9, 40)}
def linear(f, N, **k): l, d, v = f; return v + min(proof(l+sel(N, t), t, **k) for t in range(d, d+6))
M = {}
for name, f in F.items():
    for n in (5, 10, 20): M[f"{name}-2^{n}"] = linear(f, 2**n)
    M[f"{name}-2^10-stock"] = linear(f, 1024, stock=True)
    M[f"{name}-2^10-fast"] = linear(f, 1024, fast=True)
for n in (10, 20): M[f"ascon-ascontree-2^{n}"] = min(40+proof(1184+640*(n-c+1)+n, 16)+32+20*2**c for c in range(9))
LISTED = 4419, 4428, 4459, 5374, 5484, 10571, 19385
for (k, v), e in zip(M.items(), LISTED): print(k, e, v, v-e)
