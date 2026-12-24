#!/usr/bin/env python3
"""The share of challenges whose opening fits T seeds, on ref.py's tree of 11 groups of 2^11 leaves, and the chance that 2^20 counters all fail.
For each node and each set of groups whose hidden leaves lie below it, F holds the generating function of the seeds sent, at roots of unity.
A node's F is the subset convolution of its children's."""
import math
import numpy as np
t, b, M = 11, 11, 256; L, S = t << b, 1 << t; z = np.exp(2j*np.pi*np.arange(M//2+1)/M); pc = np.array([s.bit_count() for s in range(S)])
def zeta(a, sign):
    a = a.reshape((-1,)+(2,)*t+(len(z),))
    for i in range(t):
        lo = [slice(None)]*a.ndim; hi = list(lo); lo[1+i], hi[1+i] = 0, 1; a[tuple(hi)] += sign*a[tuple(lo)]
    return a.reshape(-1, S, len(z))
def rank(f): return zeta(np.array([f*(pc == k)[:, None] for k in range(t+1)]), 1)
def shape(p):
    "Complete subtrees of one height whose first leaves lie in the same group have the same F."
    lo = hi = p; h = 0
    while lo < L: lo, hi, h = 2*lo, 2*hi+1, h+1
    return (h, (lo-L) % t) if hi < 2*L and hi >> 1 < L else p
memo = {}
def F(p):
    if p >= L:
        f = np.zeros((S, len(z)), complex); f[0], f[1 << (p-L) % t] = z, 2.0**-b; return f
    if shape(p) not in memo:
        a, c = rank(F(2*p)), rank(F(2*p+1)); f = zeta(np.array([sum(a[i]*c[k-i] for i in range(k+1)) for k in range(t+1)]), -1)[pc, np.arange(S)]
        f[0] = z; memo[shape(p)] = f
    return memo[shape(p)]
d = np.fft.irfft(np.conj(F(1)[S-1]), M); assert abs(d.sum()-1) < 1e-9
for work, T in ((9, 106), (10, 109)):
    share = d[:T+1].sum(); print(f"at most {T} seeds: share {share:.5f}; with {work} bits of work, 2^20 counters all fail with probability 2^{2**20*math.log2(1-share/2**work):.1f}")
