#!/usr/bin/env python3
"""Prints odds.txt from the design's ref.py."""
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../..")
from ref import VRF, mp

p = VRF("1")
mu = 1 + mp.mpf(2) ** -p.mu
print("# I, N, and then away, back and mu, each times 2^128 exp(-N/2S) and rounded down.")
print("# Made by VRF.odds in ref.py, at 256 bits. The first N is that of the seed 00 01 ... 1f.")
for N, many in (2628096, True), (2687000, True), (1948492, False), (2971980, False):
    points = {s * (N + d) for s in (-1, 1) for d in (-1, 0, 1)} | {0}
    if many:
        points |= {N * i // 3 for i in range(-24, 25)} | {-1, 1, -16 * N, 16 * N, -(2**31), 2**31, 5 * 10**9}
    else:
        points |= {-6 * 10**9, 6 * 10**9}
    scale = mu * mp.exp(-mp.mpf(N) / (2 * p.S)) * 2**128
    for I in sorted(points):
        print(I, N, *(f"{int(x * scale):032x}" for x in (*p.odds(I, N), 1)))
