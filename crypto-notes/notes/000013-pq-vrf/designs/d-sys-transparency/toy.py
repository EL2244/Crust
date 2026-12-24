#!/usr/bin/env python3
"""Toy attacks for README.md."""
import hashlib, random
from collections import defaultdict
R = random.Random(1)
def H(*a, n=32): return int.from_bytes(hashlib.shake_128(repr(a).encode()).digest(n), "little")
def gmul(a, b, p):
    r, top = 0, 1 << p.bit_length()-1
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
        if a & top: a ^= p
    return r
def gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length(): a ^= b << a.bit_length()-b.bit_length()
        a, b = b, a
    return a
def irreducible(p):
    n, x = p.bit_length()-1, 2
    for i in range(1, n+1):
        x = gmul(x, x, p)
        if i < n and n % i == 0 and gcd(p, x ^ 2) != 1: return False
    return x == 2
P320, P40 = 1 << 320 | 27, 1 << 40 | 57
print("1. field moduli irreducible:", irreducible(P320), irreducible(P40))

# 2. An intruder plants 256 labels whose inputs differ only in the keyed lanes, and then attacks the NEXT key (16 bits of a 40-bit state).
def planted(multiply):
    k, a, tag = R.getrandbits(16), R.getrandbits(40) | 1, R.random(); P = lambda z: H(tag, z, n=5)
    groups = defaultdict(dict)
    for u in range(1 << 30, (1 << 30)+256):
        h = gmul(a, u, P40) if multiply else a ^ u; y = P(h ^ k) ^ k; groups[h >> 16][y >> 16] = h
    high, table = max(groups.items(), key=lambda g: len(g[1])); done, queries = set(), 0
    for low in range(1 << 16):
        z = high << 16 | low; keys = {z ^ h for h in table.values()}
        if keys <= done: continue
        done |= keys; queries += 1
        if table.get(P(z) >> 16, -1) ^ z == k: return queries
print("2. planted labels, mean queries to a 16-bit key: salt added", sum(planted(0) for _ in range(6))//6, "; salt multiplied", sum(planted(1) for _ in range(40))//40)
