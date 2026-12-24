#!/usr/bin/env python3
"""An attack after a theft of the key, on labels of the form E(alpha*u)."""
import hashlib, random
R = random.Random(7)
def H(*a): return int.from_bytes(hashlib.blake2b(repr(a).encode(), digest_size=8).digest(), "little")
# One planted label with u = 0 is fixed by every multiplier. 14-bit keys in a 40-bit state, 60 generations of one parity.
def zero(affine, G=60):
    tag = R.random(); P = lambda z: H(tag, z) >> 24; table = {}; first = None
    for g in range(G):
        k, h = R.getrandbits(14), R.getrandbits(40) if affine else 0; y = P(h ^ k) ^ k; table[h >> 14, y >> 14] = (h, y); first = h if first is None else first
    for q in range(1 << 14):
        z = first ^ q; v = P(z); e = table.get((z >> 14, v >> 14))
        if e and e[0] ^ z == e[1] ^ v: return q+1
print("mean queries to some later key: alpha*u", sum(zero(0) for _ in range(200))//200, "; alpha*u + beta", sum(zero(1) for _ in range(200))//200)
