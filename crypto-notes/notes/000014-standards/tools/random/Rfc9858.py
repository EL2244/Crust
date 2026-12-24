#!/usr/bin/env python3
"""Rfc9858.py SEED COUNT: vectors on random inputs from Python's integers and hashlib."""
import hashlib, random, sys
from Rfc8554 import vectors
rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
HASHES = {"SHA-256/192": (10, 5, lambda M: hashlib.sha256(M).digest()[:24]),
          "SHAKE256/256": (15, 9, lambda M: hashlib.shake_256(M).digest(32)),
          "SHAKE256/192": (20, 13, lambda M: hashlib.shake_256(M).digest(24))}
for name, (_, _, H) in HASHES.items():
    for _ in range(count):
        M = rng.randbytes(rng.randrange(300))
        print(f"{name} x{M.hex()} => x{H(M).hex()}")
print(*vectors(rng, count, HASHES.values()), sep="\n")
