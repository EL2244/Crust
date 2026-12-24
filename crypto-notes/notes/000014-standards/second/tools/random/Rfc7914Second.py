#!/usr/bin/env python3
"""Rfc7914Second.py SEED COUNT: vectors on random inputs from hashlib and the package pycryptodome. Python's
Mersenne Twister draws the inputs."""
import hashlib, random, sys
from Crypto.IO._PBES import PBES2
from Crypto.Util.asn1 import DerOctetString, DerSequence
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()

for _ in range(int(sys.argv[2])):
    P, S, M = (rng.randbytes(rng.choice([0, 1, 64, 65, rng.randrange(100)])) for _ in "PSM")
    N, r, p, n = 2 ** rng.randrange(1, 7), rng.randrange(1, 6), rng.randrange(1, 4), rng.randrange(1, 100)
    print(f"scrypt {x(P)} {x(S)} {N} {r} {p} {n} => {x(hashlib.scrypt(P, salt=S, n=N, r=r, p=p, dklen=n))}")
    B = rng.randbytes(128 * r)
    print(f"integerify {r} {x(B)} => {int.from_bytes(B[-64:], 'little')}")
    n = rng.choice([16, 24, 32])
    options = {"iteration_count": N, "block_size": r, "parallelization": p}
    info = DerSequence().decode(PBES2.encrypt(M, P, f"scryptAndAES{8 * n}-CBC", options, rng.randbytes))
    C = DerOctetString().decode(info[1]).payload
    print(f"id-pbes2 {x(info[0])} {n} x {x(P)} 0 {x(M)} => {x(C)}")
    print(f"id-pbes2 {x(info[0])} {n} x {x(P)} 1 {x(C)} => {x(M)}")
