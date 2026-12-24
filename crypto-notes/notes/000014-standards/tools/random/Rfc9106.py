#!/usr/bin/env python3
"""Rfc9106.py SEED COUNT: vectors on random inputs from hashlib and, if it is installed, the Python package
cryptography, which needs a salt of eight bytes or more."""
import hashlib, random, sys
rng = random.Random(int(sys.argv[1]))
try:
    from cryptography.hazmat.primitives.kdf.argon2 import Argon2d, Argon2i, Argon2id
except ImportError:
    Argon2d = None

for T in 1, 64:
    print(f"H' {T} x => x{hashlib.blake2b(T.to_bytes(4, 'little'), digest_size=T).hexdigest()}")

for _ in range(int(sys.argv[2])):
    x, A = rng.randrange(1, 65), rng.randbytes(rng.randrange(300))
    print(f"H {x} x{A.hex()} => x{hashlib.blake2b(A, digest_size=x).hexdigest()}")
    if Argon2d:
        y, p, t = rng.randrange(3), rng.randrange(1, 5), rng.randrange(1, 4)
        m, T = rng.randrange(8 * p, 20 * p), rng.choice([4, 64, 65, 96, 97, rng.randrange(4, 65), rng.randrange(65, 300)])
        P, S, K, X = (rng.randbytes(rng.choice([rng.randrange(lo, 40), rng.randrange(64, 300)])) for lo in (0, 8, 0, 0))
        tag = (Argon2d, Argon2i, Argon2id)[y](salt=S, length=T, iterations=t, lanes=p, memory_cost=m, secret=K or None,
                                              ad=X or None).derive(P)
        print(f"Argon2 x{P.hex()} x{S.hex()} {p} {T} {m} {t} x13 x{K.hex()} x{X.hex()} {y} => x{tag.hex()}")
