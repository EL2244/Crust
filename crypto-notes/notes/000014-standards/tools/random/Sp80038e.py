#!/usr/bin/env python3
"""Sp80038e.py SEED COUNT: the lengths of data units and keys that XTS in the package cryptography (OpenSSL)
accepts, and the two orderings by Python's strings. The inputs are drawn by Python's Mersenne Twister."""
import random, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))
bits = lambda s: "".join(f"{b:08b}" for b in s)

def accepts(n, k=32):
    try:
        Cipher(algorithms.AES(bytes(range(k))), modes.XTS(bytes(16))).encryptor().update(bytes(n))
    except ValueError:
        return False
    return True

for n in [2**24 - 1, 2**24, 2**24 + 1] + [rng.randrange(16, 2**25) for _ in range(int(sys.argv[2]))]:
    print(f"PermittedLength {8 * n} => b{int(accepts(n))}")
for n in range(1, 40):
    print(f"PossibleLength {8 * n} => b{int(accepts(n))}")
for k in range(80):
    print(f"KeySize {8 * k} => b{int(accepts(16, k))}")
for _ in range(int(sys.argv[2])):
    last, C = bits(rng.randbytes(16))[:rng.randrange(1, 128)], [rng.randbytes(16) for _ in range(rng.randrange(1, 5))]
    print(f"alternative b{last}", *("x" + c.hex() for c in C),
          f"=> b{bits(b''.join(C))}{last} b{bits(b''.join(C[:-1]))}{last}{bits(C[-1])}")
