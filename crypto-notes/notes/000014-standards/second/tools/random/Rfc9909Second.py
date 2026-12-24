#!/usr/bin/env python3
"""Rfc9909Second.py SEED COUNT: keys of random octets, in structures from the package pycryptodome."""
import random, sys
from Crypto.Util.asn1 import DerBitString, DerObjectId, DerOctetString, DerSequence
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
for _ in range(int(sys.argv[2])):
    first, i = rng.choice([20, 35]), rng.randrange(12)
    sk = rng.randbytes(4 * (16 + 8 * (i % 6 // 2)))
    algorithm = DerSequence([DerObjectId(f"2.16.840.1.101.3.4.3.{first + i}")])
    print(f"public {first + i} {x(sk[len(sk) // 2:])} => {x(DerSequence([algorithm, DerBitString(sk[len(sk) // 2:])]).encode())}")
    print(f"private {first + i} {x(sk)} fail => {x(DerSequence([0, algorithm, DerOctetString(sk)]).encode())}")
