#!/usr/bin/env python3
"""X690Second.py SEED COUNT: vectors on random inputs from the package pycryptodome."""
import random, sys
from Crypto.Util.asn1 import DerBitString, DerInteger, DerObjectId, DerOctetString, DerSequence, DerSetOf
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
both = lambda op, args, e: print(f"{op} {args} => {x(e)}\n{op}? {x(e)} => {args}")
integer = lambda: rng.choice([-1, 1]) * (1 << rng.randrange(300)) + rng.choice([-1, 0, 1, rng.getrandbits(40)])
for _ in range(int(sys.argv[2])):
    z, s = integer(), rng.randbytes(rng.choice([0, 1, 126, 127, 128, 255, 256, 257, 65535, 65536][:8 + 2 * (rng.random() < .1)]))
    both("integer", z, DerInteger(z).encode())
    both("octets", x(s), DerOctetString(s).encode())
    both("bits", "b" + "".join(f"{b:08b}" for b in s[:300]), DerBitString(s[:300]).encode())
    X = rng.randrange(3)
    arcs = [X, rng.randrange(40), *(rng.choice([0, 127, 128, 16383, 16384, rng.getrandbits(70)]) for _ in range(rng.randrange(6)))]
    both("oid", " ".join(map(str, arcs)), DerObjectId(".".join(map(str, arcs))).encode())
    zs = [integer() for _ in range(rng.randrange(1, 6))]
    both("integers", " ".join(map(str, zs)), DerSequence(zs).encode())
    members = {rng.randbytes(rng.choice([0, 1, 2, 130])) for _ in range(5)}
    e = DerSetOf([DerOctetString(m).encode() for m in members]).encode()
    print(f"bag {' '.join(map(x, members))} => {x(e)}\nany? {x(e)} => 0 17 1 {x(e[2 + max(0, e[1] - 128):])}")
