#!/usr/bin/env python3
"""Rfc9861Second.py SEED COUNT: vectors on random inputs from Python's integers and, if it is installed,
PyCryptodome, which has TurboSHAKE128, TurboSHAKE256 and KT128."""
import random, sys
rng = random.Random(int(sys.argv[1]))
try:
    from Crypto.Hash import KangarooTwelve, TurboSHAKE128, TurboSHAKE256
except ImportError:
    KangarooTwelve = None
x = lambda s: "x" + s.hex()
both = lambda op, rest: print(f"second.{op} {rest}\nsecond.A.{op} {rest}")

for _ in range(int(sys.argv[2])):
    n = rng.choice([rng.randrange(9), rng.randrange(256)])
    v = rng.choice([rng.randrange(256**n), 256**n - 1, 256**min(n, 254)])
    k = (v.bit_length() + 7) // 8
    for op in ("", "Pseudocode."):
        print(f"second.{op}length_encode {v} => {x(v.to_bytes(k, 'big') + bytes([k]))}")
    a, b, y = rng.randbytes(8), rng.randbytes(8), rng.randrange(301)
    w = int.from_bytes(a, "little") << y % 64
    print(f"second.A.ROL64 {x(a)} {y} => {x(((w | w >> 64) % 2**64).to_bytes(8, 'little'))}")
    print(f"second.andNot {x(a)} {x(b)} => {x(bytes(c & d for c, d in zip(a, b)))} {x(bytes(255 - c for c in a))}")
    if KangarooTwelve:
        near = lambda rate, top: rng.choice([rng.randrange(top), rate * rng.randrange(1, 4) + rng.randrange(-2, 2)])
        for name, f, rate in (("TurboSHAKE128", TurboSHAKE128, 168), ("TurboSHAKE256", TurboSHAKE256, 136)):
            m, d, length = rng.randbytes(near(rate, 500)), rng.randrange(1, 128), near(rate, 500)
            both(name, f"{x(m)} x{d:02x} {length} => {x(f.new(data=m, domain=d).read(length))}")
        c = rng.randbytes(rng.choice([0, rng.randrange(300)]))
        m, length = rng.randbytes(max(0, near(8192, 20000) - len(c) - rng.randrange(4))), near(168, 300)
        both("KT128", f"{x(m)} {x(c)} {length} => {x(KangarooTwelve.new(data=m, custom=c).read(length))}")
