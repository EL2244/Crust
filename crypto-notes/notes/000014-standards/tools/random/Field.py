#!/usr/bin/env python3
"""Field.py SEED COUNT: vectors for Standards.Field from Python's integers."""
import random, sys
rng = random.Random(int(sys.argv[1]))
for _ in range(int(sys.argv[2])):
    for p in (3, 7, 251, 2**255 - 19, 2**448 - 2**224 - 1):
        x, y = (rng.choice([0, 1, p - 1, rng.randrange(p), rng.randrange(p)]) for _ in range(2))
        inv = lambda a: pow(a, -1, p) if a else 0
        print(f"gf {p} {x} {y} =>", *(v % p for v in (x + y, x - y, x * y, x * inv(y), -x, inv(x), pow(x, y, p), x + 1000)))
        n, k = rng.choice([p - 1, p, p + 1, rng.randrange(3 * p)]), (p.bit_length() + 7) // 8 + rng.randrange(2)
        print(f"gf-of {p} {n} => {n % p} {n if n < p else 'fail'}")
        print(f"gf-bytes {p} {x} {k} => x{x.to_bytes(k, 'little').hex()}")
    print(f"gf-elements {k} =>", *range(k))
    n, x, k = rng.randrange(1, 2 ** rng.randrange(1, 300)), rng.getrandbits(300), rng.choice([0, 1, rng.getrandbits(99)])
    print(f"powMod {n} {x} {k} => {pow(x, k, n)}")
print(*(f"IsPrime {p} => {int(p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29))}" for p in range(31)), sep="\n")
