#!/usr/bin/env python3
"""Sp80038eSecond.py SEED COUNT: lengths and orders on random inputs, from Python's integers and strings."""
import random, sys
rng = random.Random(int(sys.argv[1]))
bits = lambda s: "".join(f"{b:08b}" for b in s)

for _ in range(int(sys.argv[2])):
    n = rng.choice([rng.randrange(128, 2 ** 28), 2 ** 27 + rng.randrange(-200, 200)])
    print(f"second.length {n // 128} {n % 128} => {n} {-(-n // 128)} b{int(n <= 2 ** 27)}")
    part, last = bits(rng.randbytes(16))[:rng.randrange(1, 128)], rng.randbytes(16)
    leading = [rng.randbytes(16) for _ in range(rng.randrange(4))]
    head = bits(b"".join(leading))
    print(f"second.orders b{part} x{last.hex()}", *("x" + s.hex() for s in leading),
          f"=> b{head}{bits(last)}{part} b{head}{part}{bits(last)}")
