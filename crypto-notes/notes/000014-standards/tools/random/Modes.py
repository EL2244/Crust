#!/usr/bin/env python3
"""Modes.py SEED COUNT: vectors for Standards.Modes from Python's integers."""
import random, sys
rng = random.Random(int(sys.argv[1]))
b = lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
for _ in range(int(sys.argv[2])):
    n = rng.randrange(40)
    s, v = rng.choice([0, n, rng.randrange(n + 1)]), rng.choice([2**n - 1, rng.getrandbits(n)])
    print(f"LSB {s} {b(v, n)} => {b(v % 2**s, s)}\nMSB {s} {b(v, n)} => {b(v >> n - s, s)}")
    print(f"binary {v} {n} => {b(v, n)}\nint {b(v, n)} => {v}")
