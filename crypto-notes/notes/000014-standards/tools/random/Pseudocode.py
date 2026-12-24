#!/usr/bin/env python3
"""Pseudocode.py SEED COUNT: vectors for Standards.Pseudocode from Python's lists."""
import random, sys
rng = random.Random(int(sys.argv[1]))
for _ in range(int(sys.argv[2])):
    t = rng.randbytes(rng.randrange(9))
    k, m = sorted(rng.choices(range(len(t) + 1), k=2))
    print(f"slice x{t.hex()} {k} {m} => x{t[k:m].hex()}\nsum x{t.hex()} => {sum(t)}")
    print(f"loop {m} {3 * len(t)} {k} =>", *range(m, 3 * len(t), k + 1))
