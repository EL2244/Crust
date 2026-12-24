#!/usr/bin/env python3
"""Rfc9858Second.py SEED COUNT: the vectors of Rfc8554Second.py for the parameter sets of both documents."""
import random, sys
from Rfc8554Second import HASH, main, x

rng = random.Random(int(sys.argv[1]))
for name, H in zip(("SHA-256/192", "SHAKE256/256", "SHAKE256/192"), HASH[1:]):
    for _ in range(int(sys.argv[2])):
        m = rng.randbytes(rng.randrange(300))
        print(f"second.{name} {x(m)} => {x(H(m))}")
main(range(1, 17), [5, 10, 15, 20], True)
