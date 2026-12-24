#!/usr/bin/env python3
"""Rfc7919.py SEED COUNT: the groups as the openssl command names them, and the checks on random inputs."""
import random, sys
from Rfc3526 import group

rng = random.Random(int(sys.argv[1]))
P = {256 + i: group(f"ffdhe{b}") for i, b in enumerate((2048, 3072, 4096, 6144, 8192))}
for c, G in P.items():
    print(f"group {c} => {G.p.bit_length()} {G.p} {G.g} {G.p // 2}")
for _ in range(int(sys.argv[2])):
    p = rng.randrange(12)
    for Y in range(13):
        print(f"validate {p} {Y} =>", int(Y in range(2, p - 1)))
        print(f"traditional {p} {Y} =>", int(Y in range(2, p - 1)))
        print(f"exchange {p} {Y} =>", 0 if Y in range(2, p - 1) else 40)
    extension, selected = rng.sample([23, 24, 255, 256, 257, 258, 300, 511, 512], rng.randrange(4)), rng.choice([0, 256, 257])
    for suite in 0, 1:
        print(f"selectable {len(extension)}", *extension, suite, selected, "=>",
              int(suite and (selected in extension or not any(c >> 8 == 1 for c in extension))))
    good, suites = rng.sample([23, 24, 255, 256, 257, 300, 511, 512], rng.randrange(6)), rng.sample(range(6), rng.randrange(4))
    show, field = lambda l: " ".join(map(str, [len(l), *l])), [c for c in extension if c >> 8 == 1]
    for other in 0, 1:
        print("hello", show(extension), show(good), other, "=>", 71 * bool(field and not other and not set(field) & set(good)))
    pairs = [(s, c) for c in extension for s in suites if c in good and s % 2 == (c in field)]
    print("preferred", show(suites), show(extension), show(good), "=>", *(pairs[0] if pairs else ["fail"]))
    offered, bits = rng.sample([256, 257], rng.randrange(3)), rng.choice([767, 768, 1023, 1024])
    for p in P[256].p, 2 ** (bits - 1), 2**bits - 1:
        g, accepted, least, Y = rng.choice([2, 5]), rng.choice([2, 5]), rng.choice([0, p, p + 1]), rng.choice([1, 2, p - 2, p - 1])
        known = any(P[c].p == p and g == 2 for c in offered) or p.bit_length() >= 768 and g == accepted and least <= p
        head, tail = f"client {len(offered)} {' '.join(map(str, offered))}", f"{accepted} {least} {p} {g} {Y}"
        print(f"{head} 1 {tail} =>", 71 if not known else 0 if 1 < Y < p - 1 else 40)
        print(f"{head} 0 {tail} => fail\nsize {p} =>", int(p.bit_length() >= 768), int(p.bit_length() >= 1024))
