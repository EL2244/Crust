#!/usr/bin/env python3
"""Rfc7919Second.py SEED COUNT: digits of e from its continued fraction, Fermat's test of q to random bases, and the
rules of sections 3 to 6 written as conditions. The inputs come from Python's Mersenne Twister."""
import random, sys
sys.set_int_max_str_digits(0)
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print("second." + " ".join(map(str, words)))
listed = lambda x: "fail" if x is None else " ".join(map(str, [len(x), *x]))

def floor_e(k):
    (a, b), (c, d), n = (1, 0), (2, 1), 1
    while d.bit_length() < k // 2 + 60:
        for t in 1, 2 * n, 1:
            (a, b), (c, d) = (c, d), (t * c + a, t * d + b)
        n += 1
    return (c << k) // d

modulus = lambda b, x: 2 ** b - 2 ** (b - 64) + (floor_e(b - 130) + x) * 2 ** 64 - 1
named = {256: modulus(2048, 560316), 257: modulus(3072, 2625351)}
for group in range(256, 261):
    out("fermat", group, rng.randrange(2, 2 ** 64), "=> 1")
for c in 0, 1, 255, 256, 261, 507, 508, 511, 512, 767, 65535:
    out("codepoint", c, "=>", int(256 <= c <= 511), int(508 <= c <= 511))
for _ in range(int(sys.argv[2])):
    k, x = rng.randrange(3000), rng.getrandbits(24)
    out("floorE", k, "=>", floor_e(k))
    out("modulus", k, x, "=>", modulus(k + 130, x))
    p, m = rng.randrange(40), rng.randrange(5)
    for y in range(p + 2):
        out("ranges", p, m, y, "=>", int(1 < y < p - 1), int(2 <= y <= p - 2), int(2 ** m <= y <= 2 ** (m + 1)),
            "" if 1 < y < p - 1 else 40)
    for _ in range(10):
        offered, bits, signature = rng.sample([23, 256, 257, 300], rng.randrange(4)), rng.choice([767, 1023, 4000]), rng.randrange(3)
        p, g = rng.choice([*named.values(), 2 ** bits - 1, 2 ** bits]), rng.choice([2, 2, 5])
        y = rng.choice([0, 1, 2, p - 2, p - 1, p])
        known = g == 2 and p in [named[c] for c in offered if c in named]
        out("client", listed(offered), bits, signature, p, g, y, "=>", 0 if signature == 0 else
            71 if not known and p.bit_length() <= bits else "" if 1 < y < p - 1 else 40)
    for _ in range(40):
        some = lambda xs: rng.sample(xs, rng.randrange(len(xs) + 1))
        suites, suite, group = some([1, 2, 3, 4]), some([1, 2, 3, 4]), some([23, 256, 257, 300])
        groups = rng.choice([None, some([23, 24]), some([23, 256, 257, 300])])
        ffdhe, s, c = [c for c in groups or [] if 256 <= c <= 511], rng.randrange(1, 5), rng.choice([23, 256, 257, 300])
        head = " ".join(map(listed, (suites, groups, suite, group)))
        out("server", head, 0, s, c, "=>", int(s in suites and s % 2 and c in ffdhe and c in group))
        out("server", head, 1, s, "=>", int(s in suites and s % 2 and not ffdhe))
        out("server", head, 2, s, "=>", int(s in suites and s % 2 == 0 and s in suite))
        stuck = ffdhe and not set(ffdhe) & set(group) and not [t for t in suites if t % 2 == 0 and t in suite]
        out("server", head, 3, 71, "=> 1")
        out("server", head, 3, 40, "=>", int(not stuck))
        out("preferred", listed(group), listed(groups or []), "=>", next((c for c in groups or [] if c in group), "fail"))
