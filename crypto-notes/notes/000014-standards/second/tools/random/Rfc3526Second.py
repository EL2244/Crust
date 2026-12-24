#!/usr/bin/env python3
"""Rfc3526Second.py SEED COUNT: digits of pi by the Chudnovsky series, the series of the text on small numbers, and
Fermat's test of (p - 1) / 2 to random bases. The inputs come from Python's Mersenne Twister."""
import math, random, sys
sys.set_int_max_str_digits(0)
rng = random.Random(int(sys.argv[1]))

def floor_pi(k):
    one, a, b, term, n = 1 << k + 200, 0, 0, 1 << k + 200, 0
    while term:
        a, b, n = a + term, b + n * term, n + 1
        term = -term * (6 * n - 5) * (2 * n - 1) * (6 * n - 1) * 24 // (n ** 3 * 640320 ** 3)
        term *= abs(term) > 1
    return 426880 * math.isqrt(10005 * one * one) * one // (13591409 * a + 545140134 * b) >> 200

for _ in range(int(sys.argv[2])):
    k, x, u, n = rng.randrange(3000), rng.randrange(2, 9), rng.getrandbits(rng.randrange(1, 90)), rng.randrange(5)
    print("second.floorPi", k, "=>", floor_pi(k))
    print("second.arctan", x, u, n, "=>", sum((-1) ** j * (u // x ** (2 * j) // (2 * (n + j) + 1)) for j in range(90)))
for group in 5, 14, 15, 16, 17, 18:
    print("second.fermat", group, rng.randrange(2, 2 ** 64), "=> b1")
