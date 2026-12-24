#!/usr/bin/env python3
"""BinaryField.py SEED COUNT: vectors for Standards.BinaryField, from PARI if cypari is installed, and otherwise
from the functions below. A polynomial is the number whose bits are its coefficients."""
import random, sys
try:
    from cypari import pari
except ImportError:
    pari = None

IRREDUCIBLE = [(1, 1), (3, 3), (3, 5), (5, 5), (7, 3), (8, 27), (9, 3), (13, 27), (163, 201), (233, 2**74 + 1), (571, 1061)]
poly = lambda a: f"Mod(1,2)*Pol(binary({a}),'t)"
number = lambda e: int(pari(f"subst(lift(lift({e})),'t,2)"))

def reduce(m, r, a):
    if pari:
        return number(f"Mod({poly(a)},{poly(2**m + r)})")
    while a >> m:
        a ^= (2**m + r) << (a.bit_length() - 1 - m)
    return a

def mul(m, r, a, b):
    if pari:
        return number(f"Mod({poly(a)}*{poly(b)},{poly(2**m + r)})")
    c = 0
    for i in range(b.bit_length()):
        c ^= (b >> i & 1) * (a << i)
    return reduce(m, r, c)

def power(m, r, a, k):
    if pari:
        return number(f"Mod({poly(a)},{poly(2**m + r)})^{k}") if k else 1
    c = 1
    for bit in bin(k)[2:]:
        c = mul(m, r, c, c)
        c = mul(m, r, c, a) if bit == "1" else c
    return c

inverse = lambda m, r, a: a and power(m, r, a, 2**m - 2)

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]))
    print("gf2-elements 2 => 0 1 2 3")
    for _ in range(int(sys.argv[2])):
        m, r = rng.choice(IRREDUCIBLE)
        a, b = (rng.choice([0, 1, 2**m - 1, rng.randrange(2**m), rng.randrange(2**m)]) for _ in range(2))
        print(f"gf2 {m} {r} {a} {b} =>", a ^ b, a ^ b, a, mul(m, r, a, b), inverse(m, r, a),
              mul(m, r, a, inverse(m, r, b)), power(m, r, a, b), 0, 1, f"b{int(a == b)}")
        for n in 2**m - 1, 2**m, rng.randrange(4**m):
            print(f"gf2-of {m} {r} {n} =>", reduce(m, r, n), n if n < 2**m else "fail")
