"""One field element (writeup/design-space.md): fibre laws and distances of one-element maps.

Each map's fibre sizes follow the fixed points of a Frobenius coset, so the
distance tends to a rational constant as p grows.
"""
import random
from collections import Counter
from fractions import Fraction

from curves import distance, law, small_curves
from programs import icart, swu, swu_z


def convolve(A, B):
    out = Counter()
    for i, x in A.items():
        for j, y in B.items():
            out[i + j] += x * y
    return out


F = Fraction
TOTAL = {0: F(1, 4), 1: F(1, 2), 2: F(1, 4)}
ICART = {0: F(3, 8), 1: F(1, 3), 2: F(1, 4), 4: F(1, 24)}      # fixed points in S4
SWU = {0: F(5, 8), 2: F(1, 4), 4: F(1, 8)}                     # fixed points in D4

for E in small_curves([50087, 100103], random.Random(1), prime_order=False):
    p, N = E.p, E.N
    total = law(E.total, range(p))
    by_icart = law(lambda u: icart(E, u), range(p))
    Z = swu_z(E)
    simplified = law(lambda u: swu(E, Z, u), range(p))
    print(E.name, "tau =", E.tau)
    for name, counts, m, fibres in (
            ("total branch", total, 1, TOTAL),
            ("Icart", by_icart, 1, ICART),
            ("simplified SWU", simplified, 1, SWU),
            ("total branch or Icart, by a bit", total + by_icart, 2, convolve(TOTAL, ICART))):
        limit = sum(abs(k - m) * x for k, x in fibres.items()) / (2 * m)
        sizes = Counter(counts.values())
        sizes[0] = N - len(counts)
        assert all(abs(sizes[k] / N - fibres.get(k, 0)) < 4 / p**0.5 for k in range(9))
        found = distance(counts, N)
        assert abs(found - limit) < 4 / p**0.5
        print(f"  {name}: distance {found:.3f}, limit {limit} = {float(limit):.3f}")
