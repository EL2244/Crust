"""The table at the head of writeup/design-space.md: products and distances on common curves."""
import random
from collections import Counter
from math import sqrt

from counted import Field
from curves import P384, distance, law, small_curves
from programs import (derive, fourth_root_shared, icart, sixth_root, swu, swu_z, total_twice, two_symbols)

rng = random.Random(0)
F = Field(P384)
for program in (derive, total_twice, fourth_root_shared, sixth_root, two_symbols):
    cost = F.cost(program, 5, 7)
    print(f"{program.__name__}: {F.counts['power']} powers, {F.counts['symbol']} symbols, {cost}")
for s, t in [(rng.randrange(F.p), rng.randrange(F.p)) for _ in range(100)] + [(0, 0), (0, 1), (3, 0)]:
    assert F.point(derive(F, s, t)) == P384.derive(s, t)
    assert F.point(total_twice(F, s, t)) == P384.add(P384.total(s), P384.total(t))


def added(E, f, g):
    f, g = [f(u) for u in range(E.p)], [g(u) for u in range(E.p)]
    return lambda u, v: E.add(f[u], g[v])


print("distance*sqrt(p): p, N, DERIVE, total branch twice, SWU twice, fourth root, sixth root, two symbols")
for E in small_curves([167, 191, 239, 263, 311, 359], rng):
    F, p, Z = Field(E), E.p, swu_z(E)
    s = lambda u: swu(E, Z, u)
    # Simplified SWU has the law of F+ on C+, but for a few inputs.
    plus = Counter(E.second(True, z, sign * r) for square, z, r in map(E.root, range(1, p)) if square for sign in (1, -1))
    plus.subtract(law(s, range(p)))
    assert sum(map(abs, plus.values())) <= 9
    maps = [E.derive, added(E, E.total, E.total), added(E, s, s), E.fourth_root,
            added(E, lambda t: icart(E, t), E.total), lambda m, s: F.point(two_symbols(F, m, s))]
    print(p, E.N, " ".join(f"{distance(law(f, range(p), range(p)), E.N) * sqrt(p):.2f}" for f in maps))
