"""The total branch alone and two copies added: writeup/proofs.md, section 2.6, and the orbits of
the order-3 map in writeup/design-space.md. Exhaustive on small curves of prime order."""
import random
from collections import Counter
from math import isqrt, log2, sqrt

from curves import P384, P521, character_sums, distance, law, small_curves


def signs(E, W):
    return E.chi(W), E.chi(1 - W), E.chi(E.g(E.X0 + E.ETA * W))


def small(E):
    p, N, tau = E.p, E.N, E.tau
    for W in range(2, p):
        alpha, beta, gamma = signs(E, W)
        assert signs(E, (1 - E.inv(W)) % p) == (-alpha * beta, alpha, -alpha * gamma)
    kappa = sum(E.chi(W * (1 - W) * E.g(E.X0 + E.ETA * W)) for W in range(p))
    m = law(E.total, range(p))
    assert 4 * len(m) == 3 * p - 1 - tau - kappa and max(m.values()) == 2
    collisions = sum(k * k for k in m.values())
    assert 2 * collisions == 3 * p + 1 + tau + kappa
    top = max(map(abs, character_sums(E, m)[1:]))
    assert top <= 2 * sqrt(p) + sqrt(2)
    twice = Counter()
    for P, j in m.items():
        for Q, k in m.items():
            twice[E.add(P, Q)] += j * k
    delta = distance(twice, N)
    bound = (2 * sqrt(p) + sqrt(2)) * sqrt(N * collisions - p * p) / (2 * p * p)
    assert len(twice) == N and delta <= bound
    sizes = Counter(m.values())
    print(f"{E.name:22} fibres 0/1/2: {1 - len(m) / N:.2f} {sizes[1] / N:.2f} {sizes[2] / N:.2f}"
          f"  max |sum|/sqrt p {top / sqrt(p):.2f}  twice: Delta*sqrt p {delta * sqrt(p):.2f}"
          f" (bound {bound * sqrt(p):.2f})")


rng = random.Random(16)
for E in small_curves([103, 131, 199, 251, 311, 379, 439, 499, 503, 599], rng, a=None):
    small(E)
for E in (P384, P521):
    p, r = E.p, isqrt(E.p) + 1
    collisions = (3 * p + 1 + E.tau + 4 * r) // 2
    top = (2 * r + 2) * (isqrt(E.N * collisions - p * p) + 1)
    print(E.name, f"two copies added: bound on the distance about 2^{log2(top) - log2(2 * p * p):.1f}")
