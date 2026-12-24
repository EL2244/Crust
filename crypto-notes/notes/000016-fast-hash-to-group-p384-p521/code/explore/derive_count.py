"""The counts for DERIVE of writeup/proofs.md, sections 1.2 to 1.8.

Exhaustive over all pairs of field elements on small curves (any a, odd order, both classes of p
mod 8), then the numbers for P-384 and P-521.
"""
import random
from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil, isqrt, log2

from curves import P384, P521, distance, small_curves


def sources(E, P):
    W1 = (P[0] - E.X0) * E.inv(E.ETA) % E.p
    return W1, E.inv(1 - W1)


def predicted(E, P, bad):
    """Theorem 1.4."""
    p, y = E.p, P[1]
    W1, W2 = sources(E, P)
    n1 = bad if E.chi(W1) == 1 else (p + E.chi(y)) // 2
    if W1 == 0 and E.chi(y) == 1:
        n1 += bad
    if E.chi(W2) == 1:
        return n1 + bad
    s = E.sqrt(W2)[1]
    s = s if E.odd(s) else p - s
    return n1 + (p + E.chi(y * W2 * s)) // 2


def attempt(E, P, c, z):
    """TRY of the specification (p = 7 mod 8)."""
    p, y = E.p, P[1]
    W = sources(E, P)[c]
    square, r = E.sqrt(W)
    if square and W:
        keep = E.chi(y * r) == 1 if c else E.odd(r) == (E.chi(y) == -1)
        return None if E.good(z) else (z, r if keep else p - r)
    s = r if E.odd(r) == c else p - r
    y0 = y * W * s if c else y
    return (s, z) if E.odd(z) == (E.chi(y0) == -1) else None


def small(E):
    p, N, tau = E.p, E.N, E.tau
    value = {(s, t): E.derive(s, t) for s in range(p) for t in range(p)}
    fibre = defaultdict(set)
    for st, P in value.items():
        fibre[P].add(st)
    bad = sum(not E.good(s) for s in range(p))
    assert 2 * bad == p - 1 + 2 * tau and None not in fibre
    finite = E.points()[1:]
    assert all(len(fibre[P]) == predicted(E, P, bad) for P in finite)
    P0 = E.derive(0, 0)
    assert P0 == (E.X0, E.sqrt(E.ETA**3)[1])
    assert 2 * len(fibre[P0]) == 3 * p - 1 + 4 * tau and len(fibre[E.neg(P0)]) == p - 1 + tau

    kappa = sum(E.chi(W * (1 - W) * E.g(E.X0 + E.ETA * W)) for W in range(p))
    assert kappa * kappa <= 16 * p
    size = Counter(tuple(map(E.chi, sources(E, P))) for P in finite)
    assert 4 * size[1, 1] == p - 3 + tau + kappa and 4 * size[-1, -1] == p + 1 - 3 * tau + kappa
    assert 4 * size[1, -1] == 4 * size[-1, 1] == p - 3 - tau - kappa

    delta = distance(Counter(value.values()), N)
    assert delta < ((2 * tau + 3) / (4 * p) if tau > 0 else -tau / (2 * p) + 8 / p)
    excess = (delta - abs(tau) / (4 * p)) * p
    assert p < 31 or abs(excess) < (4 if tau > 0 else 6)

    images = []
    for d0, d1 in ((0, 1), (1, 0), (1, 1), (2, 1)):
        for h in range(p):
            h0, h1 = (h, 0) if d1 else (0, h)
            line = [(h0 + d0 * j, h1 + d1 * j) for j in range(p)]
            hits = Counter(value[(u + v) % p, (u + 2 * v) % p] for u, v in line)
            assert all(k <= 2 + (P == P0) for P, k in hits.items())
            images.append(len(hits) / N)
    for c in range(p):
        if E.good(c):
            assert len({value[c, t][0] for t in range(p)}) == 1
        assert len({value[s, c] for s in range(p) if not E.good(s)}) <= 1
        assert c == 0 or all(value[s, p - c] == E.neg(value[s, c]) for s in range(p))

    if p % 8 == 7:
        for P in finite:
            found = [st for c in (0, 1) for z in range(p) if (st := attempt(E, P, c, z))]
            missed = {(s, 0) for s in range(p) if not E.good(s)} if P == P0 else set()
            assert len(found) == len(set(found)) and set(found) == fibre[P] - missed
    print(f"{E.name:24} tau {tau:4} kappa {kappa:4}  p*(Delta - |tau|/4p) {excess:5.2f}"
          f"  mean image of a line {sum(images) / len(images):.2f}")


def bits(x):
    """log2 of a fraction, rounded up to two places."""
    return ceil(100 * (log2(x.numerator) - log2(x.denominator))) / 100


def real(E):
    p, N, tau = E.p, E.N, E.tau
    theta = Fraction((tau - 1) ** 2, N)
    d, k = (1 << p.bit_length()) - p, p.bit_length()
    print(E.name, f"log2 tau {log2(tau):.2f}  theta {float(theta):.3f}")
    print(f"  distance, from the count alone   2^{bits(Fraction(2 * tau + 3, 4 * p)):.2f}")
    print(f"  distance, with the class sizes   2^{bits(Fraction(tau + 16, 4 * p)):.2f}")
    print(f"  tau/(4 sqrt p)                   {tau / isqrt(16 * p):.3f}")
    print(f"  relative probability, 1 +-       2^{bits((tau + theta) * N / p**2):.2f}")
    print(f"  reading bytes, both halves       about 2^{log2(2 * d) - k:.0f}")


rng = random.Random(16)
primes = [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151]
for E in small_curves(primes, rng, a=None, per_prime=2, prime_order=False):
    small(E)
for E in small_curves([103, 127, 151, 167, 191, 199], rng):
    small(E)
for E in (P384, P521):
    real(E)
