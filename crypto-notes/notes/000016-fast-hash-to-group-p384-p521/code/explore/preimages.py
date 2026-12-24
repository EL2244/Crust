"""Preimage and collision counts of the fourth-root map (writeup/proofs.md, section 3).

The law of the map is computed for every point as a cyclic convolution of the fibre
sizes of its two halves; over the smallest fields it is compared with a run over all
inputs. The larger fields are above the range where the bounds are empty, and include
the curves on which branch points meet.
"""
import random
from collections import Counter
from decimal import ROUND_CEILING, Decimal, getcontext
from math import sqrt

from curves import P256, P384, P521, Curve, is_prime, law


def convolve(a, b):
    """Cyclic convolution of two lists of small counts, by one product of integers."""
    n = len(a)
    pack = lambda v: int.from_bytes(b"".join(c.to_bytes(4, "little") for c in v), "little")
    raw = (pack(a) * pack(b)).to_bytes(8 * n, "little")
    c = [int.from_bytes(raw[4 * i:4 * i + 4], "little") for i in range(2 * n)]
    return [c[i] + c[i + n] for i in range(n)]


def counts(E, log):
    """Per branch: preimages with v != 0 of every point, and the collision count of F."""
    p, N = E.p, E.N
    a, b = {e: [0] * N for e in (True, False)}, {e: [0] * N for e in (True, False)}
    for u in range(1, (p + 1) // 2):                   # one of each pair +-u
        square, y = E.sqrt(E.g(E.X0 + E.ETA * u * u))
        a[square][log[E.first(square, u, y)]] += 1
        a[square][log[E.first(square, u, -y)]] += 1
    zero, P0 = [0] * N, log[E.total(0)]
    for s in range(1, p):
        square, z, r = E.root(s)
        k = log[E.second(square, z, r)]
        b[square][k] += 1
        b[square][-k % N] += 1
        if square:                                     # u = 0, y = z/v of either sign
            zero[(k + P0) % N] += 1
            zero[(k - P0) % N] += 1
    n = {e: convolve(a[e], b[e]) for e in a}
    n[True] = [i + j for i, j in zip(n[True], zero)]
    assert max(b[True]) <= 4 and max(b[False]) <= 8 and sum(n[True]) + sum(n[False]) == p * (p - 1)
    return n, {e: sum(c * c for c in b[e]) for e in b}


def from_invariants(p, B, K):
    a, b = K * B * B % p, -4 * K * B**3 % p
    if a * b % p and (K + 108) % p and all((x**3 + a * x + b) % p for x in range(p)):
        return Curve(p, a, b)


def ramified_pairs(E):
    """Pairs of ramified points of F- with one image that the involution z -> 1/z does not relate."""
    p, sign = E.p, 1 if E.p % 8 == 7 else -1
    points = []
    for z in range(1, p):
        t, l = sign * z, 1 + z * z
        if (16 * t * t - 4 * t * l + l * l) % p == 0 or (t + 1) % p == 0:
            square, r = E.sqrt(z * E.inv(E.q(-z * z)))
            if square:
                points += [(z, E.second(False, z, r)), (z, E.second(False, z, -r))]
    return sum(P == Q and z != y and z * y % p != 1 for z, P in points for y, Q in points)


def involution_fixes_image(E, s):
    """F-(1/z, -+w/z^7) = F-(z, w), with the upper sign for p = 7 mod 8."""
    square, z, r = E.root(s)
    if square:
        return True
    i = E.inv(z)
    w = E.q(s) * r * i**7 * (-1 if E.p % 8 == 7 else 1)
    return E.second(False, i, w * E.inv(E.q(-i * i))) == E.second(False, z, r)


def examine(E, label, exhaustive=False):
    log = E.logs()
    if log is None:
        return False
    p, r = E.p, sqrt(E.p)
    n, c = counts(E, log)
    total = [i + j for i, j in zip(n[True], n[False])]
    if exhaustive:
        branch = lambda u: E.chi(E.g(E.X0 + E.ETA * u * u)) == 1
        direct = law(lambda u, v: (branch(u), E.fourth_root(u, v)), range(p), range(1, p))
        assert all(direct[e, P] == n[e][k] for P, k in log.items() for e in n)
        assert all(involution_fixes_image(E, s) for s in range(1, p))
    at_zero = max(Counter(E.fourth_root(u, 0) for u in range(p)).values())
    assert at_zero <= 66
    assert all(-15 * r - 10 <= v - (p + 1) / 2 <= 15 * r + 4 for v in n[True])
    assert all(-19 * r - 2 <= v - (p + 1) / 2 <= 19 * r for v in n[False])
    sign = E.chi(E.B)
    G = lambda d: E.B * (16 * (d + 1) ** 3 + E.K * d * d)
    t = sum(E.chi(-G(u**4 - u * u)) for u in range(p)) - sign
    assert c[True] == 3 * p + t - (9 if sign < 0 else 11 if p % 8 == 7 else 3) and abs(t) <= 10 * r
    pairs = ramified_pairs(E)
    assert c[False] <= 3 * p + 106 * r + 15 and pairs <= 16
    worst = lambda v, mean: max(abs(i - mean) for i in v) / r
    print(f"{p:6} {p % 16:3} {sign:3} {label:9}"
          f" {worst(n[True], (p + 1) / 2):6.2f} {worst(n[False], (p + 1) / 2):6.2f} {worst(total, p):6.2f}"
          f" {(total[0] - p) / r:6.2f} {(c[True] - 3 * p) / r:6.2f} {(c[False] - 3 * p) / r:6.2f} {at_zero:4} {pairs:5}")
    return True


def random_curve(p, B, rng, **how):
    while True:
        E = from_invariants(p, B, rng.randrange(1, p))
        if E and examine(E, "random", **how):
            return


def primes_from(start, condition):
    return (p for p in range(start, 2 * start) if p % 4 == 3 and is_prime(p) and condition(p))


print("Columns, in units of sqrt(p): largest |n+ - (p+1)/2|, |n- - (p+1)/2|, |n - p|; n(O) - p;")
print("c+ - 3p; c- - 3p. Then the largest number of preimages with v = 0 and the ramified pairs of F-.")
print("     p /16 chi(B) curve       n+     n-      n   n(O)     c+     c-  v=0 pairs")
rng = random.Random(16)
for p in (103, 107, 127, 131):
    for B in (1, -1):
        random_curve(p, B, rng, exhaustive=True)
for residue in (3, 7, 11, 15):
    p = next(primes_from(12000, lambda p: p % 16 == residue))
    for B in (1, -1):
        random_curve(p, B, rng)
random_curve(next(primes_from(100000, lambda p: True)), 1, rng)


def special(label, values, condition):
    """Both twists, over the first primes that meet the condition, until four curves are found."""
    found = 0
    for p in primes_from(12000, condition):
        for K in values(p):
            for B in (1, -1):
                E = from_invariants(p, B, K)
                found += bool(E and examine(E, label))
        if found >= 4:
            return


for residue in (1, 2):
    special("K=-144", lambda p: [-144], lambda p: p % 3 == residue)
for residue in (7, 19):
    special("K^2=-432", lambda p: [K for K in range(p // 2) if (K * K + 432) % p == 0], lambda p: p % 24 == residue)
special("K=20", lambda p: [20], lambda p: True)            # xi(2) = 4, the value at mu = infinity

getcontext().prec = 400
log2 = lambda v: f"2^{(v.ln() / Decimal(2).ln()).quantize(Decimal('0.01'), ROUND_CEILING)}"
print("Bounds on the standard curves, exponents rounded up")
for E in (P256, P384, P521):
    p, N = Decimal(E.p), Decimal(E.N)
    r = p.sqrt()
    for label, cp, cm in (("c+ <= 4(p-1), c- <= 8(p-1)", 4 * (p - 1), 8 * (p - 1)),
                          ("c+ sharp,     c- sharp    ", 3 * p + 10 * r - 3, 3 * p + 106 * r + 15)):
        delta = ((r + 2) * (N * cp - (p - 1) ** 2).sqrt()
                 + r * (N * cm - (p - 1) ** 2).sqrt()) / (2 * p * p) + (2 * p - 1) / (p * p)
        print(E.name, "distance,", label, log2(delta), f"= {delta * r:.3f}/sqrt(p)")
    low, high = p - 34 * r - 11, p + 34 * r + 71
    print(E.name, "relative probability 1 +-", log2(max(1 - low * N / p**2, high * N / p**2 - 1)) + ",",
          "success 1/2 +-", log2((17 * r + 5) / (p - 1)) + ",", "inverse off by", log2(66 / (low + 66)))
least = next(p for p in range(11, 2000) if p - 11 > 0 and (p - 11) ** 2 > 34**2 * p)
print("p - 34 sqrt(p) - 11 > 0 from p =", least)
