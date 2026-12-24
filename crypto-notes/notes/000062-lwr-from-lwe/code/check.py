"""The reduction from LWE to LWR on toy instances, and two of the paper's numbers."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, exp, gcd, log, log2


def dot(a, s):
    return sum(x * y for x, y in zip(a, s))


def rounded(x, q, p):
    """Rounds x from Z_q to the nearest value in Z_p."""
    return (p * x + q // 2) // q % p


def interval(q, p):
    """The q/p values that a rounding error takes."""
    last = q // 2 // p
    return range(last - q // p + 1, last + 1)


def new_row(a, b, w, z, q, p):
    """The reduction, on one LWE sample (a, b). Returns a row whose rounded label is w.

    The label w is drawn afresh for each sample. The vector z is shared by all.
    """
    c = (q // p * w - b) % q
    return tuple((x + c * y) % q for x, y in zip(a, z)) + (c,)


def new_secret(s, z, q):
    """The secret of the LWR instance. The reduction never computes it."""
    return s + ((1 - dot(z, s)) % q,)


def worked_example():
    q, p, a, s, z = 100, 10, (61, 18), (7, 12), (4, 5)
    b = (dot(a, s) + 4) % q
    row, secret = new_row(a, b, 8, z, q, p), new_secret(s, z, q)
    assert (b, row, secret) == (47, (93, 83, 33), (7, 12, 13))
    assert dot(row, secret) % q == 76 and rounded(76, q, p) == 8
    print(f"Section 2: the row becomes {row}, and the secret {secret}")
    pairs = list(product(range(q), interval(q, p)))
    wrong = sum(rounded(x + e, q, p) != rounded(x, q, p) for x, e in pairs)
    assert Fraction(wrong, len(pairs)) == Fraction(1, 4)
    print(f"Section 2: rounding the label is wrong for {wrong} of the {len(pairs)} "
          "pairs of an inner product and an error")


def every_toy_instance(q, p, n):
    """For each s and z, the reduction outputs every LWR sample exactly once."""
    vectors = list(product(range(q), repeat=n))
    for s, z in product(vectors, vectors):
        secret = new_secret(s, z, q)
        made = [(new_row(a, dot(a, s) + e, w, z, q, p), w)
                for a, e, w in product(vectors, interval(q, p), range(p))]
        wanted = [(row, rounded(dot(row, secret), q, p))
                  for row in product(range(q), repeat=n + 1)]
        assert sorted(made) == wanted
    for s in vectors:
        if any(gcd(x, q) == 1 for x in s):
            last = Counter(new_secret(s, z, q)[-1] for z in vectors)
            assert all(last[x] == q ** (n - 1) for x in range(q))
    print(f"Section 3: each secret gets exact LWR samples, for q = {q}, p = {p}, n = {n}")


def narrow_errors():
    q, p, n, m, eta, spare = 2**22, 2**8, 1024, 4096, 2, 34
    k, errors = q // p, interval(q, p)
    binomial = {i - eta: Fraction(comb(2 * eta, i), 4**eta) for i in range(2 * eta + 1)}
    corners = {x: Fraction(1, k) for x in errors}
    for shift in errors[eta:-eta]:
        for e, mass in binomial.items():
            corners[shift + e] -= mass / k
    assert min(corners.values()) >= 0 and sum(corners.values()) == Fraction(1, m)
    run_out = 1 - Fraction(sum(comb(m, j) * (m - 1) ** (m - j) for j in range(spare + 1)), m**m)
    loss = run_out + Fraction(2 * spare + 1, 2 ** (n - spare + 1))
    print(f"Section 6.1: {spare + 1} more unknowns add 2^{log2(loss):.2f} to the advantage")


def key_recovery():
    """Chernoff's bound for a sum of 977 products of two rounding errors."""
    errors, terms, deviation = interval(2**15, 2**12), 977, 1900
    values = [x * y for x, y in product(errors, errors)]
    mean = sum(values) / len(values)

    def tail(t):
        moment = sum(exp(t * (v - mean)) for v in values) / len(values)
        return exp(terms * log(moment) - abs(t) * deviation)

    one = sum(min(tail(sign * i / 1000) for i in range(100)) for sign in (1, -1))
    print(f"Section 7.3: one sum strays with probability at most 2^{log2(one):.2f}, "
          f"and Alice fails with at most 2^{log2(128 * one):.2f}")


if __name__ == "__main__":
    worked_example()
    every_toy_instance(8, 2, 2)
    every_toy_instance(6, 3, 2)
    narrow_errors()
    key_recovery()
