#!/usr/bin/env python3
"""Runs the product rule, merging and the majority example (Sections 4.1 and 5.2)
on tables with six coordinates. A table is a 64-bit integer, + is ^, and the
product is &."""
import itertools
import random

random.seed(3)
X = frozenset(range(1, 7))


def blind(window):
    """A basis of the tables blind to a window: the monomials in the other coordinates."""
    mask = sum(1 << (6 - i) for i in window)
    return [sum(1 << x for x in range(64) if x & m == m) for m in range(64) if not m & mask]


def dimension(tables):
    basis = []
    for f in tables:
        for e in basis:
            f = min(f, f ^ e)
        if f:
            basis.append(f)
    return len(basis)


def lies_in(f, code):
    return dimension(code + [f]) == dimension(code)


def draw(code):
    f = 0
    for e in code:
        f ^= e * random.getrandbits(1)
    return f


def check_product_rule():
    code = {frozenset(W): blind(W) for k in range(7) for W in itertools.combinations(X, k)}
    for V, W in itertools.product(code, code):
        assert {f & g for f in code[V] for g in code[W]} == set(code[V & W])


def check_merging():
    cuts = {1, 2, 3}, {3, 4, 5}, {5, 6, 1}
    cross_terms = [e for C, D in itertools.permutations(cuts, 2) for e in blind(D - C)]
    assert dimension(cross_terms) == 46      # the products at one cut span all 64
    for _ in range(200):
        P, Q = [draw(blind(X - C)) for C in cuts], [draw(blind(C)) for C in cuts]
        merged = (P[0] ^ P[1] ^ P[2]) & (Q[0] ^ Q[1] ^ Q[2])
        assert lies_in(merged ^ P[0] & Q[0] ^ P[1] & Q[1] ^ P[2] & Q[2], cross_terms)


def encode(a, b, m1, m2, m3, f1, f2, f3):
    return m3 ^ f1 & (m1 ^ a) ^ f2 & (m2 ^ b) ^ f3 & (m3 ^ m1 & m2)


def check_majority():
    for a, b in itertools.product((0, 1), repeat=2):     # right with probability 9/16
        assert sum(encode(a, b, *r) == a & b for r in itertools.product((0, 1), repeat=6)) == 36

    gamma, code = blind({2, 3, 4, 5}), blind({2, 3}) + blind({4, 5})
    def sample(a, b):
        return encode(a, b, *(draw(gamma) for _ in range(6)))
    a = sum(1 << x for x in range(64) if x >> 3 in (0, 2, 3, 5, 6))
    b = sum(1 << x for x in range(64) if x & 7 in (1, 2, 4, 5))
    samples = [sample(a, b) for _ in range(2001)]
    assert dimension(code) == dimension(code + samples) == 28 and not lies_in(a & b, code)
    assert sum(1 << x for x in range(64) if sum(T >> x & 1 for T in samples) > 1000) == a & b

    # The leak: (0, 0) and (0, x4) have the same product but different encodings.
    x4 = sum(1 << x for x in range(64) if x & 4)
    for name, b in ("(0, 0) ", 0), ("(0, x4)", x4):
        share = sum(lies_in(sample(0, b), gamma) for _ in range(4000)) / 4000
        print(f"  encodings of {name} that lie in Gamma: {share:.3f}")


if __name__ == "__main__":
    for check in check_product_rule, check_merging, check_majority:
        check()
        print(check.__name__, "passed")
