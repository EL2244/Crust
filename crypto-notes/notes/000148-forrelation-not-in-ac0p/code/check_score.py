"""Tests Sections 3 to 5 of the paper on small random polynomials, in exact arithmetic."""

import random
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod

passed = Counter()


def check(name, condition):
    assert condition, name
    passed[name] += 1


def subsets(items, most):
    return [frozenset(T) for k in range(most + 1) for T in combinations(sorted(items), k)]


def choose2(a):
    return a * (a - 1) // 2


class Polynomial:
    """A random polynomial of degree at most d in n bits, modulo p.

    A function is a dictionary from points to values, and a space is a list of functions that span it.
    """

    def __init__(self, n, d, p):
        self.n, self.d, self.p = n, d, p
        self.cube = list(product((0, 1), repeat=n))
        terms = {T: random.randrange(p) for T in subsets(range(n), d)}
        self.value = {x: sum(c for T, c in terms.items() if all(x[i] for i in T)) % p for x in self.cube}
        self.w = cache(lambda J, b, r: self.dim(self.multiples(J, b, r)))

    def multiples(self, J, b, r, containing=()):
        """The functions P a^T on the subcube of (J, b), for the sets T of size at most r."""
        points = [x for x in self.cube if all(x[i] == b[i] for i in range(self.n) if i not in J)]
        return [{x: self.value[x] * prod(x[i] - b[i] for i in T) % self.p for x in points}
                for T in subsets(J, r) if T.issuperset(containing)]

    def eliminate(self, space, points):
        """The rank of a space on the given points, and its subspace that vanishes on them."""
        rank = 0
        for x in points:
            pivot = next((f for f in space if f[x]), None)
            if pivot is not None:
                rank += 1
                inverse = pow(pivot[x], -1, self.p)
                space = [{y: (f[y] - f[x] * inverse * pivot[y]) % self.p for y in f}
                         for f in space if f is not pivot]
        return rank, space

    def dim(self, space):
        return self.eliminate(space, space[0])[0] if space else 0

    def vanishing(self, space, b, *variables):
        """The subspace that vanishes where all the given variables agree with b."""
        return self.eliminate(space, [x for x in self.cube if all(x[i] == b[i] for i in variables)])[1]

    def score(self, J, b, q):
        increments = sum((self.w(J, b, r) - self.w(J, b, r - 1)) * q**r for r in range(len(J) + 1))
        return increments / (1 + q) ** len(J)


def flip(b, i):
    return b[:i] + (1 - b[i],) + b[i + 1:]


def X(i, h):
    return lambda J, b, r: h(J - {i}, flip(b, i), r - 1) if i in J else 0


def Y(i, h):
    return lambda J, b, r: h(J, b, r) - h(J - {i}, b, r) if i in J else 0


def Z(i, h):
    return lambda J, b, r: Y(i, h)(J, b, r) - X(i, h)(J, b, r)


def one_bit(P):
    everything, b = frozenset(range(P.n)), P.cube[0]
    q = Fraction(random.randrange(50, 100), 100)
    accepted = [x for x in P.cube if P.value[x]]
    score = P.score(everything, b, q)
    check("Lemma 3.2", 0 <= score - Fraction(len(accepted), 2**P.n) <= P.d * (1 - q))
    for i in everything:
        s0, s1 = (P.score(everything - {i}, c, q) for c in (b, flip(b, i)))
        check("Lemma 3.3", 2 * score >= s0 + s1 + (1 - q) / (1 + q) * abs(s0 - s1))


def two_bits(P):
    J, b, r = frozenset(range(P.n)), random.choice(P.cube), random.randrange(P.n)
    W = P.multiples(J, b, r)
    Wi = [P.multiples(J, b, r, [i]) for i in range(P.n)]
    Mi = [P.vanishing(W, b, i) for i in range(P.n)]

    def overlap(A, B):
        return P.dim(A) + P.dim(B) - P.dim(A + B)

    for i, j in combinations(J, 2):
        sigma = overlap(Wi[i], Wi[j]) - P.dim(P.multiples(J, b, r, [i, j]))
        tau = P.dim(P.vanishing(W, b, i, j)) - P.dim(Mi[i] + Mi[j])
        kappa = overlap(Mi[i], Mi[j]) - P.dim(P.vanishing(Wi[i], b, j) + P.vanishing(Wi[j], b, i))
        check("Lemma 4.1", min(sigma, tau, kappa) >= 0
              and P.dim(Wi[i]) == X(i, P.w)(J, b, r)
              and P.dim(Mi[i]) == Y(i, P.w)(J, b, r)
              and overlap(Wi[i], Wi[j]) == X(i, X(j, P.w))(J, b, r) + sigma
              and overlap(Mi[i], Mi[j]) == Y(i, Y(j, P.w))(J, b, r) + tau
              and Z(i, Z(j, P.w))(J, b, r) == kappa - sigma - tau)

    u = r + P.d
    for U in (Wi, Mi):
        left = (sum(overlap(A, B) for A, B in combinations(U, 2))
                - (u - 1) * sum(map(P.dim, U)) + choose2(u) * P.dim(W))
        check("Lemma 4.2", left <= sum(choose2(u - len(T)) for T in subsets(J, r)))


def series(P, h):
    """2^n times the coefficients of alpha^a q^c in the generating function of h, for c up to n + 2."""
    result = defaultdict(int)
    for J, r in product(subsets(range(P.n), P.n), range(P.n + 3)):
        total, fixed = sum(h(J, b, r) for b in P.cube), P.n - len(J)
        for k in range(fixed + 1):
            for m in range(min(k, P.n + 2 - r) + 1):
                result[len(J) + k, r + m] += (-1) ** k * comb(fixed, k) * comb(k, m) * total
    return result


def second_derivatives(P):
    def pairs(U):
        return lambda *at: sum(U(i, U(j, P.w))(*at) for i, j in combinations(range(P.n), 2))

    def forced_overlap(U):
        return lambda J, b, r: (pairs(U)(J, b, r) - (r + P.d - 1) * sum(U(i, P.w)(J, b, r) for i in J)
                                + choose2(r + P.d) * P.w(J, b, r))

    w = series(P, P.w)
    for h, derivative in ((pairs(Z), lambda a, c: a),
                          (forced_overlap(X), lambda a, c: P.d + c),
                          (forced_overlap(Y), lambda a, c: P.d + c - a)):
        check("second derivatives in Section 5", series(P, h) == {k: choose2(derivative(*k)) * w[k] for k in w})


if __name__ == "__main__":
    random.seed(1)
    for _ in range(100):
        P = Polynomial(n=random.randint(2, 6), d=random.randint(1, 3), p=random.choice((2, 2, 3, 5)))
        one_bit(P)
        two_bits(P)
        if P.n <= 4:
            second_derivatives(P)
    for name, count in passed.items():
        print(f"{name}: {count} cases passed")
