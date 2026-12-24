"""The examples and lemmas of the basic scheme and its reduction, at toy sizes, and their numbers for ShannonKEM-1."""

import random
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, exp, floor, log, log2, sqrt
from sets import agree, baseline, fmt, sets


def exchange():
    """The example with k = 4, and the formula for the noise bit on all vectors of weight 2."""
    b = lambda s: [int(c) for c in s]
    A = [b(r) for r in ('1011', '0110', '1100', '0101')]
    At = list(zip(*A))
    ip = lambda p, q: sum(i * j for i, j in zip(p, q)) % 2
    syn = lambda C, u, v: [(ui + ip(r, v)) % 2 for ui, r in zip(u, C)]
    u, v, x, w = map(b, ('0001', '0010', '1000', '0100'))
    y, a = syn(A, u, v), syn(At, x, w)
    assert (y, a) == (b('1101'), b('1110')) and ip(y, w) == ip(a, v) == A[1][2] == 1
    w = b('0001')
    a = syn(At, x, w)
    assert a == b('1101') and (ip(y, w), ip(a, v)) == (1, 0)
    S = [(e[:4], e[4:]) for e in product((0, 1), repeat=8) if sum(e) == 2]
    for (u, v), (x, w) in product(S, S):
        assert (ip(syn(A, u, v), w) + ip(syn(At, x, w), v)) % 2 == ip(u + v, w + x)


def six_columns():
    """Resampling two of six columns of 2 bits, for sigma = h_2 + h_5."""
    for V, free in (((2, 3), True), ((0, 1), False)):
        C = Counter()
        for H in product(range(4), repeat=6):
            for f in product(range(4), repeat=2):
                K = list(H)
                K[V[0]], K[V[1]] = f
                C[tuple(K), H[1] ^ H[4]] += 1
        assert len(set(C.values())) == 1 and len(C) == (4**6 if free else 4**7)
        assert not free or all(s == K[1] ^ K[4] for K, s in C)


def trial():
    """The exact distribution of a trial for k = 2, l_A = 0, c = 1 and one error, in column 0."""

    def elim(a, b):
        if a == 0 or b == 0 or a == b:
            return None
        z = min(x for x in range(8) if x not in (0, a, b, a ^ b))
        return {(a * (i & 1)) ^ (b * (i >> 1 & 1)) ^ (z * (i >> 2)): i for i in range(8)}

    EL = {(a, b): elim(a, b) for a in range(8) for b in range(8)}

    def outs(K, s):
        P = EL[K[0], K[1]] or range(8)
        return [tuple((P[x] & 3) ^ (R * (P[x] >> 2)) for x in (K[2], K[3], s)) for R in range(4)]

    PM = list(permutations(range(4)))
    for v in (0, 1):
        S = Counter()
        for H in product(range(8), repeat=4):
            for f in range(8):
                K = list(H)
                K[v] = f
                S[tuple(K), H[0]] += 1
        U = Counter()
        for (K, s), m in S.items():
            for p in PM:
                U[(K[p[0]], K[p[1]], K[p[2]], K[p[3]]), s] += m
        O = Counter()
        for (K, s), m in U.items():
            if v == 1 and not EL[K[0], K[1]]:
                continue
            for o in outs(K, s):
                O[o] += m
        want = (
            Counter(product(range(4), repeat=3))
            if v == 0
            else Counter((a, b, s) for a in range(4) for b in range(4) for s in (1, 2, a, b))
        )
        assert {o: Q(m, sum(O.values())) for o, m in O.items()} == {
            o: Q(m, sum(want.values())) for o, m in want.items()
        }


def recombining_rows():
    """The bound on the variance, for random events on 2 x 3 matrices."""
    for c in (1, 2):
        for dens in (0.02, 0.5):
            psi = {X: Q(random.random() < dens) for X in product(range(8), repeat=2)}
            psi[0, 0] = Q(1)
            mean = sum(psi.values()) / 64
            tot = 0
            for S in product(range(8), repeat=c):
                sp = [0]
                for x in S:
                    sp += [y ^ x for y in sp]
                tot += sum(
                    (sum(psi[X[0] ^ a, X[1] ^ b] for a in sp for b in sp) / len(sp) ** 2 - mean) ** 2 for X in psi
                )
            assert tot / 64 / 8**c <= mean / 2**c


def counting():
    """The counting lemma, for random parameters."""
    for _ in range(200):
        a, b = sorted((random.random() ** 2, random.random() ** 2))
        N = random.randint(1, 150)
        B = lambda p, j: comb(N, j) * p**j * (1 - p) ** (N - j)
        th = next(j for j in range(N + 1) if B(b * b, j) >= B(a * a, j))
        assert (
            sum(B(a * a, j) for j in range(th, N + 1)) + sum(B(b * b, j) for j in range(th))
            <= exp(-N * (b - a) ** 2 / 2) + 1e-12
        )


def solver():
    """The constants in the proof of the square-root bound."""
    for t in (1, 2, 248, 10**4):
        L = log(8 * t)
        assert L > 2
        for d in (0.5, 0.3, 1e-2, 1e-6):
            assert floor(4 * L / d**2) * (3 * d / 4) ** 2 / 2 >= L
    assert Q(2 * 4 * 64, 2**12) + Q(1, 4) + Q(1, 16) == Q(7, 16)


def real_size(s):
    t, l = s.ta, s.la + s.lb
    p = sum(comb(t, j) * comb(s.n - t, t - j) for j in range(1, t + 1, 2)) / comb(s.n, t)
    agree('percentage of wrong bits', [round(100 * p)])
    Phi = 8 * t * l * l * log(8 * t)
    agree(
        'lg of the three factors of Phi_0, and of Phi_0', [[fmt(log2(x)) for x in (l * l, 2 * t, 4 * log(8 * t), Phi)]]
    )
    assert s.k + t + 3 <= s.r <= s.n
    assert (
        sqrt(2.0 ** (s.lam - 14 - s.m)) + sqrt(Phi * 2.0 ** (s.lam - 172)) < 1
        and floor(baseline(s.n, s.r, t) - 172) == 74
    )


if __name__ == '__main__':
    random.seed(1)
    exchange()
    six_columns()
    trial()
    recombining_rows()
    counting()
    solver()
    real_size(sets()[0])
