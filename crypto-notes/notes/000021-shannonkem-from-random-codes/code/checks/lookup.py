"""The costs of the look-up circuit and of simulating queries and the attacker, in floating point."""

import re
from math import exp, floor, log, log2
from circuits import LE, LK
from sets import TRIES, agree, h, hd, read, sets, up, w

# A simulated query without its look-up. QA counts its gates and qubits in part (a) of the lemma, and QB its gates in
# part (b), in units of h. LA and LB are the layers, and TAUS is the further cost of a classical query.
QA, QB, LA, LB, TAUS = 6.3, 3.4, 824, 602, 4400


def Pall(s):
    """P, the number of sets of 512 rows."""
    return -(-(s.k + s.lb * s.L) // 512)


def Js(s):
    """J, the number of blocks in a row."""
    return -(-(s.k + s.la) // w)


def nc(s, P=None):
    """A bound on the number of blocks in the table."""
    return 512 * (P or Pall(s)) * Js(s)


def least_r(M):
    mu = M / 256
    assert M <= 2**16
    return next(r for r in range(floor(mu) + 1, 513) if r * log(r / mu) - r + mu >= 30)


def addonly(P, Pp):
    """M, r, h_+ and n_anc of the look-up circuit."""
    assert Pp <= 512
    M = -(-P * Pp // 8)
    r = least_r(M)
    return M, r, 143 * w * M + (16 * r + 20) * 2**16, 2.2 * w * M + (8 * r + 2) * 2**16


# The look-up circuits for the table of sums, for that table with 512 more rows, and for the matrix alone.
look = lambda s: addonly(Pall(s), Js(s))
extended = lambda s: addonly(Pall(s) + 1, Js(s))
short = lambda s: addonly(-(-s.k // 512), -(-s.k // w))


def setup(s, P):
    """The classical cost of preparing a look-up."""
    return 2.2 * h * nc(s, P) + 2**12 * sum(addonly(P, Js(s))[2:])


def counts():
    # The look-up circuit.
    pr = lambda a, b: 1.125 * a * b + a + b
    assert (
        pr(256, 8) + pr(256, 2) + 2 * pr(16, 16) + 5 * pr(4, 4) + 11 * pr(2, 2) + 3 * 21 < 4500
        and 128 + 16 + 2 * 8 + 4 * 4 + 3 * 12 < 300
        and 4500 + 300 + 2**11 + 2**9 < 2**13
    )
    c = 8
    assert (
        c * 3.125 + 2 * (64 - c) <= 146
        and c * 2.125 + 2 * (64 - c) <= 130
        and (17 * c + 17) * log2(1.104) - 21 * 31 < -600
        and (17 * c + 7, 17 * c + 17, 17 * c + 214, 17 * c + 317) == (143, 153, 350, 453)
    )
    assert (
        2.125 * 2**16 + 512 + 1300 < 2.2 * 2**16
        and 1.125 * 2**16 + 512 + 1300 < 1.2 * 2**16
        and max(44 + 23 + 5, 25 + 82 + 9) <= 120
        and 292 <= w
    )
    assert (
        19.2 * 2**16 + 2**14 + 2**15 <= 20 * 2**16
        and 130 <= 0.2 * w
        and 2**13 <= 0.4 * 2**16
        and 512 * log(2) - 256 >= 30
    )
    assert 1 + 2**40 * exp(-30) / (1 - 2**21 * exp(-30)) < 1.104 and 6 * 200 + 10 * 101 + 200 + 600 < 2**12
    # The simulation of a query.
    assert (
        floor(hd) == 194
        and 7 + 4 * 194 + 6 + 7 <= 4 * hd + 24 <= 194 + 630 == LA
        and 16 * 1100 + 20 * w < 0.3 * h
        and 7 + 3 * 194 + 6 + 7 == 602 == 194 + 408 == LB
        and 30 * 1100 + 17 * w < 0.4 * h
        and QB == 3.4
    )
    assert (
        150 + 20 <= 7 + 194
        and 3 * 194 + 17 == 150 + 449
        and 2 * 194 + 17 == 50 + 355
        and 350 <= 355 < 449 <= 453
        and 603 + 11 <= 4 * 194 + 13
        and 2 * (w - 29) + (w + 32) + w <= TAUS
    )
    assert (
        7 + 11 + 1 == 19
        and 19 + 5 + 4 + 1 < 50
        and 50 - 7 < 602 - 7 - 503
        and 2 * (2 * w + 12 + 4 * 31 + 4 * 30 + 2) < 2**15
        and 2 * 1086 + 2 * w <= 4352
        and 1 + 408 / 194 < 3.11
        and 408 < 2**9
    )
    # The simulation of the attacker.
    assert (
        (1086 + w) * 512 + 400 < 2**20.1
        and 2**19 + 2**20.1 + 2**11 < 4.2 * 2**19
        and 2**23 + 2**12 * (194 + 2**14) + 2**26 < 2**10 * h
        and 3 * (320 + 48) + 800 < 2**11
    )
    assert (
        2**23 + 2**12 * (194 + 2**15) + 2**26 + 2**14 < 2**11 * h
        and 350 + 30 + 18 == 320 + 48 + 30
        and (2 * w + 512) * 398 + 2**20.1 < 2**23
    )
    # The classical costs of a simulated game.
    assert (
        3 * h + 2**14 + 2**16 < 3.6 * h
        and TAUS + 5 * 2201 + 10 * 2200 + 8 * w + 2**13 < 2**16
        and 51 * 19 >= 960
        and 51 * 67 + 6 * 980 + 19 * 300 + 1000 < 2**14
    )


cols = lambda s: (2 * s.k + s.lb * s.L) * (2 * (s.k + s.la) + 200)


def query(s):
    return (
        s.lb * (s.tb + 1) * (2 * (s.k + s.la) + 200)
        + s.lb * s.tb * 2**14
        + (s.kappa + s.lb * s.tb // 17 + s.lb + s.R + 9) * (h + 2**14)
        + 2 ** LE[s.i]
        + 64 * s.ct
        + 16 * s.pk
        + 2**24
    )


D0 = tuple(float(up(log2(query(s) / 0.95))) for s in sets())  # lg d_0


def prepare(s):
    return (
        2 ** LK[s.i]
        + 2 ** LE[s.i]
        + (h + 2**12) * nc(s)
        + 3 * (s.lb * s.L + s.la + s.lb) * (s.tb + 4) * (s.k + s.la)
        + 2**13 * h
        + 64 * s.k**2
        + cols(s)
        + 2**38
        + 2 ** D0[s.i]
        + setup(s, Pall(s) + 1)
        + 2**30
    )


B0 = tuple(float(up(log2(prepare(s)))) for s in sets())  # lg B_0


def check(s):
    k, t, la, lb, m, L, i = s.k, s.tb, s.la, s.lb, s.m, s.L, s.i
    n = nc(s)
    assert (
        QB * h + extended(s)[2] < 2**46
        and 512 * (Pall(s) + 1) <= 2**20
        and short(s)[2] <= extended(s)[2]
        and short(s)[3] <= extended(s)[3]
    )
    assert (
        2**12 <= lb * L
        and lb * L // 8 <= 2**12
        and s.R <= 2**8 == L
        and lb * t // 17 + 3 <= 2**12
        and 24 <= Js(s)
        and 2 * 2**12 + 2**8 == 8448
    )  # further blocks
    assert (
        (m + 208) - (w - m) == 2 * m - 880 <= -352
        and 256 + w - m == 1344 - m <= 1247 == 160 + w - 1
        and 320 + 1344 - m <= 2 * w
        and 40 + 80 <= 136
    )  # the change of the tags
    assert 2 * 1086 + 3 * w + 2 * w + 10 * m + 512 + 4 * 512 + 200 < 17 * w
    assert (
        query(s) <= 0.95 * 2 ** D0[i]
        and 0.05 * 2 ** D0[i] - 32 * s.ct > 2**27 > 2**26 + 2**25 + 4 * 3.6 * h
        and prepare(s) <= 2 ** B0[i]
        and s.ta <= t
        and t * 2**19 * (67 + 6 * 38 + 100) < 2**38
        and 2 * k < 2**19
    )
    assert (
        lb * L // 8 * (h + 2**14) <= 2**13 * h
        and 21 * la * lb + 2**19 + 2**16 < 2**24
        and cols(s) / 2 + 2**12 * (n + 2**20) + 16 * s.pk <= 0.01 * 2**46
        and TRIES * -(-la * s.ta // 17) + 2 <= 2**20
    )
    # The test program has built and passed the circuit for this set.
    x = re.search(r"\n%s: P = (\d+), P' = (\d+), M = (\d+), r = (\d+).*?\n  (passed|FAILED|exc)" % s.name, OUT, re.S)
    assert x.groups() == tuple(map(str, (Pall(s), Js(s)) + look(s)[:2])) + ('passed',)


if __name__ == '__main__':
    OUT = read('lookup/circuit.out')
    assert 'FAILED' not in OUT and OUT.count('fault detected') == 6
    S = sets()
    lg = lambda x: up(log2(x), 2)
    counts()
    for s in S:
        check(s)
    agree("look-up: P, P', M, r, lg h_+, lg n_anc", [(Pall(s), Js(s), *look(s)[:2], *map(lg, look(s)[2:])) for s in S])
    agree('lg h_+ with more rows, for the matrix alone', [(lg(extended(s)[2]), lg(short(s)[2])) for s in S])
    agree('lg of d_0, B_0', zip(D0, B0))
