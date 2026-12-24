"""Quantum attackers on one key and 2^20 ciphertexts: the costs of runs and the two bounds, in floating point.

As in longer.py, a first program has chosen the parameters, and this script runs a second one on its choices.
"""

from math import floor, lgamma, log, log2, sqrt
from forward import DQ
from longer import CELLS, ZHAT, evaluations
from lookup import B0, D0, Js, Pall
from rewind import FP, K0
from sets import agree, baseline, down, fmt, h, lgC, quantum_baseline, sets, up, w

MARGINS = {'f': (17, 34, 62), 'R': (27, 44, 73)}  # f: general attackers (forward, with labels); R: one circuit
SHORT = 140032  # the length of both codes for ShannonKEM-1
CM = 396  # the greatest number of additional parity checks that a run uses
D1 = 39, 41, 42  # lg of the charge for a further key; the two programs take it as an input, but there is only one key
WORST = 0.99  # bound on the ratio of the sum and the claim
p = lambda x: 2.0**-x


def constants():
    # The wider ranges.
    assert (
        (385 - 40) / 2 < 173
        and 1e-4 * p(345) > p(450)
        and 15 / 32 - 0.2501 - p(100) > 0.2186
        and 391 - 450 < -49
        and 391 + 41 - 600 < -160
        and 1344 - 144 == 113 + w - 1
        and 512 - 113 == 399
    )
    assert (
        1 + 2 * (4 * 406 + 3 * 29 + 5) + 2 * (28 + 406 + 58) + 2 * (406 + w) + 3 * w + 2 * 58 == 10785
        and 10785 + 4 * CM < 13000
        and log2(36 * 2**11) - 620 / log(2) < -600
    )
    assert (
        15000 + 2 * (CM + 261) + 204 * CM // 11 + 600 < 26000
        and 406 * 60 + 36 * 2**11 + 32 * 170 + 0.4 * h + 10 * w < 2**18
        and 460 - 17.2 < 443
        and 2**11 + 3 * (443 - 320) + 600 < 3 * 2**10
        and 600 + 47 + 20 < 2**10
    )
    assert (
        2**21 + 2**23 + 2**13 * (194 + 26000) + 2**26 + 2**14 < 2**11 * h
        and (3 * w + 512) * 491 + 2**20.1 + 2608 * 900 < 2**23
        and all(-(-170 // c) * -(-c // 6) < w for c in range(44, CM + 1))
    )
    # The costs of runs.
    assert (
        7 + 194 + 6 + 388 + 194 + 7 == 796
        and 150 + 20 <= 201
        and 207 + 388 + 3 + 1 == 150 + 449
        and 50 - 7 < 796 - 7 - 603
        and 2 * 1086 + 5 * w + 10 * 264 + 512 + 640 + 2048 + 200 < 17 * w
        and 1 + 602 / 194 < 4.11
        and 602 < 2**10
    )
    assert (
        6 * 1100 + 3 * 384 + 2 < 0.1 * h
        and 12 * 1100 + 2000 + 19 * w + 2000 + 3 * 384 + 2 < 0.4 * h
        and 2300 + 10785 + 276 + w == 14449
        and 2300 + 10785 + 522 + 600 == 14207
        and 14207 + 6 * CM + 204 * CM // 11 < 24000
    )
    assert (
        124300 + 24000 < h - 194
        and (1664 - 144 + w) * 298 + 400 < 2**20.1
        and 2 * 1520 + 3 * w + 2**10 < 2**14
        and 3.6 * h + 5 * 2201 + 10 * 2200 < 3.9 * h
        and 2 * (1086 + w) + 2**10 < 0.3 * h
    )
    assert (
        2**23 + 2**12 * (194 + 2**14) + 2**26 + 2**12 < 2**10 * h
        and 2 * 2**23 + 2**8 * 8 * 2**13 + 2**24 < 2**26
        and 5.6 * 2**11 + 2**14 + 2**10 < 2**15
        and 1.001 * (1 + 24000 / 194) < 2**7
    )
    # The conditions for (Costs).
    assert (
        (2**12 + 1) * 2**23 / 2**41.5 < 1 / 64
        and 3.11 * 2**40 > 2**41.5
        and 4.2 * 6.6 < 27.8
        and (2.1 * 2**15 + 2**12 + 1) * 2**21 / 2**40.5 < 0.1
        and 0.98 * (1 + p(9)) < 1
        and 2 * (6.22 + p(30)) < 12.45
        and 1 + 194 * p(41) < 1.001
    )
    # Runs with labels.
    assert 195 * 2**12 + 578 * 2**11 + 2 * 576 < 2**21 and all(
        2**21 + 2**23 + 2**12 * (194 + 2 ** (14 + i)) + 2**26 + 2**12 < 2 ** (10 + i) * h for i in (0, 1)
    )
    y8 = 18 * 1100 + 37000
    assert (
        26000 + 8 * w + 3 * 576 < 37000
        and y8 < 0.4 * h
        and y8 + 12 * 1100 + 4000 + 19 * w + 3 * 384 + 2 < 0.7 * h
        and 406 * 60 + 36 * 2**11 + 32 * 170 + 0.7 * h + 20 * w < 2**18
        and 194 + 124300 + 24100 < h
        and 1.001 * (1 + 24100 / 194) < 2**7
    )
    assert (
        1 + 504 / 194 < 3.6
        and 2 * (7.2 + p(30)) < 14.41
        and 698 < 2**10
        and 3 + 9 + 11 + 1 <= 24
        and all(
            7 + 24 + 194 + 24 + 6 + 194 * (1 + u) + 24 + 194 + 24 + 7 == 698 + 194 * u
            and 7 + 24 + 194 + 24 + 6 + 194 * (1 + u) + 3 == 452 + 194 * u
            and 94 + 126 * u <= 225
            and 350 <= 453 + 194 * u - 74 - 126 * u <= 453
            and 74 + 126 * u + 453 + 67 <= 698 + 194 * u - 7
            for u in (0, 1)
        )
    )
    assert (
        2 * (1086 + w) + 2**10 < 0.1 * h
        and 5.2 * 6.6 < 34.4
        and (2.6 * 2**15 + 2**12 + 1) * 2**21 / 2**40.5 < 0.13
        and 2**26 + 2**25 + 4 * 5 * h + 2 * (h + 2**14) < 2**27
        and 264 + 208 == 472
    )


def check(s):
    t, lb, kp, rows = s.tb, s.lb, s.k + s.la, 512 * (Pall(s) + 1)
    s.d, s.d0, s.B0 = 2 ** DQ[s.i], 2 ** D0[s.i], 2 ** B0[s.i]
    # The classical work of a run.
    assert (
        s.m >= 144
        and 2**27 * 2**20
        + 2**10 * 2**37
        + 4 * CM * w * Js(s) * rows
        + 3 * 256 * lb * (t + 4) * (kp + CM)
        + 2**40
        + 3 * s.B0
        < 2**50
        and s.d0 <= 4.2 * s.d
        and s.beta + (60 - s.lam) / 2 >= 41.5
        and s.eta - 2 * s.beta <= -9
    )
    # Few positions of a key are full.
    mu5 = s.k * 2 ** lgC(s.la, 5) * (s.ta / s.n) ** 5
    assert 49 * log2(2 * mu5) - lgamma(50) / log(2) < -288 and 48 * s.ta <= 0.1 * s.n


def codes(s):
    """(n, r, t) for key steps and for slot steps."""
    return [(n if s.i else SHORT, r, t) for n, r, t, _ in CELLS[s.i]]


def products(s, kind):
    return [floor(10 * quantum_baseline(*x)) / 10 - MARGINS[kind][s.i] for x in codes(s)]


def hats(s):
    """lg of F^, Z^ and Y^, for forward runs and for rewinding runs."""
    y1, y2, y3 = (
        2.0**s.lam / h,
        max(4.0**s.beta / h**2, 2.0**s.eta / 194 / h),
        max(2 ** (s.beta + (s.lam - 60) / 2), 2.0 ** (s.eta - 40)) / h,
    )
    u = lambda x: float(up(log2(x)))
    k0 = int(K0[s.i] * s.kappa)
    k1, k2 = s.kappa - k0 - 1, s.kappa - 9 * s.kappa // 16 - 1
    y = 4.012 * (y2 + (k1 + 1) * y3) / k1**2
    assert (
        1.003 * (sqrt(y1 / k0 + 4 * y2 / k1**2) + sqrt(2.001 * y3 / k0) + 2 * sqrt(y3) / k1) ** 2 <= 2 ** FP[s.i]
        and 4 * y1 + 64 * y2 + 65 * y3 <= 2**270
        and y3 / 2**20 <= y1
    )
    z = ZHAT[s.i] + (u(1.003 * (1.274 * (y2 + y3) + 2 * k2 * y3) / 0.6 / k2**2),), (
        FP[s.i],
        u(2.001 * 2 ** FP[s.i] + 2 * y),
        u(1.274 * y),
    )
    assert (
        all(2 ** a[1] + 2 ** a[2] <= 2.0 ** (s.m - 8) for a in z)
        and 12 - s.lam <= min(40 - s.eta, 31 - s.beta - s.lam / 2) - 6
        and 2**-6 < 0.02
    )
    return z


def cell(s, kind):
    """Checks the small terms, and returns a line of cells.in."""
    U, J, J1 = 0, 20, 20  # lg of the numbers of keys, targets and test queries
    c, X, back = codes(s), products(s, kind), kind == 'R'
    p = lambda x: 2.0**x
    JA = J if back else U
    g0 = p(60) / p(s.lam)
    y1 = 2 * p(s.lam) / h
    assert (
        min(X) - 23 + 60 - s.lam >= 81
        and all(baseline(*x) - quantum_baseline(*x) > 2 for x in c)
        and all(lgC(x[0], x[2]) - x[1] < -300 for x in c)
        and c[0][2] == s.ta
        and c[1][2] == s.tb + 1
    )
    assert (
        p(J) * (y1 * p(-256 - s.m) + (p(65 - 256 - s.m) + p(-352)) / g0) <= p(-70)
        and p(JA + 270 - 385) <= p(-60)
        and U - 382 <= -280
        and s.eps == {144: 190, 208: 253, 264: 318}[s.m]
    )
    assert p(U + 270 - 385) + (p(64 - 256 - s.m) + p(2 * U - 382)) / g0 <= p(-80) and 2 * (p(-s.eps) + p(-280)) <= p(
        -188
    )
    assert y1 * p(64 - 255 - s.m) + p(270 - 351) + p(JA + 270 - 384) + (p(2 * U - 319) + p(JA + U - 381)) / g0 <= p(-40)
    return '%s %s %d %d %d %d %d %d %d %g %d %g %g %g %g %d %d %d %d %d %d %s\n' % (
        s.name,
        kind,
        s.k,
        s.ta,
        s.tb,
        s.la,
        s.lb,
        s.m,
        s.lam,
        s.beta,
        s.eta,
        s.failbar,
        *hats(s)[back],
        log2(s.d),
        D1[s.i],
        U,
        J,
        J1,
        JA,
        ' '.join('%d %d %.1f' % (x[0], x[1], y) for x, y in zip(c, X)),
    )


if __name__ == '__main__':
    S = sets()
    constants()
    for s in S:
        check(s)
    T, U = evaluations('many', ''.join(cell(s, kind) for s in S for kind in 'fR'))
    for j, x in enumerate(T):
        I = [l.split()[1:4] for l in x if l[0] == 'I']
        r = [float(l[2:]) for l in x if l[0] == 'R']
        u = [y for y in U if y[1] == str(j)]
        assert (
            max(r) <= WORST
            and [y[2:5] for y in u] == I
            and all(y[0] == 'PASS' and abs(float(y[5]) - a) < 0.004 and float(y[5]) <= WORST for y, a in zip(u, r))
        )
    agree('many: baselines', [[down(quantum_baseline(*x), 1) for x in codes(s)] for s in S])
    for back, (kind, name) in enumerate((('f', 'general'), ('R', 'one circuit'))):
        agree(
            'many, %s: lg Xi_A, lg Xi_B, margin' % name, [(*map(fmt, products(s, kind)), MARGINS[kind][s.i]) for s in S]
        )
        agree('many, %s: lg of F^, Z^, Y^' % name, [hats(s)[back] for s in S])
