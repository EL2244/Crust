"""The numerical conditions of the classical theorem, its assumed costs and their margins.

The arithmetic is exact unless a line says "float". Assumed costs are held in tenths of a bit.
"""

from fractions import Fraction as F
from math import comb, exp, floor, isqrt, log2
from circuits import C1, C2, LE
from sets import TRIES, agree, baseline, down, fields, fmt, lgC, sets, up

two, cdiv = lambda k: F(2) ** k, lambda a, b: -(-a // b)
cA, cB, cS, GUESS = F(10112, 10000), 1 + two(-100), F(10113, 10000), F(102, 100)
K0, E0, SPARE, IOTA = 4096, 2**26, 26, 2**12
LGU, LGS = 10, 20  # range of the last sentence of part (a)
ONE = (167, 71), (232, 80), (298, 67)  # one key and ciphertext: lg W, and the bound in percent of T'/2^lambda
MANY = (26, 215), (26, 280), (18, 340)  # many keys with 2^20 ciphertexts each: lg U, lg W
LN2 = F(693147, 10**6), F(693148, 10**6)


def below(n):  # a rational just below 2^(n/10)
    a = int(2 ** (n % 10 / 10 + 30)) - 1
    assert a**10 <= 2 ** (n % 10 + 300)
    return a * two(n // 10 - 30)


above = lambda n: 1 / below(-n)


def root(x):
    e = max(0, x.denominator.bit_length() - x.numerator.bit_length()) // 2 + 40
    return F(isqrt(int(x * 4**e)) + 1, 2**e)  # above the square root


def base(n, r, t):
    x = comb(n, t) // comb(r, t)
    e = x.bit_length() - 60
    return [c * ((x >> e) + j) * 2**e for j, c in enumerate(LN2)]  # below and above the baseline


def margin(b, w):  # of the cost 2^(w/10), rounded down
    x = floor(log2(b[0] / above(w)))
    assert two(x) * above(w) <= b[0] and b[1] < two(x + 1) * below(w)
    return x


def load():
    r = fields('classical/constants.txt')
    S = sets()
    for s in S:
        # lg G, lg G_S, lg G_U, the length of a counter, Phi_A, Phi_B; the parameters of the two searches
        a, *s.cert = r[3 * s.i : 3 * s.i + 3]
        s.g, s.gs, s.gu, s.L0, s.PA, s.PB = map(int, a)
        s.lw = s.cr - SPARE + s.g  # lg W_max
        s.phi = [int(c[0]) for c in s.cert]
        s.ns, s.J, s.kp = s.lb * s.L, cdiv(s.k + s.la, 1088), s.k + s.la
        s.KA, s.KK, s.KB = (s.k + s.ns) * s.J, TRIES * cdiv(s.la * s.ta, 17) + 1, s.ns // 8 + s.R
        s.enc = lambda q, i=s.i: C1[i] * 2**30 + 2**20 + C2[i] * 2**16 * q + 1
        s.e = 2 ** LE[s.i]
        q = 2**14
        s.da = s.enc(q) + s.e + 16 * s.ct + 3 * q  # the cost of a decapsulation query
        s.d1, s.bar = (above(-round(10 * x)) for x in (s.fail1, s.failbar))
        s.bA, s.bB = base(s.n, s.r, s.ta), base(s.n, s.r, s.tb)
        # The ciphertexts determine the margin. W_B/S is the greatest tenth of a bit with the margin that one key
        # and 2^LGS ciphertexts allow, and W_A/U is the least that then suffices.
        s.margin = equal(s, 0, LGS)
        s.wA = max(
            w
            for x in [int(10 * (baseline(s.n, s.r, s.ta) - s.margin))]
            for w in (x - 1, x, x + 1)
            if above(w) * two(s.margin) <= s.bA[0]
        )
        ok = lambda a, w: all(
            rate(s, below(a) * two(LGU), below(w) * two(LGS), LGU, LGS, b) <= two(-s.lam) for b in (0, 1)
        )
        W = range(10 * s.lam + 200, 10 * s.lam + 500)
        s.wB = s.wA - 10 * LGS
        s.wA = next(a for a in W if ok(a, s.wB))
    return S


def rate(s, WA, WB, v, n, b, lam=0):
    """A bound on Adv/T' for 2^v keys, 2^n ciphertexts and h = 2^14.

    With b = 1 it is for part (b), with 2^40 keys and 2^64 ciphertexts in all. With lam it has the sharper term for
    guessing, for T' <= 2^lam.
    """
    V, N, q = two(v), two(n), two(-14) / s.kappa
    y = two(lam) * s.PB / WB
    y = N * (2 * root(y) + y) if lam else 2 * root(N) + 2
    x = (
        (root(V * s.PA / WA) + root(N * s.PB / WB) + root(GUESS * (V + y) * two(-s.m) * q)) ** 2
        + F(1004, 1000) * s.bar * q
        + V * two(-316)
    )
    return x + two(40 - 325) + two(-283) if b else x + N * two(-348)


def equal(s, v, n):
    """The greatest common margin on both costs in part (b), or None."""
    return next(
        (
            x
            for x in range(int(baseline(s.n, s.r, s.ta)) - s.lam - 19 - v, -1, -1)
            if rate(s, s.bA[0] / two(x), s.bB[0] / two(x), v, n, 1, lam=s.lam) <= two(-s.lam)
        ),
        None,
    )


def bound(s):
    """The hypotheses of the square-root bound, for a key and for a ciphertext."""
    k, n, r, K, L = s.k, s.n, s.r, K0, s.L0
    rp = r - k
    eta, G0 = k * two(-rp), 2**s.g - 8
    lin = (n + 1) * (r + n) + n * (2 * r * r + (n + 1) * (4 * r + 2 * n))
    for z, t, l, x in zip(s.cert, (s.ta, s.tb), (s.la, s.lb), (0, s.la)):
        phi, tau, u, ga, th, np_ = map(F, z)
        tau = int(tau)
        n1, c, ps, J = r - 12 - t, rp - x, np_ / n, 2**s.lw // (K * G0) + 1
        N = J * K
        M = 1 + l + sum(F(1, 2 * i) for i in range(1, l + 1))
        G1 = (
            k * ((rp + 1) * (2 * rp + 3) + 2 * r + 2 * (n + 1) * (r + rp + 1))
            + (k + x) * (k + 1) * (2 * c + 1)
            + l * (k + x) * (n + 1)
            + 14 * L
            + n * (17 * L + 1)
            + r * (n + 1)
        )
        assert (
            K * G1 + lin + n * (8 * L + 1) + 2 <= K * G0
            and K * (1 + u * M * M) <= phi
            and 2**s.lw <= N * G0
            and (N + 2) * J * E0 < 2**L
            and F(1, 3) <= ps < F(n1, n) < 1
        )
        assert (
            ga <= F(1, 2) <= th and t * (1 + F(tau, E0)) <= th * tau and (2 * ga + F(3 * tau, E0)) * (th + F(3, 2)) <= u
        )
        assert (1 - two(-12)) * (1 - 1 / (ps**tau * (1 + ga) ** K) - n / (4 * (n1 - np_) ** 2)) - F(
            1, 4 * IOTA
        ) - IOTA * 2 * N * two(-c) - N * eta >= F(1, 2)


def step(s, WA, WB):
    """Whether these costs suffice if a decapsulation query is one step, for one key and 2^LGS ciphertexts."""
    q, C, N, y = 2**14, 8 * s.ct, 2**LGS, two(-s.lam)
    s.dstep = 146 * C + 3 * q
    assert s.t24 * (24 * 6400 + 1088) <= 143 * C
    x = F(33, 32) * (root(s.PA / WA) + root(N * s.PB / WB)) ** 2 + two(-316)
    return (
        x * (1 + F(s.enc(q) + C + 2**10, q))
        + (33 * 2 * GUESS * (root(F(N)) + 1) * two(-s.m) + F(1004, 1000) * s.bar) / (q * s.kappa)
        <= y
        and x * s.dstep <= y
        and x * (2**s.g + N * (2**s.gs + s.e + q) + 2**s.gu) + N * N * two(-318) <= 2**25 * y
    )


def matching(s):
    """The corollary on matching key search: its charges, its first row and its last."""
    assert s.da < 2 ** (35, 37, 38)[s.i] and max(2**s.gs + s.e + 2**14, 2**s.gu) <= 2**37
    w, percent = ONE[s.i]
    assert (rate(s, two(w), two(w), 0, 0, 0) + two(-316)) * two(s.lam) < F(percent, 100)
    assert s.wA + 10 * LGU <= s.wB + 10 * LGS
    u, w = MANY[s.i]
    assert w <= s.lw and rate(s, two(w), two(w), u, u + LGS, 1, s.lam) < two(-s.lam)
    # With twice as many keys the term for guessing is too large by itself.
    assert u + 1 == s.m + s.lg_kappa + 14 - s.lam


def check(s):
    k, la, lb, m = s.k, s.la, s.lb, s.m
    bound(s)
    assert (
        144 <= m <= 264
        and m + s.lg_kappa <= 277
        and s.kappa <= 2**16
        and s.kb <= 48
        and s.J <= 256
        and k + s.ns <= 2**20
        and max(s.KK, s.KB) < 2**20
        and la <= 128
    )
    # Each message costs a whole chain.
    assert F(1, s.kappa + 1) + s.kappa * two(-208) <= F(1, s.kappa)
    # The overheads G_U and G_S.
    assert 2306 * (s.KA + s.KK) + la * k * (s.ta + 1) + 2**24 <= 2**s.gu
    assert 2**30 <= 2**s.gs >= 2306 * (s.KB + s.kappa) + 730 + lb * s.kp * (s.tb + 1)
    # The losses.
    assert s.PA >= cS * s.phi[0] and s.PB >= cS * s.phi[1] and s.wB + 10 * LGS < 10 * s.lw > s.wA + 10 * LGU
    assert 2**20 < min(s.PA, s.PB) and max(s.PA, s.PB) < 2**24 and s.PA < 2 * s.ta * la**2 and s.PB < 2 * s.tb * lb**2
    # The term for failures, and the terms for key generation as specified.
    assert (
        s.failbar <= s.failU <= s.fail1 <= 280
        and two(-296) <= (F(1004, 1000) - F(257, 256)) * two(-280)
        and s.gu >= 11
        and s.failbar + 14 <= s.lam
    )
    s.miss = 1.0102 * la * 2 ** (lgC(k, s.ta) - lgC(2 * k, s.ta)) + 2.001 * la * exp(-256)
    assert s.miss + 2.0**-426 < 0.005 * 2.0**-s.fail1  # float
    s.err = floor(s.fail1 + s.gu - s.lam - 1.01)
    assert F(201, 100) * s.d1 < two(s.gu - s.err - s.lam) and two(40 - 384) * (two(-13) + two(-s.gu)) < two(-80 - s.lam)
    # The assumed costs for decapsulation queries at one step each.
    tenth = lambda b, M: max(
        w for x in [int(10 * (log2(b[0]) - M))] for w in (x - 1, x, x + 1) if above(w) * two(M) <= b[0]
    )  # greatest tenth of a bit with margin M
    s.sA = next(tenth(s.bA, M) for M in range(99, -1, -1) if step(s, below(tenth(s.bA, M)), below(tenth(s.bB, M))))
    W = range(10 * s.lam + 400, 10 * s.lam + 800)
    s.sB = s.sA - 10 * LGS
    s.sA = next(a for a in W if step(s, below(a), below(s.sB) * two(LGS)))
    assert max(s.sA, s.sB + 10 * LGS) < 10 * s.lw
    matching(s)


def counts():
    """Constants that hold for all three sets, since m <= 264 and a shared key has at most 384 bits."""
    # Simulated queries in part (a).
    A, fl, tb = 264 + 944 + 1089 + 1, 208 + 256 + 264 + 2, (480 + 256 + 768) + (1 + 208 + 264 + 320) + 1
    assert (
        A <= 2306
        and (fl, tb, 2 * 2306 + 1088) == (730, 2298, 5700)
        and 5700 + fl + 1 + tb == 8729 < 2**14
        and tb + 417 + 322 < 2**14
    )
    assert 64 + 320 + 304 == 480 + 208 and 448 - 144 == 304 and 208 - 768 == -560
    assert 348 + 1088 + 1 == 1437
    # Densities, and the term for guessing.
    assert F(10102, 10000) <= (1 - two(-10)) * cA and cA * cB <= cS
    assert (
        cS * cB * (1 + two(-35)) + two(-42) <= GUESS
        and two(-128) + two(-36) <= two(-35)
        and 2 * two(277 - 320) <= two(-42)
    )
    # Part (b).
    assert (
        2306 + 2 * 1088 == 4482
        and 4482 + 578 + 1 + tb == 7359 <= 2**13
        and 450 + 130 + tb + 417 + 4 + 321 + 960 + 2 * 385 == 5350 <= 2**15
        and 2 * 4482 + 578 + 130 + 2 * 769 <= 2**14 + 3 * 2**13
        and 320 + 450 + 769 <= 2**11
    )
    assert (
        two(-326) + 3 * two(-331) + two(-448) <= two(-325)
        and 6 + two(-13) + two(-6) + two(-128) <= 16
        and 576 + 2 * 264 - 1856 <= -640
    )
    # Decapsulation queries counted as one step.
    assert 208 + 264 + 2 == 474 and 417 + 474 <= 2**10 and tb + 474 + 321 <= 2**14 >= 512 + 960 and 384 + 13 - 272 > 120
    # Corrupted master seeds.
    assert (
        1209 + 961 + 1 == 2171
        and 2171 + 3 * 960 < 2**13
        and 2**10 + (128 + 705 + 1) + 2171 < 2**13
        and 128 + 705 + 1 + 4 <= 2**11
    )


if __name__ == '__main__':
    S = load()
    counts()
    for s in S:
        check(s)
    ten = lambda w: fmt(w / 10)
    row = lambda s, w: ('%g' % (w / 10), margin(s.bA, w))
    agree('Phi_A, Phi_B', [(s.PA, s.PB) for s in S])
    agree('lg of G, G_S, G_U, W_max', [(s.g, s.gs, s.gu, s.lw) for s in S])
    agree("lg of Prange's iterations", [down(baseline(s.n, s.r, s.ta), 1) for s in S])
    agree('lg of W_A/U, W_B/S', [(ten(s.wA), ten(s.wB)) for s in S])
    agree('lg of W_A, W_B/S at one step', [(ten(s.sA), ten(s.sB)) for s in S])
    agree('lg of the work for a one-step query', [up(log2(s.dstep)) for s in S])
    agree('lg W, margin: one ciphertext', [row(s, 10 * ONE[s.i][0]) for s in S])
    agree('lg W, margin: one ciphertext, one step', [row(s, max(s.sA, s.sB)) for s in S])
    agree('lg W, margin: 2^20 ciphertexts', [row(s, s.wB + 10 * LGS) for s in S])
    agree('lg W, margin: 2^20 ciphertexts, one step', [row(s, s.sB + 10 * LGS) for s in S])
    agree('lg U, lg W, margin: many keys', [(u, *row(s, 10 * w)) for s, (u, w) in zip(S, MANY)])
