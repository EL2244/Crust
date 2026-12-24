"""A second program for the constants of the classical theorem, which shares only sets.py with the first.

It reads the constants from printed.txt and constants.txt, and takes every formula from the paper. All tests use
integers and fractions.
"""

import os
import sys
from fractions import Fraction as F
from types import SimpleNamespace

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sets import fields, printed, sets

results = {}
H = 2**14  # cost of a hash query
LN2 = sum(F(1, i << i) for i in range(1, 41))  # below ln 2 by less than 2^-40


def test(s, what, ok):
    results.setdefault(what, []).append(ok)


def two(x):
    return F(2) ** x


def ceil_div(a, b):
    return -(-a // b)


def power(x, upper=False):
    """A rational lower (or upper) bound on 2^x for a decimal x, with relative error below 2^-40."""
    x = F(x)
    whole, part = divmod(x.numerator, x.denominator)
    lo, hi = 2**40, 2**41
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if mid**x.denominator <= 2 ** (part + 40 * x.denominator) else (lo, mid)
    return (hi if upper else lo) * two(whole - 40)


def root(x):
    """A rational upper bound on the square root, by Heron's iteration from above."""
    x = F(x)
    e = (x.numerator.bit_length() - x.denominator.bit_length()) // 2 + 1
    x, y = x / two(2 * e), F(1)
    for _ in range(8):
        y = F(-(-(y + x / y) * 2**59 // 1), 2**60)
    assert y * y >= x
    return y * two(e)


def prange(n, r, t):
    """Bounds below and above the baseline."""
    x = F(1)
    for i in range(t):
        x *= F(n - i, r - i)
    e = x.numerator.bit_length() - x.denominator.bit_length() - 50
    x = LN2 * int(x / two(e)) * two(e)
    return x, x * (1 + two(-38))


def is_margin(base, lg, margin):
    return power(lg, True) * two(margin) <= base[0] and base[1] < power(lg) * two(margin + 1)


def load(z):
    s = SimpleNamespace(
        i=z.i,
        k=z.k,
        r=z.r,
        cr=z.cr,
        lam=z.lam,
        tA=z.ta,
        tB=z.tb,
        lA=z.la,
        lB=z.lb,
        m=z.m,
        R=z.R,
        L=z.L,
        kappa=z.kappa,
        ct=8 * z.ct,
    )
    s.lg_G, s.lg_GS, s.lg_GU, s.lg_Wmax = printed('lg of G, G_S, G_U, W_max', s)
    s.lg_A, s.lg_B = printed('lg of W_A/U, W_B/S', s)
    s.lg_e, s.lg_d1, s.lg_bar = printed('lg of c_K, e', s)[1], -z.fail1, -z.failbar
    s.c1, s.c2 = printed('c_1, c_2', s)
    s.PhiA, s.PhiB = printed('Phi_A, Phi_B', s)
    first, *s.cert = fields('classical/constants.txt')[3 * s.i : 3 * s.i + 3]
    s.L0 = int(first[3])
    s.n, s.k1, s.ns = 2 * s.k, s.k + s.lA, s.L * s.lB
    s.G, s.GS, s.GU, s.Wmax, s.e = (2**x for x in (s.lg_G, s.lg_GS, s.lg_GU, s.lg_Wmax, s.lg_e))
    s.d1, s.bar = power(s.lg_d1, True), power(s.lg_bar, True)
    s.c = (s.c1 << 30) + 2**20 + (s.c2 << 16) * H + 1
    s.d = s.c + s.e + 2 * s.ct + 3 * H
    assert s.tA == s.tB
    s.base = prange(s.n, s.r, s.tA)
    return s


def circuits(s):
    """The overheads G_U and G_S."""
    J = ceil_div(s.k1, 1088)
    test(
        s,
        'ranges',
        s.r == s.k1 + s.cr and 144 <= s.m <= 264 and s.kappa << s.m <= 2**277 and s.kappa <= 2**16 and s.lg_d1 >= -280,
    )
    test(
        s,
        'G_U',
        2306 * ((s.k + s.ns) * J + 100 * ceil_div(s.lA * s.tA, 17) + 1) + s.lA * s.k * (s.tA + 1) + 2**24 <= s.GU,
    )
    test(s, 'G_S', max(2**30, 2306 * (s.ns // 8 + s.R + s.kappa) + 730 + s.lB * s.k1 * (s.tB + 1)) <= s.GS)


def trial_gates(s, rows):
    r1 = s.r - s.k
    return s.k * ((r1 + 1) * (2 * r1 + 3) + 2 * s.r + 2 * (s.n + 1) * (s.r + r1 + 1)) + (s.k + rows) * (s.k + 1) * (
        2 * (r1 - rows) + 1
    )


def square_root_bound(s):
    """All hypotheses of the lemma that gives the losses phi_A and phi_B."""
    n, r, K0, eps, G0 = s.n, s.r, 4096, two(-26), s.G - 8
    J0 = s.Wmax // (K0 * G0) + 1
    N = J0 * K0
    for party, t, vectors, extra, Phi, cert in (
        ('key', s.tA, s.lA, 0, s.PhiA, s.cert[0]),
        ('ciphertext', s.tB, s.lB, s.lA, s.PhiB, s.cert[1]),
    ):
        phi, tau, u, gamma, theta, np_ = map(F, cert)
        p, L0, tau, n1 = np_ / n, s.L0, int(tau), F(r - 12 - t)
        test(
            s,
            party + ': ranges',
            s.Wmax == s.G << s.cr - 26
            and s.Wmax <= N * G0
            and (N + 2) * J0 / eps < 2**L0
            and F(1, 3) <= p < min(1, n1 / n),
        )
        M = 1 + vectors + sum(F(1, i) for i in range(1, vectors + 1)) / 2
        G1 = trial_gates(s, extra) + vectors * (s.k + extra) * (n + 1) + 14 * L0 + n * (17 * L0 + 1) + r * (n + 1)
        Z1 = (n + 1) * (r + n) + n * (2 * r * r + (n + 1) * (4 * r + 2 * n)) + n * (8 * L0 + 1) + 2
        test(
            s,
            party + ': loss',
            K0 * (1 + u * M * M) <= phi and F('1.0113') * phi <= Phi < 2 * t * vectors**2 and 2**20 < Phi < 2**24,
        )
        test(
            s,
            party + ': walk',
            gamma <= F(1, 2) <= theta
            and t * (1 + tau * eps) <= theta * tau
            and (2 * gamma + 3 * tau * eps) * (theta + F(3, 2)) <= u,
        )
        test(s, party + ': gates', K0 * G1 + Z1 <= K0 * G0)
        room = (
            (1 - two(-12)) * (1 - p**-tau * (1 + gamma) ** -K0 - n / (4 * (n1 - np_) ** 2))
            - N * s.k * two(s.k - r)
            - F(1, 2)
        )
        test(s, party + ': success probability', room >= 0 and room * room >= 2 * N * two(s.k + extra - r))


def ratio(s, game, WA, WB, V, N, T=None):
    """A bound on Adv/T' for h = 2^14; in (b) for 2^40 keys and 2^64 ciphertexts; with T, for T' <= T."""
    extra = N * ((1 + root(T * s.PhiB / WB)) ** 2 - 1) if T else 2 * root(N) + 2
    guess = F('1.02') * (V + extra) / (2**s.m * H * s.kappa)
    x = (
        (root(V * s.PhiA / WA) + root(N * s.PhiB / WB) + root(guess)) ** 2
        + F('1.004') * s.bar / (H * s.kappa)
        + V * two(-316)
    )
    return x + (N * two(-348) if game == 'a' else two(40 - 325) + two(-283))


def overhead(s, U, S):
    """T' - T in part (a)."""
    return s.G + S * (s.GS + s.e + H) + U * s.GU


def theorem(s):
    cB = 1 + two(-100)
    test(
        s,
        'densities',
        F('1.0102') <= (1 - two(-10)) * F('1.0112')
        and F('1.0112') * cB <= F('1.0113')
        and F('1.0113') * cB * (1 + two(-35)) + two(-42) <= F('1.02'),
    )
    for game in 'ab':
        for v, n in ((0, 0), (0, 20), (10, 0), (10, 20)):
            test(s, 'W', ratio(s, game, power(s.lg_A + v), power(s.lg_B + n), 2**v, 2**n) <= two(-s.lam))
    test(s, 'charges', s.d < 2 ** (35, 37, 38)[s.i] and max(s.GS + s.e + H, s.GU) <= 2**37)
    lg, margin = printed('lg W, margin: one ciphertext', s)
    test(s, 'one ciphertext', is_margin(s.base, lg, margin) and ratio(s, 'a', two(lg), two(lg), 1, 1) <= two(-s.lam))
    lg, margin = printed('lg W, margin: 2^20 ciphertexts', s)
    test(s, 'many ciphertexts', is_margin(s.base, lg, margin) and s.lg_A + 10 <= lg == s.lg_B + 20)
    v, lg, margin = printed('lg U, lg W, margin: many keys', s)
    for game in 'ab':
        test(
            s,
            'many keys',
            is_margin(s.base, lg, margin)
            and lg <= s.lg_Wmax
            and ratio(s, game, two(lg), two(lg), 2**v, 2 ** (v + 20), two(s.lam)) <= two(-s.lam),
        )
    test(s, 'error cases', F('2.01') * s.d1 < s.GU * two(-23 - s.lam))


def one_step(s):
    """The three linear parts of the bound: a hash query, a decapsulation query, the overhead."""
    lg_A, lg_B = printed('lg of W_A, W_B/S at one step', s)
    blocks = 8 * ((ceil_div(s.ct, 512) + 1) // 17 + 1) + 5
    c, d = s.c + s.ct + 2**10, s.ct + 143 * s.ct + 3 * H + 2 * s.ct
    test(
        s,
        'one step: values',
        154688 * blocks <= 143 * s.ct
        and d <= power(printed('lg of the work for a one-step query', s))
        and F('2.01') * s.d1 + two(-384) < two(11 - s.lam),
    )
    for n, name in ((0, 'one ciphertext'), (20, '2^20 ciphertexts')):
        lg, margin = printed('lg W, margin: %s, one step' % name, s)
        test(s, 'one step: margins', lg == max(lg_A, lg_B + n) and is_margin(s.base, lg, margin))
    for S in (1, 2**20):

        def bound(T, qH):
            a, b = root(T * s.PhiA / power(lg_A)) + root(T * s.PhiB / power(lg_B)), F('2.04') * qH * (root(S) + 1) / (
                2**s.m * s.kappa
            )
            return (F(33, 32) * a * a + 33 * b + F('1.004') * s.bar * qH / s.kappa + T * two(-316)) * two(s.lam)

        test(
            s,
            'one step',
            bound(H + c, 1) <= H
            and bound(d, 0) <= 1
            and bound(overhead(s, 1, S), 0) + S * S * two(s.lam - 318) <= 2**25,
        )


for s in map(load, sets()):
    for part in (circuits, square_root_bound, theorem, one_step):
        part(s)
for what, x in results.items():
    print('PASS' if all(x) else 'FAIL', what + ',', len(x), 'tests')
sys.exit(not all(map(all, results.values())))
