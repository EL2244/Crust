"""A second program for the circuit sizes, which shares only sets.py with the first.

It recomputes the values of printed.txt from the formulas of the paper. It is exact, except for rounded logarithms.
"""

import os
import sys
from fractions import Fraction as F
from math import ceil, log2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sets import printed, sets

R = {}


def note(text, ok, x=''):
    R.setdefault(text, []).append((ok, x))


def same(text, p, x):
    note(text, list(p) == list(x), ' '.join('%.10g' % y for y in x) + ';')


def le(text, x, y):
    note(text + ', divided by its bound', x <= y, '%.4g' % (x / y))


def cd(a, b):
    return -(-a // b)


def pw(x, up=0):
    """2^x for a decimal x, rounded down or up"""
    x = F(x)
    w, p = divmod(x.numerator, x.denominator)
    lo, hi = 2**40, 2**41
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (m, hi) if m**x.denominator <= 2 ** (p + 40 * x.denominator) else (lo, m)
    return (hi if up and p else lo) * F(2) ** (w - 40)


def lgup(x, d):
    return F(ceil(log2(x) * 10**d - 1e-9), 10**d)


def quo(x):
    return F(ceil(x * 100), 100)


for s in sets():
    k, a, t, la, lb, Rr, L, n = s.k, s.ta, s.tb, s.la, s.lb, s.R, s.L, s.n
    k1, ns = k + la, lb * L
    (h1, K1), (h2, K2) = [(d['h'], d['K']) for d in (s.up, s.low)]
    J = cd(k1, 1088)
    KA, KK, KB, Q0 = (
        (k + ns) * J,
        cd(40 + 100 * 136 * cd(8 * la * a, 136), 136),
        len({8 * (x // 64) + x % 8 for x in range(ns)}) + Rr,
        cd(273 + 8 * lb * t, 136) + lb + Rr,
    )
    note(
        'ranges',
        J <= 256
        and ns < 2**15
        and max(n, k + ns, KK) < 2**19
        and (L, h1, h2) == (256, 8, 16)
        and k % 128 == 0
        and max(la, lb) <= 128
        and s.o < 256
        and s.c < 64
        and Q0 == lb * t // 17 + lb + Rr + 3,
    )
    same('blocks', printed("J, n_s, K_B, K_A, K'_A, Q_0", s), (J, ns, KB, KA, KK, Q0))
    for w, x in ((a, 'key'), (t, 'sender')):
        naf = [bin(3 * (n - j) ^ (n - j)).count('1') for j in range(w)]
        g = [8 if j < w - 8 - w % 8 else 8 + w % 8 for j in range(w)]
        note('terms of the non-adjacent forms, ' + x, max(naf) <= 10, max(naf))
        le('products in the sampler, ' + x, sum(6 * (u - 1) * (64 * b + 20) for u, b in zip(naf, g)), 23400 * w)
    GS = lambda w: w * (4 * k + 63 * w + 64402)
    GC = 2 * Rr * (K1 * h1**2 + K2 * h2**2) + 2 * (32 * 107 + 42) * Rr + 6 * Rr * (h1**2 + h2**2) + 8 * 48 * lb + 2
    GE = lb * (GS(t) + k * (2 * t + 2) + la * (2 * k + 23) + 42) + 2
    QE = lb * (t + 1) * J + Q0
    c1, c2 = printed('c_1, c_2', s)
    cK, e = (2**x for x in printed('lg of c_K, e', s))
    same('encryption', printed('Gamma_E / 2^30, Q_E / 2^16', s), (quo(F(GE, 2**30)), quo(F(QE, 2**16))))
    same('code and sampler', printed('lg of Gamma_C, Gamma_S', s), (lgup(GC, 2), lgup(GS(t), 2)))
    note('circuits', GC <= 2**19 and GE + 208 * s.kappa <= 2**30 * c1 and QE + s.kappa <= 2**16 * c2)
    tree = lambda y, root: 8 * ((cd(y, 512) + 1) // 17 + 1) + root
    b = tree(8 * s.pk, 4), tree(8 * s.ct, 5)
    ge = (24 * 6400 + 1088) * sum(b) + 512
    same('hash trees', printed('blocks for pkh, digest; lg of gates', s), b + (lgup(ge, 2),))
    le('hash trees', ge + 4, e)
    le('one position in the overlap test', 17 * la + 2400 + 900 + 26 * la + 20 + 3 * (19 + la + 1) + 600, 2**14)
    le('columns', (n + 2 * la * a) * (k + 21), 64 * k * la * a)
    y = pw('17.2', 1) * KK + 100 * (23400 + 63 * a + 2**14) * la * a + 64 * k * la * a + 2**33
    le('other steps of key generation', y, cK / 4)
    le('key generation', pw('17.2', 1) * k * J + y, cK)
good = {text: len(x) == 3 and all(y[0] for y in x) for text, x in R.items()}
for text, x in R.items():
    print('PASS' if good[text] else 'FAIL', text + ':', *(y[1] for y in x))
sys.exit(not all(good.values()))
