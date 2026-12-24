"""The failure bounds.

The bound for each class of keys is read from failures/bound.out and compared with failures/second.out. This script
checks the sampler and the probabilities of the classes, and adds up the bounds. It uses rational numbers, exact or
rounded upward, except where it compares two programs.
"""

import re
from fractions import Fraction as Fr
from hashlib import md5
from math import comb, isqrt, log2, prod
from sets import TRIES, VARPI, agree, down, read, sets, up

rd = lambda f: read('failures/' + f)
BOUND, SECOND, KEYS = rd('bound.out'), rd('second.out'), rd('keys.out')
(J,) = {int(re.search(r'\bJ ?= ?(\d+)', rd(f)).group(1)) for f in ('taylor.py', 'bound.cpp', 'second.cc')}
P2 = lambda x: Fr(1, 2**x)
CUTS = sorted(map(int, re.search(r'cuts="([\d ]+)"', rd('run.sh')).group(1).split()))  # thousandths of Q


def below(x, f):
    return x**10 * 2 ** round(10 * f) <= 1  # x <= 2^-f for f in tenths, exactly


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


def tail(m, a, b, x):
    return Fr(sum(comb(m, i) * a**i * (b - a) ** (m - i) for i in range(x + 1, m + 1)), b**m)  # Pr[Bin(m, a/b) > x]


def power(x, e, F=256):  # x^e, rounded up
    y, r = -(-(x.numerator << F) // x.denominator), 1 << F
    while e:
        if e & 1:
            r = -(-r * y >> F)
        y = -(-y * y >> F)
        e >>= 1
    return Fr(r, 1 << F)


def ratios(s, t):
    """the numbers r of the sampler lemma for the groups of one vector of weight t"""
    g = t // 8
    return [
        Fr(prod(s.n - j for j in range(8 * i, b)), 2 ** (64 * (b - 8 * i)))
        for i in range(g)
        for b in [8 * i + 8 if i < g - 1 else t]
    ]


def distance(s, t=None):
    """bound on the statistical distance of one sampled vector of weight t from uniform; without t, the larger one"""
    if t is None:
        return max(distance(s, s.ta), distance(s, s.tb))
    return sum(f * (1 - f) * r for r in ratios(s, t) for f in [1 / r % 1])


def sampler(s):
    t, r = s.ta, max(sum(ratios(s, s.ta)), sum(ratios(s, s.tb)))
    a = s.lb * sum(ratios(s, s.tb))
    s.dens = max(x for x in range(600) if 1 / (1 - a) <= 1 + P2(x))
    s.dist = s.dens + 2
    assert a / 4 <= P2(s.dist) and s.dens >= 348 and min(s.ta, s.tb) >= 8
    assert (
        distance(s) < P2(358)
        and 128 * r < P2(348)
        and max(s.la, s.lb) <= 128
        and 1 / (1 - P2(348)) < 1 + P2(340)
        and 8 * s.la * t <= 136 * -(-s.la * t // 17)
    )


def outside(s, B, o, c):
    """The second bound on the probability that a candidate lies outside a class, times the density of a candidate."""
    n, t, l = s.n, s.ta, s.la
    Q = B - n - l * t
    q = lambda v: 2 ** min(v, 5) - 1 - min(v, 5)
    g = re.search(r'k %d Q %d o %d c %d z (\d+)/512 lg first (\S+) lg second (\S+)' % (s.k, Q, o, c), KEYS)
    z = Fr(int(g.group(1)), 512)
    E = sum(comb(l, v) * t**v * (n - t) ** (l - v) * z ** q(v) for v in range(l + 1)) / n**l
    x = (power(E, n) / z ** (Q + 1) + l * tail(t, (l - 1) * t, n - t, o) + l * (l - 1) * tail(t, t, n - t, c)) * (
        1 + P2(340)
    )
    assert (
        z >= 1
        and (l - 1) * t <= n - t
        and abs(lg(x) - float(g.group(3))) < 0.002
        and abs(lg(s.cap) - float(g.group(2))) < 0.002
    )
    return Q, z, x


def bound(s, name, B, o, c):
    """The failure bound for a class. Both programs must have been run on this class, and must agree."""
    b = re.search(
        r'^%s-%s: k (\d+) t_A (\d+) t_B (\d+) l_A (\d+) l_B (\d+) L (\d+) B (\d+) o (\d+) c (\d+)\n((?:  .*\n)+)'
        % (s.name, name),
        BOUND,
        re.M,
    )
    assert list(map(int, b.groups()[:9])) == [s.k, s.ta, s.tb, s.la, s.lb, s.L, B, o, c]
    Q = B - s.n - s.la * s.ta
    st = [0] + [x * Q // 1000 for x in CUTS] + [Q + 1]
    cuts = [(x, y - 1) for x, y in zip(st, st[1:])]
    f2 = lambda x: sorted((int(a), int(c)) for a, c in re.findall(r'Pi +(\d+)\.\. *(\d+)', x))
    g = re.search(r'greatest: +-(\S+) -(\S+) -(\S+) -(\S+) +total -(\S+) = lg (\S+)', b.group(10))
    x = float.fromhex(g.group(6))
    two = re.search(r'^%s-%s Q %d o %d c %d mode 0\n((?: .*\n)+)' % (s.name, name, Q, o, c), SECOND, re.M).group(1)
    assert f2(b.group(10)) == cuts == f2(two) and two.count('bad 0') == len(cuts) == 5
    s.gap.append(log2(x) - max(map(float, re.findall(r'total (\S+)', two))))
    assert -0.002 <= s.gap[-1] <= 0.1
    return Fr(x), [y[:-1] for y in g.groups()[:5]]  # three decimals rounded up, cut to two


def points(s):
    """the points of level 2: sums of powers of the symbol 16845"""
    out, x = [0], 1
    while len(out) < s.R:
        out += [y ^ x for y in out]
        z = 0
        for j in range(15, -1, -1):
            z = z << 1 ^ (z >> 15) * (1 << 16 | s.low['poly']) ^ (16845 >> j & 1) * x
        x = z
    return out[: s.R]


def check(s):
    assert 'FAILED' not in SECOND
    assert '%s  %s.set' % (md5(read('sets/%s.set' % s.name).encode()).hexdigest(), s.name) in KEYS
    U, V, b, n, t, l = s.up, s.low, s.b, s.n, s.ta, s.la
    sampler(s)
    s.gap = []
    assert len(set(points(s))) == s.R
    # The conditions on the parameters.
    assert (
        s.lb == s.G * s.R
        and 3 <= s.G
        and 2 * s.G < s.L
        and (b, U['h'], V['h']) == (8, 8, 16)
        and (V['lo'], V['clip']) == (0, s.M)
        and V['h'] >= U['h'] >= 4
        and U['h'] * U['K'] + V['h'] * V['K'] == s.m
    )
    assert (
        all(X['lo'] < X['s'] <= X['clip'] <= s.M and s.R - X['K'] >= 2 and s.R <= 2 ** X['h'] for X in (U, V))
        and isqrt(4 * s.tb * n) + 1 <= n - l * t
        and J <= s.tb
        and l - int(re.search(r'\bP = (\d+)', rd('taylor.py')).group(1)) <= -199
    )
    # The probabilities of the classes. The last is that of the overlap test.
    s.cap = n * tail(l, t, n, 5) * (1 + P2(340))
    assert all(x <= y for p, q in zip(s.cls, s.cls[1:]) for x, y in zip(p, q)) and s.cls[2] == (s.B, s.o, s.c)
    O, D = [outside(s, *x) for x in s.cls], [bound(s, i + 1, *x) for i, x in enumerate(s.cls)]
    (e1, e2, e3), (d1, d2, d3) = [x[2] for x in O], [x[0] for x in D]
    w = Fr(99, 100)
    assert (VARPI, TRIES) == (0.99, 100)
    assert (
        s.cap + e3 < 1 - w
        and e3 / w <= P2(s.eps)
        and (1 - w) ** TRIES < P2(664)
        and (1 + P2(340)) / w < Fr(10102, 10000)
    )
    # The mean over keys, the mean for the worst of 2^32 keys, and every key.
    mean, worst = d1 + (e1 * d2 + e2 * d3) / w, d2 + 2**32 * e2 * d3 / w
    s.got = [-lg(x) for x in (mean, worst, d3)]
    s.slackmin = min(
        x - y for x, y in zip(s.got, (s.fail1, s.failU, s.failbar))
    )  # room for the rounded entries of the table
    assert (
        below(d3, s.failbar)
        and below(mean / Fr(999, 1000), s.fail1)
        and below(worst / Fr(999, 1000), s.failU)
        and 280 >= s.fail1 >= s.failU >= s.failbar >= 50
        and s.slackmin > 0.03
        and e1 / w < Fr(1, 100)
        and 2**32 * e2 / w < P2(11)
    ), (s.name, s.got)
    s.rows = [[*k, 512 * x[1], down(-lg(x[2]), 2), *y[1]] for k, x, y in zip(s.cls, O, D)]


if __name__ == '__main__':
    S = sets()
    for s in S:
        check(s)
        assert max(s.gap) + 0.001 <= 0.01
    for i in range(3):
        agree('class %d of keys' % (i + 1), [s.rows[i] for s in S])
    agree('-lg of delta_1, delta_w, delta-bar, epsilon', [(s.fail1, s.failU, s.failbar, s.eps) for s in S])
    agree('Pr[condition (iv) fails]', [up(float(s.cap), 4) for s in S])
    agree('lg of the bias of a vector, of a ciphertext', [(up(lg(distance(s))), -s.dist) for s in S])
