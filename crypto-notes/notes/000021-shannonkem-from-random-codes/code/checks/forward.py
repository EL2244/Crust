"""General quantum attackers: the terms for failures and guessing, the cost triples and the margins, in floating point."""

from fractions import Fraction as Fr
from math import floor, log2, sqrt
import chain as CH
from longer import AMIN, CELLS, WORST, WX, ZHAT
from lookup import B0, D0, extended
from sets import VARPI, agree, baseline, down, fields, fmt, h, hd, quantum_baseline, sets

p2 = lambda x: Fr(2) ** x
DQ = 31, 32, 33  # lg d
# K_0 / kappa and theta for F_ch and for Z_ch (phases); K_0 / kappa for F_ch and for Z_ch (whole run)
CHOICE = 9 / 16, 0.6, 9 / 16, 0.6, 9 / 16, 9 / 16


def zhat(s, p):
    """The greatest values of F_ch / gamma' and Z_ch / gamma', each for phases and for the whole run."""
    L = s.kappa
    N, g0 = 2.0**s.lam / h, 2.0 ** (60 - s.lam)
    out = []
    for j in (0, 1):
        c = CH.coef(s, int(p[2 * j] * L), p[2 * j + 1])
        a, b, d, e = c[0] if j == 0 else [2 * x + 2 * y for x, y in zip(c[0], c[1])]
        ph = max((a + e) * N, (b / 194 + (b + d) / 2**40) * 2.0**s.eta / h)
        wh = (
            max(
                CH.FZY(
                    CH.Zwhole(
                        s,
                        (i + 1) / 64 * g0 * N,
                        (i + 1) / 64 * g0 * N,
                        sqrt((1 - i / 64) * g0) * 2**s.beta / h,
                        int(p[4 + j] * L),
                    )
                )[j]
                for i in range(64)
            )
            / g0
        )
        out.append((ph, wh))
    return out


def constants():
    assert (
        VARPI == 0.99
        and 1 / (0.99 - 1e-9) - 1 < 0.0112
        and 1.0102 * 1.00001 < 1.0103
        and 2 * p2(-352) < p2(-350)
        and 8 * p2(-352) <= p2(-349)
        and 2 * 1.004 <= 2.01
        and floor(hd) == 194
        and 3.11 + 2 ** (9 - 40) < 3.111
    )


def check(s, A0, A1):
    m, w, i, phi = s.m, WX[s.i], s.i, p2(-352)
    # Steps A, B and C of the proof.
    assert (
        8 * min(s.pk, s.ct) > h
        and s.kb <= 48
        and 2 * m - 880 <= -352
        and 2**-0.9 + 2**-100 + 2.0 ** (2 * m - 1601 + 320) < 1
    )
    assert p2(-256 - m) + phi + p2(64 - 256 - m) + p2(m - 1855) + p2(-320) <= p2(-319) and 301 < 1855 - m
    assert Fr(200 * s.la, 99) * p2(-358) < p2(-349) and p2(-664) + p2(-349) <= p2(-348) and 1856 - m >= 1216
    # Failures, guessing and the small terms.
    assert all(max(x) * 1.001 <= 2**y for x, y in zip(zhat(s, CHOICE), ZHAT[i]))
    N = 2.0**s.lam / h
    assert (
        max(4 * N, 16 * 4**s.beta / h**2, 40 * (1 / 194 + 2**-40) * 2.0**s.eta / h) <= 2**268
        and max(s.beta, s.eta - 40) < 246
    )
    assert (2.0**-351 + 2.0**-384) * 2**268 + N * 2.0 ** (66 - 255 - m) <= 2**-80 and 2 * (
        p2(-s.eps) + p2(-348) + p2(-192)
    ) + p2(-319) <= p2(-188)
    # The cost triples.
    assert (
        s.beta + (60 - s.lam) / 2 > 41 and 9 <= 2 * s.beta - s.eta <= 12 and 12 + w + 6 <= 41 and 3.11 * 2**40 > 2**41
    )
    assert 4.2 * 2 ** (s.lam + w - 2 * s.beta) <= 0.98 * A0 and 4.2 * 2 ** (s.lam + w - s.eta) <= 0.98 * 3.111 * A1
    assert 2 ** D0[i] <= 4.2 * 2 ** DQ[i] and D0[i] < 12 + log2(extended(s)[2]) < B0[i]
    for x in CELLS[i]:
        assert (
            x[3] - (s.lam - 60) - WX[s.i] >= 81
            and x[3] - 41 <= 350
            and min(2 * s.beta, s.eta) + 60 - s.lam - x[3] >= -350
        )
    # gamma' <= 1.01 gamma for gamma >= 2^-40.
    assert 2.0 ** (65 + DQ[i] - s.lam) + 2.0 ** (60 - s.lam) <= 0.01 * 2**-40


if __name__ == '__main__':
    S = sets()
    constants()
    assert WORST <= 1
    for s in S:
        check(s, *AMIN(s))
    # Each level divides the success probability of key search by at least 2^64.
    for a, b in zip(S, S[1:]):
        assert min(b.lam - a.lam, b.eta - a.eta, 2 * (b.beta - a.beta)) >= 64
    # The second program has passed the same bounds on F_ch and Z_ch.
    cells = [[s.name] + ['%g' % x for x in (s.lg_kappa, s.lam, s.beta, s.eta, *ZHAT[s.i])] for s in S]
    assert fields('forward/cells.in') == cells and fields('forward/second.out') == [c + ['passed'] for c in cells]
    agree('general: lg of F^, Z^', ZHAT)
    for j, X in enumerate('AB'):
        agree(
            "SD'_%s: n, r, t, lg Xi, baseline, margin" % X,
            [
                (*x[:3], fmt(x[3]), down(b, 1), down(b - x[3], 1))
                for c in CELLS
                for x in [c[j]]
                for b in [quantum_baseline(*x[:3])]
            ],
        )
    agree(
        'general: least margin of a classical cost',
        [down(min(baseline(*x[:3]) - x[3] + w for c, w in zip(CELLS, WX) for x in c))],
    )
