"""One-circuit attackers: the constants of the proofs, the sum over all steps and the margins, in floating point.

As in longer.py, a first program has chosen the parameters, and this script runs a second one on its choices.
"""

from math import exp, floor, sqrt
from forward import DQ
from longer import CELLS, ZHAT, evaluations
from lookup import D0, addonly, nc
from sets import agree, baseline, down, fmt, h, quantum_baseline, sets, w

MARGINS = (44, 40), (60, 55), (88, 84)  # on the products for the key and for the ciphertext
FP = 116, 180, 243.5  # lg F^'
K0 = 0.6, 0.6, 0.7  # K_0 / kappa
WX = 18  # lg(Xi / W_c)
WORST = 0.97  # bound on the ratio of the sum and the claim


def cells(s):
    """(n, r, t, lg Xi) for key steps and for slot steps, on the codes of longer.py."""
    return [x[:3] + (floor(10 * (quantum_baseline(*x[:3]) - m)) / 10,) for x, m in zip(CELLS[s.i], MARGINS[s.i])]


p = lambda x: 2.0**-x


def constants():
    # One hybrid step for an event.
    tail = lambda s: 2 * exp(-64 * s * s) / (128 * s)
    assert (
        tail(0.992) < p(96)
        and tail(0.496) < p(27)
        and tail(0.4335) < p(22.1)
        and p(51) + p(96) < p(50)
        and p(50) + p(41.9) + p(42.4) < p(41)
        and 0.004 + 1 / 3 < 1
        and 9 / 16 + 0.4336 / 3 < 1
        and 15 / 32 + 0.2186 / 3 < 1
    )
    assert (
        1.5 * p(35.35) + 0.0483 * p(30.7) < p(33.9)
        and p(30.7) + p(36.35) < p(30.6)
        and p(22.1) + p(26.4) + p(23.9) < p(21)
        and 2**30 * 1166 < 2**41
        and 1.984 * (p(30) + p(21)) < p(19)
        and 1.984 + 0.004 + 0.5 + 1166 * p(19) < 3
    )
    # The costs of runs.
    assert (
        4 * 2**10 + 1600 <= 5.6 * 2**10
        and 7600 + 5300 < 13 * 2**10
        and 5.6 * 2**297 + 2**264 < 2**301
        and 6 * 1100 + 3 * 384 + 2 < 0.1 * h
        and 16122 + 704 + 204 * 32 < 26000
        and 2 * (6.22 + p(31)) < 12.45
    )
    assert (
        2.1 * 2**14 + 2**12 + 1 < 2**15.3
        and 15.3 + WX - 40.5 < -6
        and 4.2 * 5.6 < 23.6
        and 124000 / 2**42 < 0.001
        and (1 + p(9)) * (1 + p(19)) ** 2 * (1 + p(22)) < 1.003
        and 1.0102 * (1 + p(40)) < 1.0103
    )


def cell(s):
    """A line of cells.in."""
    return '%s %d %d %d %d %d %d %d %g %d %g %g %g %s\n' % (
        s.name,
        s.k,
        s.ta,
        s.tb,
        s.la,
        s.lb,
        s.m,
        s.lam,
        s.beta,
        s.eta,
        min(s.fail1, s.failbar),
        ZHAT[s.i][0],
        FP[s.i],
        ' '.join('%d %d %.1f' % (x[0], x[1], x[3]) for x in cells(s)),
    )


if __name__ == '__main__':
    S = sets()
    C = list(map(cells, S))
    constants()
    for s, c in zip(S, C):
        assert [x[1:3] for x in c] == [(s.k + s.cr, s.ta), (s.r, s.tb + 1)]
        # Failures, guessing and the small terms.
        y1, y2, y3, k0 = (
            2.0**s.lam / h,
            max(4.0**s.beta / h**2, 2.0**s.eta / 194 / h),
            max(2 ** (s.beta + (s.lam - 60) / 2), 2.0 ** (s.eta - 40)) / h,
            int(K0[s.i] * s.kappa),
        )
        k1 = s.kappa - k0 - 1
        assert 1.003 * (sqrt(y1 / k0 + 4 * y2 / k1**2) + sqrt(2 * y3 / k0) + 2 * sqrt(y3) / k1) ** 2 <= 2 ** FP[s.i]
        assert (
            y1 * 2.0 ** (65 - 255 - s.m)
            + 2.0 ** (268 - 350)
            + 2.0 ** (s.lam - 60 - 319)
            + 2.0 ** (s.lam - DQ[s.i] - 255)
            <= p(15) - p(79)
            and 2 ** D0[s.i] <= 4.2 * 2 ** DQ[s.i]
        )
        # The cost triples.
        a1 = addonly(-(-s.k // 512), -(-s.k // w))[2] / h
        assert (
            2 * 23.6 * 2.0 ** (s.lam + WX) <= min(4 ** (s.beta + 1), 12.45 * 2.0**s.eta * a1)
            and 2 * s.beta - s.eta <= 12
            and s.beta + (60 - s.lam) / 2 >= 41.5
            and nc(s) * 2 * w < 2**40
        )
        for n, r, t, x in c:
            assert (
                t <= 466
                and n < 2**19
                and s.k >= 170 * t
                and 16 * r * r * n < 2**58
                and x - 40 <= 350
                and x - WX - (s.lam - 60) >= 81
            )
    T, U = evaluations('rewind', ''.join(map(cell, S)))
    for j, (s, x) in enumerate(zip(S, T)):
        I = [l.split()[1:4] for l in x if l[0] == 'I']
        r = [float(l[2:]) for l in x if l[0] == 'R']
        assert max(r) <= WORST
        for k in '10':
            z = [(float(a), float(b)) for y, a, b in I if y == k]
            assert z[0][1] == 0 and z[-1][0] == 60 - s.lam and all(a[0] == b[1] for a, b in zip(z, z[1:]))
        u = [y for y in U if y[1] == str(j)]
        assert [y[2:5] for y in u] == I and all(
            y[0] == 'PASS' and abs(float(y[5]) - a) < 0.003 and float(y[5]) <= WORST for y, a in zip(u, r)
        )
    agree("one circuit: lg F^', K_0", [(FP[s.i], int(K0[s.i] * s.kappa)) for s in S])
    for j, X in enumerate('AB'):
        agree(
            'one circuit: lg Xi_%s, margin' % X,
            [(fmt(c[j][3]), down(quantum_baseline(*c[j][:3]) - c[j][3], 1)) for c in C],
        )
    agree('one circuit: margin of the classical costs', [down(min(baseline(*x[:3]) - x[3] + WX for x in c)) for c in C])
