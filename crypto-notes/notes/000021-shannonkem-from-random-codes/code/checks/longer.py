"""One hybrid step from a longer code: the constants of the proofs, and the sum over all steps, in floating point.

longer/first.c has chosen the parameters of the solver. This script checks that it did so for the right instances and
covered every value of gamma', and runs longer/second.py on its choices.
"""

import os
import re
import subprocess
import sys
from math import ceil, exp, log, log2, sqrt
from lookup import B0, Js, Pall
from sets import HERE, agree, fmt, h, lgC, read, sets, up, w

# (n, r, t, lg Xi) for key steps and for slot steps
CELLS = (
    ((145408, 63960, 248, 240.5), (146048, 64044, 249, 245.8)),
    ((239424, 108565, 332, 308.5), (238560, 108677, 333, 310.4)),
    ((393920, 182613, 428, 374.3), (389280, 182739, 429, 370.7)),
)
ZHAT = ((116, 117), (180, 181), (243, 244.2))  # lg of F^ and Z^, which forward.py checks
WX = 22, 23, 23  # omega_0 = lg(Xi / W_c)
A0, A1 = 5, (9.8, 11.5, 13.0)  # A_min with shared look-ups, and its logarithm for single runs
WORST = 0.9  # bound on the ratio of the sum and the claim


def AMIN(s):
    return A0, 2 ** A1[s.i]


p = lambda x: 2.0**-x


def constants():
    # The bound for one step.
    assert (
        2.45 * 466 / (1 - 1 / 170) + 1 < 1165
        and 1165 * (p(41) + p(55)) + p(55) < p(30.7)
        and min(0.25 - 1 / 32, 15 / 32 - 0.2501 - p(240)) > 0.2186
        and 42 * 0.2186**2 / 2 > 1
        and p(20) / 0.0039 + p(30) + p(19) < p(11.9)
    )
    assert (
        sqrt(128) < 22.5 / 1.984
        and 0.992**2 / 2 > 0.492
        and exp(-62.9) / 126 < p(97)
        and 128 * 0.492 > 62.9
        and p(40) / 0.004**2 < p(24)
        and 22.5 * p(24) < p(19.5)
        and exp(-64 * 0.496**2) / (128 * 0.496) < p(28)
    )
    assert (
        2 * sqrt(128) > 22.6
        and p(40) / (4 * 0.996) < p(41.9)
        and p(38) / 22.6 < p(42.4)
        and p(51) + p(41.9) + p(42.4) < p(41)
        and exp(-64 * 0.4335**2) / (128 * 0.4335) < p(23.1)
        and p(40) / 1.984 + p(32) / 22.6 < p(36.4)
    )
    assert (
        0.004 + 1 / 22.6 < 0.0483
        and 0.0483 * p(30.7) < p(35.07)
        and p(35.35) + p(35.07) < p(34.2)
        and p(11) + p(9.5) < p(9)
        and p(23.1) + p(26.4) + p(24.2) < p(22)
        and p(19) / (1 - p(10)) < p(18.9)
    )
    assert (
        1.0007 * 0.698 / 0.7 < 0.998
        and 1.0007 * 0.698 * p(18.9) < p(19)
        and 0.998 / (1 - p(10)) + p(19) < 1
        and exp(0.698 / 512) < 1 + 1.0007 * 0.698 / 512
        and 0.698 * (1 - p(9)) > 0.6966
        and 1 - exp(-0.6966) - 0.698 * (p(11.9) + p(9.9)) > 0.5008
        and 2**21 * 1166 < 2**32
    )
    # The network for shared look-ups, and the costs of runs.
    assert (
        27 * 28 // 2 == 378
        and 1 + 2 * (4 * 406 + 3 * 29 + 5) + 2 * (28 + 406 + 2 * 352 + 58) + 2 * (406 + w) + 3 * w + 2 * 58 < 13000
        and 124300 + 26000 < h - 194
        and 1 / 124300 + p(41) < 1 / 124000
    )
    assert (
        10 * 1100 + 2000 + 19 * w + 2000 < 0.4 * h
        and 170 * w / 2**11 < 91
        and 600 * log(600 / 91) - 509 > 620
        and 16 - 620 / log(2) < -600
        and 32 * 170 + 34 * 32 + 600 == 7128
        and 15000 + 2 * (352 + 256 + 5) + 7128 < 26000
    )
    assert (
        406 * 60 + 32 * 2**11 + 32 * 170 + 0.4 * h + 8 * w < 2**18
        and 1 + 408 / 194 < 3.11
        and 0.98 + 1 / 64 < 1
        and 0.98 * (1 + p(9)) < 1
    )


def cell(s, c):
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
        s.failbar,
        *ZHAT[s.i],
        ' '.join('%d %d %d %.1f' % x for x in c),
    )


def evaluations(folder, cells):
    """The lines of choices.txt for each cell, and the lines that second.py prints for them."""
    choices = read(folder + '/choices.txt')
    assert 'FAILED' not in choices
    first = [x.splitlines() for x in ('\n' + choices).split('\nC ')[1:]]
    assert ''.join(x[0] + '\n' for x in first) == read(folder + '/cells.in') == cells
    assert all(re.fullmatch('(IR)+', ''.join(l[0] for l in x[1:] if l[0] in 'IR')) for x in first)  # a result for each interval
    second = subprocess.check_output([sys.executable, os.path.join(HERE, folder, 'second.py')], text=True)
    return first, [l.split() for l in second.splitlines()]


if __name__ == '__main__':
    S = sets()
    constants()
    for s, c in zip(S, CELLS):
        rows = 512 * (Pall(s) + 1)
        assert Js(s) <= 170 and rows <= 2**19 and max(rows * Js(s), 256 * s.k) < 2**27
        for n, r, t, x in c:
            assert (
                t <= 466
                and n < 2**19
                and s.k >= 170 * t
                and 2 * 8 * r * r * n < 2**58
                and x - 41 <= 350
                and lgC(n, t) - r < -300
            )
        assert (
            2**27 * 2**20
            + 2**10 * 2**37
            + 4 * 352 * w * Js(s) * rows
            + 3 * 256 * s.lb * (s.tb + 4) * (s.k + s.la + 352)
            + 2**40
            + 2 ** B0[s.i]
            < 2**50
        )
    H = read('longer/host.out')
    assert 'FAILED' not in H and 'all checks passed' in H
    T, U = evaluations('longer', ''.join(map(cell, S, CELLS)))
    keys, slots, par = [], [], 0
    for j, (s, x) in enumerate(zip(S, T)):
        I = [l.split()[1:4] for l in x if l[0] == 'I']
        r = [float(l[2:]) for l in x if l[0] == 'R']
        u = [y for y in U if y[1] == str(j)]
        for k in '10':
            z = [(float(a), float(b)) for y, a, b in I if y == k]
            assert z[0] == (-2, 0) and z[-1][0] == 60 - s.lam and all(a[0] == b[1] for a, b in zip(z, z[1:]))
        assert [y[2:5] for y in u] == I and all(
            y[0] == 'PASS' and abs(float(y[5]) - a) < 0.003 and float(y[6]) >= AMIN(s)[y[2] == '0']
            for y, a in zip(u, r)
        )
        m = max(r + [float(y[5]) for y in u])
        assert m <= WORST
        # The parameters for gamma' = 1.
        b = next(l.split() for l in x if l[0] in 'KB')
        par = max(
            par,
            max(
                log2(42 * log(1024 * 1165)) - 2 * float(l.split()[5]) for l in x[: x.index(' '.join(b))] if l[0] == 'S'
            ),
        )
        f = x[x.index(' '.join(b)) - 1].split()
        n, _, t, _ = CELLS[j][1]
        assert 9 < lgC(n, t) - lgC(s.n + int(f[2]) + int(f[4]), t) < 10  # -lg pi_c
        keys.append((b[1], fmt(float(b[3])), b[6], b[7], fmt(log2(float(b[8]))), up(m, 2)))
        slots.append((x[1].split()[4], f[2], f[3], fmt(float(f[5]))))
    agree('key steps: c, lg tau, D_n, E_0, lg G; ratio', keys)
    agree('slot steps: i, M, c, lg tau', slots)
    agree('lg of the parallel runs in a slot step', [ceil(par)])
