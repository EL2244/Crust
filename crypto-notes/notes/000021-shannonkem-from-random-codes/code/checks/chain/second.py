"""A second check of the rounded coefficients for the chain, against the paper's general formulas on a grid."""

import itertools
import os
import sys
from decimal import Decimal as D, getcontext

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sets import PRINTED, sets

getcontext().prec = 60
values = [
    x for name in ('theta', 'F_ch', 'Z_ch', 'Y_ch', 'whole run') for x in PRINTED['coefficients: ' + name][0].split()
]
c = dict(zip('theta Fa Fb Fc Za Zb Zc Yb Yc wa wy'.split(), map(D, values)))
two = D(2)
phi = 1 + two**-9
E = [None, 0, 5, 13, 26, 40, 80, 150, 290]
val = lambda e: D(0) if e is None else two**e
for z in sets():
    K = D(z.kappa)
    rest = K / 2 - 1
    worst = [D(0)] * 6
    for a, n, x, y in itertools.product(E, repeat=4):
        a, n, Q, q = val(a), val(n), val(x), val(y)
        if a > n or q > Q or n + Q == 0:
            continue
        z0 = phi * ((a + Q) / (K / 2) + n / two**39)
        t, k = c['theta'], rest
        s = (1 - t) ** 2
        F = phi * (q + 2 * (1 - t) * k) * Q / (t * s * k * k) + z0 / two**40 + z0 / (1 - s)
        H = phi * (q + 2 * k) * Q / (t * k * k) + z0 / two**40
        Y = phi * (D('1.274') * q + 2 * k) * Q / (t * k * k)
        lin = lambda m, e: (c.get(m + 'a', 0) * a + c[m + 'c'] * Q) / K + c[m + 'b'] * q * Q / K**2 + e * n
        Fw = ((phi * Q * Q / k**2 + z0 / two**40).sqrt() + z0.sqrt()) ** 2
        Hw = phi * (Q + 2 * k) * Q / k**2 + z0 / two**40
        Yw = phi * (D('1.274') * Q + 2 * k) * Q / k**2
        f = (c['wa'] * Q / K + (D('2.01') * (a + Q) / K + n / two**38).sqrt()) ** 2
        g = c['wy'] * Q * (Q + K) / K**2
        pairs = [
            (F, lin('F', two**-38)),
            (2 * F + 2 * H, lin('Z', two**-37)),
            (Y, lin('Y', 0)),
            (Fw, f),
            (2 * Fw + 2 * Hw, D('2.01') * f + D('1.6') * g),
            (Yw, g),
        ]
        worst = [max(w, u / v if v else u) for w, (u, v) in zip(worst, pairs)]
    print(z.name, 'largest ratios', *['%.4f' % w for w in worst])
    assert max(worst) <= 1
