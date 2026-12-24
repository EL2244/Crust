"""The effective numbers of queries F_ch, Z_ch, Y_ch for the hash chain, and the inequalities in their proofs."""

from fractions import Fraction as Fr
from math import pi, sqrt
from sets import agree, sets, up

B, FAC = 208, 1 + 2**-9  # bits of a link; common factor


def Z(s, NH, N, Q, q, L0, th):
    """(Z_0, F_ch, Z_h, Y_ch) for query depth q in each coherent phase; 0 < L0 = K_0 < kappa - 1, and 0.3 <= th <= 0.99"""
    L = s.kappa
    assert 0 < L0 < L - 1 and L0 == int(L0) and 0.3 <= th <= 0.99
    K1, c = L - L0 - 1, (1 - th) ** 2
    z0 = (NH + Q) / L0 + 2.0**-39 * N
    zs = (q + 2 * (1 - th) * K1) * Q / (th * c * K1**2) + 2.0**-40 * z0
    return tuple(
        FAC * x
        for x in (
            z0,
            zs + z0 / (1 - c),
            (q + 2 * K1) * Q / (th * K1**2) + 2.0**-40 * z0,
            (1.274 * q + 2 * K1) * Q / (th * K1**2),
        )
    )


def Zwhole(s, NH, N, Q, L0, q=None):
    """the values for the whole run, for total query depth q, or without a bound on it"""
    L = s.kappa
    assert 0 < L0 < L - 1 and L0 == int(L0)
    K1 = L - L0 - 1
    q = Q if q is None else q
    z0 = (NH + Q) / L0 + 2.0**-39 * N
    zs = q * Q / K1**2 + 2.0**-40 * z0
    return tuple(
        FAC * x
        for x in (
            z0,
            (sqrt(zs) + sqrt(z0)) ** 2,
            (q + 2 * K1) * Q / K1**2 + 2.0**-40 * z0,
            (1.274 * q + 2 * K1) * Q / K1**2,
        )
    )


def coef(s, L0, th):
    """coefficients of N_H, qQ, Q, N in (F_ch, Z_h, Y_ch) for phases; the values are linear in these four numbers"""
    a, n, q0, q1 = (
        Z(s, 1, 0, 0, 0, L0, th),
        Z(s, 0, 1, 0, 0, L0, th),
        Z(s, 0, 0, 1, 0, L0, th),
        Z(s, 0, 0, 1, 2.0**40, L0, th),
    )
    return [(a[i], (q1[i] - q0[i]) / 2.0**40, q0[i], n[i]) for i in (1, 2, 3)]


FZY = lambda z: (z[1], 2 * z[1] + 2 * z[2], z[3])  # F_ch, Z_ch, Y_ch from the result of Z or Zwhole


def checks():
    """the inequalities in the proofs, in exact arithmetic; 2^-9.4, 2^-10.5 and 2^39.1 are replaced by rational bounds on the safe side"""
    P = lambda e: Fr(2) ** e
    f, g, r = 1 + P(-9), 1 + Fr(148, 10**5), Fr(6906, 10**7)
    assert 2**-9.4 > 0.00148 and r * r > P(-21) and 2**0.1 > 1.07
    G = 1 + Fr(1481, 10**6)
    assert 2**-9.4 < 0.001481
    assert (
        P(2 - B // 2 + 16) <= P(-86)
        and 2 - B // 2 == -102
        and (1 + P(-86) + r) ** 2 <= g
        and 2 + 296 - 319 == -21
        and P(2 - B + 16) < Fr(1, 1000)
    )
    y = 1 / (1 - P(-14))
    n = y * (P(-102) + P(14 - B)) + P(-93) + P(-47) + P(-40) + P(-B) + P(272 - 436)  # coefficient of N a^2 in V
    assert (
        y * (P(2 - 368) + P(14 - 736)) < P(3 - 368)
        and 3 - 368 + 272 == -93
        and y * (1 + P(-86)) <= 1 + P(-12)
        and n <= P(-39)
    )
    assert (
        P(40 - B) + P(301 - 736) <= P(-167) and P(-167) / Fr(3, 10) < (P(-82) - P(-167)) ** 2
    )  # (2 / root theta) root(2^-167) / 2
    assert (
        1 + P(-12) + P(39) <= Fr(107, 100) * P(39)
        and P(-82 + 40) + 2 * P(-60) < 1
        and 4 + 2 * Fr(108, 100) * P(39) <= P(41)
        and P(40 - B + 41) + P(-161) <= P(-126)
    )
    assert P(-81) + 2 * P(-63) * (1 + P(-12)) <= P(-61) and Fr(1, 10**4) > P(-14)
    assert (
        f / G - 1 - P(-47) >= P(-12)
        and f - 1 - P(-12) - P(-47) >= P(-12)
        and (f - G) / G >= P(-12)
        and (1 + P(-83)) ** 2 * (1 + P(-12)) <= g
    )
    assert (
        G * (1 + P(-82)) <= f
        and 4 / pi < 1.274
        and P(13 - 167) / Fr(3, 10) <= P(-150)
        and 2 * P(-126) + P(-13) * (1 + P(-12)) <= 2 * P(-12)
    )
    assert y * (1 + P(-86)) <= 1 + P(-13) and f / G - 1 > 2**-11.1 and f - 1 - P(-12) >= P(-10)
    assert (
        272 - 736 <= -200
        and 592 - 1216 <= -200
        and 128 - 1216 <= -200 - 272 - 64
        and P(128 - 150) * Fr(1274, 1000) <= 1
    )
    assert (
        Fr(257, 256) + P(300 - 399) <= Fr(1004, 1000)
        and P(640 - 400 - 16) / 3 > P(222)
        and Fr(257, 256) * P(-400) + P(64 + 272 - 1000) <= P(-399)
    )
    for s in sets():
        assert (
            s.kappa <= 2**16
            and s.m <= 272
            and s.m + 2 * s.lg_kappa <= 296
            and 1856 - s.m >= 1216
            and s.fail1 <= 300
            and 64 + 256 + s.m <= 592
        )


TH = 0.4


def simple():
    """The rounded coefficients for K_0 = kappa / 2, as the greatest over the three sets."""
    v = {'theta': TH}
    S = sets()
    C = []
    for s in S:
        c = coef(s, s.kappa // 2, TH)
        C.append(
            [
                [x[0] * s.kappa, x[1] * s.kappa**2, x[2] * s.kappa, x[3]]
                for x in (c[0], [2 * a + 2 * b for a, b in zip(c[0], c[1])], c[2])
            ]
        )
    for i, n in enumerate('FZY'):
        for j, k in enumerate('abc'):
            x = 1.0001 * max(c[i][j] for c in C)
            if x:
                v[n + k] = up(x, 1 if x < 10 else 0)
        assert all(c[i][3] <= (2.0**-38, 2.0**-37, 0)[i] for c in C)
    k = max(s.kappa / (s.kappa / 2 - 1) for s in S)
    v['wa'], v['wy'] = up(1.0001 * sqrt(FAC) * k, 2), up(1.0001 * 1.274 * FAC * k * k, 1)  # k = kappa / K'
    assert (
        2 * FAC * (1 + 2**-20) ** 2 <= 2.01
        and 2 * FAC * k <= float(v['wy'])
        and 2 * FAC * max(k * k, 2 * k) <= 1.6 * float(v['wy'])
    )
    return v


if __name__ == '__main__':
    checks()
    v = simple()
    for name, keys in (
        ('theta', 'theta'),
        ('F_ch', 'Fa Fb Fc'),
        ('Z_ch', 'Za Zb Zc'),
        ('Y_ch', 'Yb Yc'),
        ('whole run', 'wa wy'),
    ):
        agree('coefficients: ' + name, [[v[k] for k in keys.split()]])
