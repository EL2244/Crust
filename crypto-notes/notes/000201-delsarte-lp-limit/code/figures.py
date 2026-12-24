#!/usr/bin/env python3
"""The curve, the ring and the sheet in floating point, in the notation of the paper.

Usage: python3 figures.py > ../tex/figdata.tex
"""
from pathlib import Path

import numpy as np
from numpy import pi
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar
from scipy.special import ellipe, ellipk, ellipkm1


# The curve.

def alpha(k):
    return .5 - ellipe(k * k) / pi

def beta(k):
    return .5 - (ellipe(k * k) - ((1 - k * k) * ellipk(k * k) if k < 1 else 0)) / (pi * k)

def rate(k):
    return quad(lambda x: ellipkm1(x * x) * (ellipk(x * x) - ellipe(x * x)) / x, 0, k)[0] / (pi * np.log(2))

def modulus(f, value):
    """The k at which f(k) = value."""
    return brentq(lambda k: f(k) - value, 1e-4, 1)

def curve(delta):
    return rate(modulus(beta, delta)) if delta > .5 - 1 / pi else 1 - rate(modulus(alpha, delta))


# The classical bounds.

def h(x):
    return 0. if x <= 0 else -x * np.log2(x) - (1 - x) * np.log2(1 - x)

def mrrw1(delta):
    return h(.5 - np.sqrt(delta * (1 - delta)))

def mrrw2(delta):
    def g(x):
        return h((1 - np.sqrt(max(0, 1 - x))) / 2)
    def objective(v):
        return 1 + g(v * v) - g(v * v + 2 * delta * v + 2 * delta)
    grid = np.linspace(0, 1 - 2 * delta, 41)
    i = int(np.argmin([objective(v) for v in grid]))
    near = minimize_scalar(objective, bounds=(grid[max(i - 1, 0)], grid[min(i + 1, 40)]),
                           method="bounded", options={"xatol": 1e-9})
    return min(near.fun, objective(grid[i]))

def lower_bound(delta):
    """The better of the bounds of Samorodnitsky and of Navon and Samorodnitsky."""
    return max(1 - h(delta) + mrrw1(delta), h(1 - 2 * np.sqrt(delta * (1 - delta)))) / 2


# The ring. In inner, outer and crease, an angle from 0 to pi/2 traces the first quadrant.

def S(k, m):
    return 2 / pi * quad(lambda a: np.arctan(m * np.sin(a) / np.sqrt(1 - (k * np.sin(a))**2)) * np.sin(a), 0, pi / 2)[0]

def J(k, mu):
    return quad(lambda x: np.arctan(mu * np.sqrt(k * k - x * x) / x) * x / np.sqrt(1 - x * x), 0, k)[0] / pi

def inner(k, angle):
    y = k * np.sin(angle)
    j = .5 if y >= 1 else J(k, 1 / np.sqrt(1 - y * y))
    return np.exp(1j * angle) * j / (1 - j)

def outer(k, angle):
    y = k * np.sin(angle)
    q, s = -1j * y / (1 + np.sqrt(1 - y * y)), S(k, k * np.cos(angle))
    return (s - q) / (1 - q * s)

def crease(k, angle):
    """Where the ceilings X and Z cross."""
    e, scale = np.exp(1j * angle), 2**-rate(k)
    return e * brentq(lambda r: scale * (1 + r) - (abs(1 + r * e) + abs(1 - r * e)) / 2, 0, 1)

def sheet(k, q):
    """The pair (t, u(t)). As q goes from 0 to 1, t goes along the real axis from b to a."""
    def j(q):
        return J(k, 2 * q / np.hypot(2 * q, k * (1 - q * q)))
    return j(q) / (q * (1 - j(q))), -np.log(1 - j(q)) - quad(lambda x: j(x) / x, 0, q)[0]

def ripple(k, angle):
    """The relative weight and the period that a point of the outer curve stands for."""
    t = outer(k, angle)
    z = (1 - t) / (1 + t)
    return abs(z) / (1 + abs(z)), 2 * pi / abs(np.angle(z))


# The optimum at finite length, from optimum.out.

def optimum():
    """Its length, its rate, and the pairs (w, A_w / binomial value) up to w = 0.7 N."""
    path = Path(__file__).with_name("optimum.out")
    header = path.read_text().splitlines()[0].replace(",", "").split()
    N = int(header[3])
    return N, float(header[-1]), np.array([row for row in np.loadtxt(path) if row[0] <= .7 * N])

def spacings(bars):
    """The pairs (midpoint, distance) for the centres of successive clusters."""
    clusters = np.split(bars, np.flatnonzero(np.diff(bars[:, 0]) > 2) + 1)
    centres = [np.average(c[:, 0], weights=c[:, 1]) for c in clusters]
    return [((x + y) / 2, y - x) for x, y in zip(centres, centres[1:])]


def emit(name, points):
    print("\\def\\data%s{%s}" % (name, " ".join("(%.4f,%.4f)" % tuple(p) for p in points)))

def four_quadrants(first):
    top = first + [-t.conjugate() for t in first[-2::-1]]
    return [(t.real, t.imag) for t in top + [t.conjugate() for t in top[-2:0:-1]]]

def main():
    deltas = [.002, .005] + [i / 100 for i in range(1, 50)]
    for name, f in ("Curve", curve), ("GV", lambda d: 1 - h(d)), ("Lower", lower_bound):
        emit(name, [(0, 1)] + [(d, f(d)) for d in deltas] + [(.5, 0)])
    emit("Gap", [(0, 0)] + [(d, 1000 * (mrrw2(d) - curve(d))) for d in np.arange(1, 100) / 200] + [(.5, 0)])

    quarter = modulus(beta, .25)
    print("%% The modulus of the ring drawn for delta = 1/4: k = %.4f" % quarter)
    even, crowded = np.linspace(0, pi / 2, 25), pi / 2 * (1 - np.linspace(1, 0, 40)**2.5)
    for name, k, angles in ("Quarter", quarter, even), ("One", 1., crowded):
        emit("Inner" + name, four_quadrants([inner(k, a) for a in angles]))
        emit("Outer" + name, four_quadrants([outer(k, a) for a in angles]))
    emit("Crease", four_quadrants([crease(quarter, a) for a in even]))
    emit("Sheet", [sheet(quarter, q) for q in np.linspace(1, 1e-3, 30)**2])

    N, R, bars = optimum()
    emit("Optimum", bars)
    emit("Spacing", spacings(bars))
    k = modulus(rate, R)
    left = [(x, period) for x, period in (ripple(k, a) for a in np.linspace(.3, pi / 2, 60)) if period < 15]
    emit("Period", [(N * x, p) for x, p in left] + [(N * (1 - x), p) for x, p in left[-2::-1]])


if __name__ == "__main__":
    main()
