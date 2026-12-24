"""The numerical inequalities in the lemma on one step of the search, in floating point."""

from math import exp, floor

assert exp(0.1) <= 1.1052 and 1 / (2 * 5.02) < 0.1
# The lemma's lower bound on the drift, on a grid of its parameters.
for th in (4, 6.5, 18, 60):
    for s_ in (1, 0.9, 0.5, 0.1, 0.01):
        for om in (0.5, 0.3, 0.05, 0.003):
            d = om * s_
            vt = th + 1.02
            g = d * d / vt / (2 + 3 / 2**13)
            v = g / 2**13
            z = om / vt
            w = floor(z / v) * v
            assert s_**2 * (w - (th + 0.5) * w * (w + v) - (1 - 2 * om) * (exp(w) - 1)) >= 2 * g + v
