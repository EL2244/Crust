"""The pinned vertices (Section 4 of the paper): how many there are, and how many edges
are cut when all unpinned vertices are blue.

Usage: python3 pinned.py

This is a floating-point illustration; no proof depends on it.
"""
from math import acos, cos, erfc, exp, pi, sqrt

from check import SIGMA, TAU, THRESHOLD

# Y_v has variance 3 + sigma^2.  For an edge uv, the value X on the arc from u to v has
# covariance beta with X on each of the two other arcs that enter u, and the same holds
# with u and v exchanged.  All other terms are independent, so Cov(Y_u, Y_v) = 4 beta.
beta = sqrt((1 - TAU**2) / 2)
variance = 3 + SIGMA**2
correlation = 4 * beta / variance
t = THRESHOLD / sqrt(variance)
red = erfc(t / sqrt(2)) / 2

# For standard Gaussians with correlation r, the derivative in r of the probability that both
# exceed t is their joint density at (t, t).  Integrate from the correlation up to r = 1,
# with r = cos(angle), to get the probability that exactly one of them exceeds t.
STEPS = 1000
step = acos(correlation) / STEPS
cut = step / pi * sum(exp(-t * t / (1 + cos((k + 0.5) * step))) for k in range(STEPS))

print('threshold in standard deviations: %.3f' % t)
print('correlation of neighbors: %.4f' % correlation)
print('pinned vertices: %.4f' % (2 * red))
print('pinned red vertices: %.4f' % red)
print('cut edges per vertex if the unpinned vertices are blue: %.4f' % (3 * cut / 2))
