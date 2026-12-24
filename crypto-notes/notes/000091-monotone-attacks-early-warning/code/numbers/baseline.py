"""Evaluates the bound on decoders that merge lists, and compares it with the baseline.

Double precision. Needs NumPy and SciPy.
"""
from math import log
import numpy as np
from scipy.special import gammaln, logsumexp

q, n, r, t = 65521, 2**16, 2**15 + 24, 384
w = np.arange(t + 2)  # The weight of the error vector on n - r positions.
vectors = gammaln(n - r + 1) - gammaln(w + 1) - gammaln(n - r - w + 1) + w * log(q - 1)  # Natural logarithm.
up, down = (n - r - w) / n * (1 - 1 / q), w / n / q

# With v errors and depth d, the size divided by the success probability is at least 2^bound[v, d].
P, bound = 1.0 * (w == 0), {}
for v in range(t + 1):
    for d in 1, 2, 3:
        bound[v, d] = 1 - logsumexp((1 + 1 / d) * np.log(P[:v + 1]) - vectors[:v + 1] / d) * d / (d + 1) / log(2)
    P = P * (1 - up - down) + np.roll(P * up, 1) + np.roll(P * down, -1)

for d in 1, 2, 3:
    within = next((v - 1 for v in range(t + 1) if bound[v, d] < v), t)
    print(f"depth {d}: work factor at least 2^{bound[t, d]:.2f}; within the baseline up to {within} errors")
