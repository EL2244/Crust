"""Evaluates the bound of 0.137 on the probability that an attempt of the key exchange fails. Needs mpmath."""
from itertools import product
from math import comb
from mpmath import binomial, log, mp, mpf

mp.dps = 60
q, n, t, J, M, K = 65521, 2**16, 384, 15, 757, 16


def tail(N, p, N0):
    """Pr[Bin(N, p) >= N0]."""
    return 1 - sum(binomial(N, i) * p**i * (1 - p)**(N - i) for i in range(N0))


# The number of distinct positions among t errors, and from it the weight of an error vector.
distinct = {0: mpf(1)}
for _ in range(t):
    new = {}
    for d, x in distinct.items():
        if x > 1e-50:
            new[d] = new.get(d, 0) + x * d / n
            new[d + 1] = new.get(d + 1, 0) + x * (n - d) / n
    distinct = new
weight = {m: sum(x * comb(d, m) * (1 - mpf(1) / q)**m / mpf(q)**(d - m) for d, x in distinct.items() if d >= m)
          for m in range(t - 32, t + 1)}
eta = [(1 - mpf(m) / n)**t for m in range(2 * t + 1)]
pm = [x + (1 - x) / q for x in eta]
p = sum(x * pm[m] for m, x in weight.items())

# Steps 1 to 3: the divergence of the entries from independent ones.
total = mass = 0
for (m, x), (m2, x2) in product(weight.items(), repeat=2):
    overlap = binomial(n - m, m2) / binomial(n, m2)
    for o in range(45):
        zeta = eta[m + m2 - o]
        xi = eta[m + m2 - 2 * o] - zeta
        zeta2 = zeta + (eta[m] + eta[m2] - 2 * zeta + xi) / q + mpf(1) / q**2
        gamma, delta = zeta2 / p + (1 - pm[m] - pm[m2] + zeta2) / (1 - p), xi / (1 - p)
        total += x * x2 * overlap * (abs(gamma + delta)**J + abs(gamma - delta)**J) / 2
        mass += x * x2 * overlap
        overlap *= mpf((m - o) * (m2 - o)) / ((o + 1) * (n - m - m2 + o + 1))
Delta = J * log(total + (1 - mass) * 13**J, 2)  # Each omitted term is below 13^J.

# Step 4: failure with independent entries.
kept = mpf(M - 1) / (q - 1)
independent = sum(comb(J * J, c) * p**c * (1 - p)**(J * J - c)
                  * tail(J * J - c, kept, min(max(c - K + 1, 0), J * J - c + 1)) for c in range(J * J + 1))
f, f0 = mpf("0.137"), mpf("0.1121")
needed = f * log(f / f0, 2) + (1 - f) * log((1 - f) / (1 - f0), 2)

print(f"probability that an entry is correct      {float(p):.6f}")
print(f"failure with independent entries          {float(independent):.6f}")
print(f"divergence from independent entries       {float(Delta):.6f}")
print(f"divergence that failure 0.137 would need  {float(needed):.6f}")
ok = Delta <= 0.0042 < needed and independent <= f0
print("ok" if ok else "FAIL")
raise SystemExit(not ok)
