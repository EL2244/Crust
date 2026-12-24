"""Checks the numerical examples of the paper."""
from itertools import count
from math import comb, log2


def ceil_div(a, b):
    return -(-a // b)


def entropy(p):
    return -p * log2(p) - (1 - p) * log2(1 - p)


def monomial(n, r, allowed):
    """Corollary 3.4, with the least k that Theorem 3.3 allows."""
    k = next(filter(allowed, count(1)))
    assert k < n and all(n % p for p in range(2, n))
    print(f"Tr(x^{2**(r + 1) - 1}) on {n} bits: k = {k}, at least {(3 * n - 1) // 2 - k} AND gates")


def on_average(n, A, m, chi, e, s, gamma, tau):
    """The hypotheses of Theorem 5.3, in exact integer arithmetic."""
    q, r = n - 2 * m, e * chi
    k, eta = r + s, 2 * (chi + tau) + 1
    xi = 2 * chi + eta + tau + 2 + gamma * ceil_div(chi + s + eta + 2, chi - gamma)
    assert chi <= m and A >= q and 2 * gamma < chi and r + 2 * s <= q
    assert chi >= ceil_div(q, chi)  # so any theta that generates the field will do
    assert 2**m >= q << (chi + tau + 1)
    assert e * ceil_div(q, chi) <= 2**(gamma - tau)
    assert e * (chi - 2 * gamma) >= 2 * s + 2 * chi + 2 * eta + 4
    assert comb(q - k, s) >= (s + 1) << (k + 2 * (A - q) + 1 + xi + tau)
    print(f"n = {n}: correlation at most 2^{log2(6) - tau:.1f} with {A} AND gates")


monomial(31, 4, lambda k: 3 * k >= 31 + 11)
monomial(1009, 11, lambda k: 11 * k >= 11**2 + 2 * 1009 and k**2 >= 4 * 1009 * 10)
print(f"on average, in the limit: {1 + (11 / 14 * entropy(1 / 11) - 3 / 14) / 2:.5f} n")
on_average(2**20, ceil_div(1046 * 2**20, 1000), m=1340, chi=1276, e=114, s=61974, gamma=60, tau=43)
