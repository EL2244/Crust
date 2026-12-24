"""Counts chains, and the keys that have one, for three rounds with one key.

E, P1, P2 and P3 are independent random permutations on n bits. The attacker
queries each of E, P1, P2^-1 and P3 at q random points of the subspace
{0, ..., M-1}. Section 2 of the paper expects q^4/(MN) chains.
"""
import numpy as np

n, log_q = 16, 11
N, q = 2**n, 2**log_q
rng = np.random.default_rng(0)


def distinct(bound):
    """q distinct random values below bound, in random order."""
    return rng.choice(bound, q, replace=False)


def indicator(values):
    member = np.zeros(N, dtype=bool)
    member[values] = True
    return member


def chain_keys(M):
    """The key of every chain, that is, of every K = x^u1 = v1^u2 = v2^u3."""
    x, u1, v2, u3 = (distinct(M) for _ in range(4))  # the queries
    v1, u2 = distinct(N), distinct(N)  # the answers that matter
    is_x, is_u3 = indicator(x), indicator(u3)
    found = []
    for u, v in zip(u1, v1):
        K = v ^ u2
        found.append(K[is_x[u ^ K] & is_u3[v2 ^ K]])
    return np.concatenate(found)


print(f"N = 2^{n} = {N:,} keys, q = 2^{log_q} queries to each permutation")
print(f"{'M':>5}{'expected':>12}{'chains':>12}{'keys with one':>16}")
for m in range(log_q, n + 1):
    keys = chain_keys(2**m)
    print(f" 2^{m}{q**4 // (2**m * N):>12,}{len(keys):>12,}{len(np.unique(keys)):>16,}")
