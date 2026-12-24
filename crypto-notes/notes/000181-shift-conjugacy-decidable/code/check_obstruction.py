#!/usr/bin/env python3
"""Tests the sign-gyration numbers on steps, conjugacies, the pair of Kim and Roush, and closed words."""
import random
from itertools import combinations, product
from obstruction import binomial, half_turn, identity, mul, sgc, sgc_of_word, vanishes
random.seed(1)

def signed(m, n, size=3): return [[random.randint(-size, size) for _ in range(n)] for _ in range(m)]
def least_entry(A): return min(map(min, A))

def sparse(n):
    """A random permutation matrix with one or two more edges."""
    A = [[int(i == j) for j in range(n)] for i in random.sample(range(n), n)]
    for _ in range(random.randint(1, 2)):
        A[random.randrange(n)][random.randrange(n)] += 1
    return A

def primitive(A):
    P = A
    for _ in range((len(A) - 1) ** 2):
        P = mul(P, A)
    return least_entry(A) >= 0 and least_entry(P) > 0

def orbit_counts(A, top=60):
    o, P = [0], A
    for k in range(1, top + 1):
        trace = sum(P[i][i] for i in range(len(A)))
        o.append((trace - sum(d * o[d] for d in range(1, k) if k % d == 0)) // k)
        P = mul(P, A)
    return o

# 1. The triangle identity and the formula modulo 2, with entries of either sign.
def formula(R, S):
    rows, cols = range(len(R)), range(len(S))
    return (sum(R[i][k] * R[j][l] * ((k > l) * S[k][i] * S[l][j] + (k >= l) * S[k][j] * S[l][i])
                for i, j in combinations(rows, 2) for k, l in product(cols, cols))
            + sum(binomial(R[i][k], 2) * S[k][i] ** 2 for i in rows for k in cols)) % 2

for _ in range(40):
    a, b, c = (random.randint(1, 3) for _ in range(3))
    R, R1, S = signed(a, b), signed(b, c), signed(c, a)
    assert sgc(mul(R, R1), S, 2) == formula(mul(R, R1), S)
    for m in (2, 3, 4):
        assert sgc(mul(R, R1), S, m) == (sgc(R, mul(R1, S), m) + sgc(R1, mul(S, R), m)) % m
print('40 triangles: the identity holds modulo 2, 3 and 4, and the formula modulo 2 is right')

# 2. If R and S are non-negative, they give a conjugacy, so the obstruction must vanish.
seen, by_exchange = set(), 0
while len(seen) < 200:
    n = random.randint(3, 6)
    R, S = sparse(n), sparse(n)
    A = mul(R, S)
    if all(orbit_counts(A, 4)[2:]) or not primitive(A) or not primitive(mul(S, R)): continue
    o = orbit_counts(A)
    if not all(o[7:]) or str((R, S)) in seen: continue
    seen.add(str((R, S)))
    assert vanishes(R, S, o)
    by_exchange += any(not o[m] and sgc(R, S, m) for m in range(2, 7))
print(f'{len(seen)} conjugacies with a missing period: all have class 0, and {by_exchange} need a relation s_k')

# 3. The shifts of Kim and Roush are not conjugate, so the obstruction must not vanish.
R = [[2, 2, 2, 1, 3, 0, 0], [1, 2, 2, 1, 3, 0, 0], [1, 1, 2, 1, 3, 0, 0], [1, 1, 1, 1, 3, 0, 0],
     [0, 0, 0, 0, 0, 0, 1], [4, 5, 6, 3, 10, 0, 0], [4, 5, 6, 3, 0, 1, 0]]
S = [[-1, 0, 1, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 0], [0, 0, 1, -1, 0, 0, 0],
     [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]]
assert primitive(mul(R, S)) and primitive(mul(S, R))
o = orbit_counts(mul(R, S))
assert all(o[3:]) and not vanishes(R, S, o)
print(f'Kim and Roush: orbit counts {o[1:6]}, sign-gyration number {sgc(R, S, 2)} modulo 2')

# 4. The residues of a rotation and of an exchange, whichever matrix they act on.
def carry(i, j, p, k):
    """The word w_ij(t^p, t^(k-p)), up to degree 4."""
    def power(c, s): return [c * (l == s) for l in range(5)]
    def over_u(c, s): return [c * (l >= s and (l - s) % k == 0) for l in range(5)]
    return [(i, j, over_u(1, p)), (j, i, power(1, k - p)), (i, j, power(-1, p)), (j, i, over_u(-1, k - p))]

def inverse(word): return [(i, j, [-c for c in entry]) for i, j, entry in reversed(word)]

for m, k, _ in product((2, 3, 4), (1, 2, 3, 4), range(3)):
    N = [identity(3)] + [signed(3, 3, 1) for _ in range(m)]
    a, b, c = random.sample(range(3), 3)
    if k >= 2:
        assert -sgc_of_word(inverse(carry(a, b, 0, k)) + carry(a, b, 1, k), N, m) % m == (m == k)
    assert -sgc_of_word(carry(c, b, 0, k) + carry(b, a, 0, k) + carry(a, c, 0, k), N, m) % m == half_turn(k, m)
print('rotations and exchanges of length up to 4: the residues modulo 2, 3 and 4 are right on 36 random matrices')
