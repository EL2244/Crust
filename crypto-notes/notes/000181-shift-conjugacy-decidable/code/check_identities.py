#!/usr/bin/env python3
"""Checks examples and matrix identities of the paper, in exact arithmetic."""
import random
from sympy import Matrix as M, eye, zeros, ones, diag, symbols, expand, cancel
random.seed(1)
t, a, b, c, k = symbols('t a b c k')
def same(X, Y): assert (M(X) - M(Y)).applyfunc(cancel).is_zero_matrix
def rnd(m, n): return M(m, n, lambda i, j: random.randint(-9, 9))
def blk(A, B, C, D): return A.row_join(B).col_join(C.row_join(D))
def e12(x): return M([[1, x], [0, 1]])
def e21(x): return M([[1, 0], [x, 1]])

def orbits(delta, top):
    """The exponents o_1, ..., o_top in delta = prod (1 - t^k)^(o_k), by Newton's identities."""
    d = [expand(delta).coeff(t, i) for i in range(top + 1)]
    p, o = [0], [0]
    for n in range(1, top + 1):
        p.append(-n * d[n] - sum(d[i] * p[n - i] for i in range(1, n)))
        o.append((p[n] - sum(j * o[j] for j in range(1, n) if n % j == 0)) / n)
    return o[1:]

# Section 2.2: the sequences without ab.
assert expand((eye(2) - M([[t, 1], [t, t]])).det() - (1 - 3 * t + t**2)) == 0

# Section 3.1: two fixed points, and only the period 2 is missing (up to 40).
o = orbits((1 - t)**2 - t**3, 40)
assert o[:2] == [2, 0] and min(o[2:]) >= 1

# Corollary 1.3: Baker's matrices are similar over Z.
P = M([[k - 1, k], [1, 1]])
assert P.det() == -1
same(P * M([[1, k], [k - 1, 1]]), M([[1, k * (k - 1)], [1, 1]]) * P)

# Section 5: the factorization in the stabilizer.
I, O = eye(3), zeros(3)
N, Y = rnd(3, 3), rnd(3, 3); P = I + N * Y
same(diag(P, I), blk(I, O, -P.inv(), I) * blk(I, N * Y, O, I) * blk(I, O, I, I) * blk(I, -N * Y * P.inv(), O, I) * diag(I, P))

# Section 6: the doubled presentation and the formula for T.
G, Y, Z = rnd(3, 3), rnd(3, 3), rnd(3, 3)
same(blk(I - Z, -I, -(G + Y * Z - Y - Z), I - Y), blk(I, O, Y - I, I) * blk(O, -I, I - G, O) * blk(I, O, Z - I, I))
J0 = M([[1, 1, 1], [0, 0, 0], [0, 0, 0]]); gd = 1 + c + c**2 + c**3
Z, Y = c * diag(1, 0, 0) + a * J0, a * gd * J0.T
same(Y * Z - Y - Z, -(Z + a * J0.T) + a**2 * gd * ones(3) + a * c**4 * J0.T)

# Section 7: a diagonal matrix as a word.
u = 1 + a * b
same(diag(u, 1 / u), e21(-b / u) * e12(a) * e21(b) * e12(-a / u))

# Section 2.3: repeated recoding.
N = eye(2) - t * ones(2)
for n in range(1, 6):
    N = e12(t**n) * N
    same(eye(2) - N, [[sum(t**i for i in range(1, n + 2)), t**(n + 1)], [t, t]])

# Section 9: the five matrices (c stands for c').
b1 = b / (1 - c); u = 1 - a * b1; W = diag(1 - c - a * b, 1)
for letter, want in [(e21(-b1 / u), [[1 - c - a * b, 0], [-b, 1]]), (e12(-a), [[1 - c, -a], [-b, 1]]),
                     (e21(b1), [[1 - c, -a], [0, u]]), (e12(a / u), [[1 - c, 0], [0, u]])]:
    same(letter * W, want); W = M(want)

# Section 12: a recoding with signs, and column moves as row moves.
G0, y, w = t * rnd(3, 3), M([2, -1, 3]), M([[1, 5, 1]])
same((I + t**2 * y * w) * (I - G0 - t**2 * y * w), I - G0 - t**2 * y * w * G0)
N, Q = rnd(3, 3), diag(e12(a), 1) * diag(1, e21(b))
same(blk(I, O, -N, I) * blk(O, -I, I, O) * diag(I, Q.inv()) * blk(N, O, -Q, I), blk(I, -Q.inv(), O, N * Q.inv()))

# Section 13: the identities for block triangular matrices.
A1, A2, C, Y, Z = rnd(2, 2), rnd(3, 3), rnd(2, 3), rnd(2, 3), rnd(2, 3)
def op(i, j, X): return A1**i * X * A2**j
def h(m, X): return sum((op(i, m - 1 - i, X) for i in range(m)), zeros(2, 3))
for m in range(2, 6):
    uC, C2 = op(m - 1, m - 1, C), op(0, m, C) + op(1, 0, Y) - op(0, 1, Y)
    C1, Y1 = op(0, 1, uC - Z) + op(1, 0, Z), op(m - 1, m - 1, Y) - op(0, m - 1, Z)
    Z0 = op(0, m - 1, Y) - h(m - 1, op(0, m, C))
    same(h(m - 1, C1) - Y1, op(m - 1, 0, Z - Z0))
    same(op(m - 1, 0, Y) - Z0, h(m - 1, C2))
    same(uC - Z0, op(0, m - 1, h(m, C) - Y))
print('all checks passed')
