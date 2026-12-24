"""Linear algebra modulo a prime q. A matrix is a list of rows."""
import random
from operator import mul


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(A):
    return [list(column) for column in zip(*A)]


def multiply(A, B, q):
    columns = transpose(B)
    return [[sum(map(mul, r, c)) % q for c in columns] for r in A]


def echelon(A, q):
    """The nonzero rows of the reduced row echelon form, and their pivot columns."""
    A, pivots = [[x % q for x in r] for r in A], []
    for c in range(len(A[0])):
        k = len(pivots)
        i = next((i for i in range(k, len(A)) if A[i][c]), None)
        if i is None:
            continue
        A[k], A[i] = A[i], A[k]
        scale = pow(A[k][c], -1, q)
        A[k] = [x * scale % q for x in A[k]]
        tail = A[k][c:]
        for i, r in enumerate(A):
            if i != k and (f := r[c]):
                r[c:] = [(x - f * y) % q for x, y in zip(r[c:], tail)]
        pivots.append(c)
    return A[:len(pivots)], pivots


def rank(A, q):
    return len(echelon(A, q)[1])


def inverse(A, q):
    """The inverse of the square matrix A, or None if it is singular."""
    n = len(A)
    rows, pivots = echelon([r + e for r, e in zip(A, identity(n))], q)
    return [r[n:] for r in rows] if pivots[-1] < n else None


def kernel(A, q):
    """A basis of the vectors v with Av = 0."""
    rows, pivots = echelon(A, q)
    basis = []
    for free, v in enumerate(identity(len(A[0]))):
        if free not in pivots:
            for r, c in zip(rows, pivots):
                v[c] = -r[free] % q
            basis.append(v)
    return basis


def random_matrix(m, n, q):
    return [[random.randrange(q) for _ in range(n)] for _ in range(m)]


def random_invertible(n, q):
    while rank(A := random_matrix(n, n, q), q) < n:
        pass
    return A
