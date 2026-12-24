"""Computes the dual tensor, and uses it to find the change of basis P between two tensors or to tell that there is none.

    python3 dual.py
"""
import random
from itertools import product

from determinant import blocks, koszul
from ladder import apply_mask, combination, format_of, random_tensor
from linear import inverse, kernel, multiply, random_invertible, rank


def dual(T, d, q):
    """The slices M_i* of the dual tensor, or None if the Koszul matrix is singular."""
    n1, n2, n3 = format_of(T)
    A = inverse(koszul(T, d), q)
    if A is None:
        return None
    S = [[[0] * n2 for _ in range(n3)] for _ in T]
    for row, column, sign, i in blocks(n1, d):
        for b, a in product(range(n3), range(n2)):
            S[i][b][a] = (S[i][b][a] + sign * A[column * n3 + b][row * n2 + a]) % q
    return S


def conjugated_matrices(T, S, q):
    """The matrices X and Y of the paper. A mask (R, P, Q) conjugates both by P."""
    def total(matrices):
        return combination([1] * len(matrices), matrices, q)

    def chain(A, B, C):
        return multiply(multiply(A, B, q), C, q)

    pair = [[multiply(M, N, q) for N in S] for M in T]
    X = total([chain(pair[i][j], pair[k][i], pair[j][k]) for i, j, k in product(range(len(T)), repeat=3)])
    Y = total([chain(pair[i][j], X, pair[j][i]) for i, j in product(range(len(T)), repeat=2)])
    return X, Y


def solve(first, second, q):
    """A basis of the matrices P, written row after row, with P A = B P for each A in first and its B in second."""
    cells = list(product(range(len(first[0])), repeat=2))
    return kernel([[(a == r) * A[b][c] - (b == c) * B[r][a] for a, b in cells]
                   for A, B in zip(first, second) for r, c in cells], q)


def sample(shape, d, q):
    while (S := dual(T := random_tensor(*shape, q), d, q)) is None:
        pass
    return T, conjugated_matrices(T, S, q)


def experiment(shape, d, q, trials):
    found = rejected = 0
    for _ in range(trials):
        T, original = sample(shape, d, q)
        R, P, Q = (random_invertible(side, q) for side in shape)
        masked = apply_mask(T, R, P, Q, q)
        basis = solve(original, conjugated_matrices(masked, dual(masked, d, q), q), q)
        assert rank(basis + [sum(P, [])], q) == len(basis)  # P is always a solution
        found += len(basis) == 1
        rejected += not solve(original, sample(shape, d, q)[1], q)
    print(f"{str(shape):<12}{d:>2}{q:>5}{trials:>8}{found:>24}{rejected:>27}", flush=True)


if __name__ == "__main__":
    random.seed(1)
    print("format       d    q  trials  P found up to a scalar  unrelated tensor rejected")
    for q in 13, 251:
        experiment((5, 5, 5), 2, q, 20)
        experiment((5, 10, 5), 1, q, 20)
    experiment((7, 7, 7), 3, 251, 2)
    experiment((8, 16, 8), 2, 251, 1)
