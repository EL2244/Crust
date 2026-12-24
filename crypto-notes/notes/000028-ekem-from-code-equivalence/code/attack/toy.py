"""eKEM at length 160, without hashing or encodings (Section 3 of the paper).

A code is a matrix whose rows span it. Its columns are the positions, the two blocks and the pad.
A set of positions is a list of column numbers. The blocks carry the ordinary dot product.
"""
from itertools import combinations
import numpy as np

p, iota = 37, 6
n, G, kappa = 100, 30, 11
first, second = list(range(n, n + G)), list(range(n + G, n + 2 * G))
rng = np.random.default_rng(1)


# Linear algebra modulo p

def identity(size):
    return np.eye(size, dtype=np.int64)


def echelon(M):
    """The reduced echelon basis of the span of the rows."""
    M, rank = (M % p).astype(np.int32), 0
    for j in range(M.shape[1]):
        if rank == len(M):
            break
        i = rank + (M[rank:, j] % p).argmax()
        if M[i, j] % p:
            row = M[i, j:] * pow(int(M[i, j]), -1, p) % p
            M[i] = M[rank]
            M[:, j:] -= M[:, j, None] % p * row
            M[rank, j:] = row
            rank += 1
    return (M[:rank] % p).astype(np.int64)


def kernel(M):
    """A basis of the vectors x with xM = 0."""
    E, width = echelon(np.hstack([M, identity(len(M))])), M.shape[1]
    return E[~E[:, :width].any(axis=1), width:]


def vanishing(C, columns):
    """The codewords that are zero in these columns."""
    return kernel(C[:, columns]) @ C % p


def pairs(A, B, columns):
    """A basis of the pairs of codewords that agree in these columns, as two matrices."""
    K = kernel(np.vstack([A[:, columns], -B[:, columns]]))
    return K[:, :len(A)] @ A % p, K[:, len(A):] @ B % p


# Random objects

def isometry(size):
    """A random orthogonal matrix, the Cayley transform of a skew-symmetric one."""
    while True:
        S, one = rng.integers(p, size=(size, size)), identity(size)
        E = echelon(np.hstack([one + S - S.T, one - S + S.T]))
        if np.array_equal(E[:, :size], one):
            return E[:, size:]


def self_orthogonal(length, dimension):
    M = isometry(length)
    return echelon(M[:dimension] + iota * M[dimension:2 * dimension])


def mask(C, positions):
    """A masked copy of C, and the list that gives the origin of each of its positions."""
    origin, C = rng.permutation(positions), C.copy()
    C[:, :positions] = C[:, origin] * rng.choice([1, -1], positions)
    return echelon(C), origin


def subset(positions, size):
    return list(rng.permutation(positions)[:size])


# The scheme

def rest(A):
    return [i for i in range(n) if i not in A]


def keygen():
    """The public key, the secret key, and the permutation, which only the experiments look at."""
    C0 = self_orthogonal(n + 2 * G, n // 2 + G)
    C0 = np.hstack([C0, rng.integers(p, size=(len(C0), 1))])
    a, C1 = isometry(G), C0.copy()
    C1[:, second] = C1[:, second] @ a
    C1, origin = mask(C1, n)
    return (C0, C1), a, origin


def join(C, A, D, B):
    """Keep the halves A and B, pair on the first block, and return both second blocks and the difference of the pads."""
    c, d = pairs(vanishing(C, rest(A)), vanishing(D, rest(B)), first)
    return echelon(np.hstack([c[:, second], d[:, second], c[:, -1:] - d[:, -1:]]))


def encrypt(public, K, I, J):
    C0, C1 = public[0].copy(), public[1]
    C0[:, -1] -= C0[:, second[:kappa]] @ K
    return join(C1, J, C0, I), join(C1, rest(J), C0, rest(I)), join(C1, J, C1, rest(J))


def quarters(a, ciphertext):
    """The equations for the message from each quarter, as rows (coefficients, value)."""
    V, V_perp, Gamma = ciphertext
    y, y_prime, s = Gamma[:, :G], Gamma[:, G:-1], Gamma[:, -1:]
    Delta = np.hstack([a, identity(G), np.zeros((G, 1), dtype=np.int64)])
    Gamma1, Gamma2 = np.hstack([y, y_prime @ a.T, s]), np.hstack([y_prime, y @ a.T, -s])
    for X, Z in (V, Delta), (V, Gamma1), (V_perp, Delta), (V_perp, Gamma2):
        u, v = pairs(X, Z, list(range(2 * G)))
        yield np.hstack([u[:, G:G + kappa], u[:, -1:] - v[:, -1:]])


def candidates(a, ciphertext):
    equations = list(quarters(a, ciphertext))
    systems = [echelon(np.vstack(X)) for size in range(1, 5) for X in combinations(equations, size)]
    return [list(E[:, -1]) for E in systems if np.array_equal(E[:, :-1], identity(kappa))]


if __name__ == '__main__':
    print('overlap   equations from the four quarters   message found')
    for _ in range(10):
        public, a, origin = keygen()
        K, I, J = rng.integers(p, size=kappa), subset(n, n // 2), subset(n, n // 2)
        ciphertext = encrypt(public, K, I, J)
        counts = ' '.join('%2d' % len(E) for E in quarters(a, ciphertext))
        print('%7d   %-32s   %s' % (len(set(I) & set(origin[J])), counts, list(K) in candidates(a, ciphertext)))
