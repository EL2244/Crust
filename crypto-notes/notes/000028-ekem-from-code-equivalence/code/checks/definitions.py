"""The Lean definitions of eKEM, copied by hand and run on the small test vectors of the Rust program.

    python3 definitions.py        (needs numpy)

The names are those of lean/EKEM/Definitions, and the sizes are parameters. Strings are lists of bits, and the hash
function is SHAKE256. A subspace is a matrix whose rows span it. Where Lean asks for the solution of a condition, the
program finds one by linear algebra; for makeKey it then tests Lean's condition.
"""
from functools import cache
from hashlib import shake_256
from pathlib import Path
import numpy as np

VECTORS = Path(__file__).parent / '../implementation/src/tests/vectors.txt'
LONGEST = 64  # the greatest number of positions that is run


# Strings

def first(length, s):
    return [s(i) for i in range(length)]


def padded(x):
    return lambda i: x[i] if i < len(x) else 0


def binary(width, x):
    return [x >> i & 1 for i in range(width)]


def number(x):
    return sum(b << i for i, b in enumerate(x))


def up(a, b):
    return -(-a // b)


def pad_to(m, x):
    return first(up(len(x), m) * m, padded(x))


def to_bytes(x):
    return bytes(number(x[i:i + 8]) for i in range(0, len(x), 8))


def H(x):
    read = [b'']

    def bit(i):
        if i // 8 >= len(read[0]):
            read[0] = shake_256(to_bytes(x)).digest(i // 4 + 300)
        return read[0][i // 8] >> i % 8 & 1
    return bit


def zeros(*shape):
    return np.zeros(shape, dtype=np.int64)


def identity(size):
    return np.eye(size, dtype=np.int64)


class Scheme:
    """A padded word is a row: the positions, the first block, the second block and the pad."""

    def __init__(self, p, n, w, kappa, set_byte, slack, fault=None):
        self.p, self.n, self.w, self.kappa, self.set_byte, self.fault = p, n, w, kappa, set_byte, fault
        self.half, self.G, self.R = n // 2, 2 * w, n // 2 + 2 * w
        self.symbols = self.R * (self.R + 1) // 2 - w * (w - 1) // 2
        self.samples = up(13 * up(self.symbols, 3), 10) + slack
        self.block1, self.block2, self.pad = slice(n, n + 2 * w), slice(n + 2 * w, n + 4 * w), n + 4 * w
        iota = min(x for x in range(p) if (x * x + 1) % p == 0) * self.sign('iota')
        self.x_part, self.z_part = zeros(n + 4 * w + 1, self.R), zeros(n + 4 * w + 1, self.R)
        for i in range(self.half):
            self.x_part[2 * i:2 * i + 2, i] = pow(2, -1, p), -iota * pow(2, -1, p) % p
            self.z_part[2 * i:2 * i + 2, i] = 1, iota % p
        for i in range(w):
            self.x_part[n + i, self.half + i] = self.x_part[n + 2 * w + i, self.half + w + i] = 1
            self.z_part[n + w + i, self.half + i] = self.z_part[n + 3 * w + i, self.half + w + i] = 1
        self.block_dot = np.roll(identity(2 * w), w, axis=1)

    def sign(self, place):
        """-1 at the place of a planted fault."""
        return -1 if self.fault == place else 1

    # Linear algebra

    def echelon(self, M, columns=None):
        """The rows, reduced on the first columns, and the pivots."""
        M, pivots = M % self.p, []
        for j in range(M.shape[1] if columns is None else columns):
            rank = len(pivots)
            found = np.flatnonzero(M[rank:, j])
            if len(found):
                M[[rank, rank + found[0]]] = M[[rank + found[0], rank]]
                row = M[rank] * pow(int(M[rank, j]), -1, self.p) % self.p
                M = (M - np.outer(M[:, j], row)) % self.p
                M[rank] = row
                pivots.append(j)
        return M, pivots

    def span(self, M):
        M, pivots = self.echelon(M)
        return M[:len(pivots)]

    def kernel(self, M):
        """A basis of the x with x M = 0."""
        E, pivots = self.echelon(np.hstack([M, identity(len(M))]), M.shape[1])
        return E[len(pivots):, M.shape[1]:]

    def solve(self, A, B):
        """Some X with A X = B, or None."""
        E, pivots = self.echelon(np.hstack([A, B]), A.shape[1])
        X = zeros(A.shape[1], B.shape[1])
        X[pivots] = E[:len(pivots), A.shape[1]:]
        return None if E[len(pivots):].any() else X

    def vanishing(self, C, columns):
        return self.kernel(C[:, columns]) @ C % self.p

    # Scheme.lean

    def graph(self, T, t):
        C = self.kernel(np.hstack([self.z_part - self.x_part @ T, identity(self.pad + 1)[:, -1:]]))
        C[:, self.pad] = C @ self.x_part @ t
        return self.span(C)

    def move(self, perm, negates, a2, C):
        moved = C.copy()
        moved[:, perm] = C[:, :self.n] * np.where(negates, -1, 1)
        moved[:, self.block2] = C[:, self.block2] @ a2
        return self.span(moved)

    def make_key(self, C0, perm, negates):
        p, R, half, w = self.p, self.R, self.half, self.w
        C = self.move(perm, negates, identity(self.G), C0)
        part = self.vanishing(C, self.block2)
        basis, P = self.echelon(np.hstack([part @ self.x_part, part @ self.z_part]))
        if len(P) != half or P[-1] >= R:
            return None
        rest = [i for i in range(R) if i not in P]
        x, z, T = basis[:half, :R], basis[:half, R:], zeros(R, R)
        A, B = x[:, rest[:w]], z[:, rest[:w]]
        T[np.ix_(P, P)], T[np.ix_(P, rest)], T[np.ix_(rest, P)] = z[:, P] + A @ B.T, np.hstack([B, A]), -np.hstack([B, A]).T
        for i in rest:
            for j in rest:
                if j < i:  # PublicKey.Valid.outside
                    T[i, j] = sum(j <= l < i for l in rest) == w
                    T[j, i] = -T[i, j]
        T %= p
        normal = self.graph(T, zeros(R))
        image = self.solve(normal[:, :self.block2.start].T, C[:, :self.block2.start].T).T @ normal % p
        a, t = self.solve(C[:, self.block2], image[:, self.block2]), self.solve(image @ self.x_part, C[:, self.pad:])[:, 0]
        C1 = self.graph(T, t)
        assert not ((T + T.T) % p).any() and self.echelon(self.vanishing(C1, self.block2) @ self.x_part)[1] == P
        assert not ((a @ self.block_dot @ a.T - self.block_dot) % p).any() and (C1 == self.move(perm, negates, a, C0)).all()
        return P, T, t, a

    def pairs(self, C, A, C2, A2):
        U, V = (self.vanishing(X, [i for i in range(self.n) if i not in S]) for X, S in ((C, A), (C2, A2)))
        K = self.kernel(np.vstack([U[:, self.block1], -V[:, self.block1]]))
        return K[:, :len(U)] @ U % self.p, K[:, len(U):] @ V % self.p

    def join(self, *codes):
        u, v = self.pairs(*codes)
        return self.span(np.hstack([u[:, self.block2], v[:, self.block2], u[:, self.pad:] - v[:, self.pad:]]))

    def regular(self, *codes):
        u, v = self.pairs(*codes)
        return len(u) == self.G == len(self.span(np.hstack([u[:, self.block2], v[:, self.block2]])))

    def with_message(self, K, C):
        C, vector = C.copy(), np.array([0] * self.w + K + [0] * (self.w - self.kappa))
        C[:, self.pad] -= C[:, self.block2] @ self.block_dot @ vector
        return C % self.p

    def make_spaces(self, C0, C1, J, I, K):
        other = lambda A: set(range(self.n)) - A
        if self.regular(C1, J, C0, I) and self.regular(C1, J, C1, other(J)):
            sent = self.with_message(K, C0)
            return self.join(C1, J, sent, I), self.join(C1, other(J), sent, other(I)), self.join(C1, J, C1, other(J))

    def equations(self, V, Vperp, Gamma, a, j):
        """Spaces.Solves: the coefficients of K and the right-hand sides."""
        G, W = self.G, V if j < 2 else Vperp
        y, y2 = W[:, :G], W[:, G:2 * G]
        if j % 2 == 0:
            u = self.kernel(y - y2 @ a) @ W % self.p
            return u[:, G:G + self.kappa], u[:, 2 * G:]
        K = self.kernel(np.vstack([np.hstack([y, y2 @ a] if j == 1 else [y2 @ a, y]), -Gamma[:, :2 * G]]))
        u, v = K[:, :len(W)] @ W % self.p, K[:, len(W):] @ Gamma % self.p
        return u[:, G:G + self.kappa], u[:, 2 * G:] + (-1 if j == 1 else self.sign('quarter')) * v[:, 2 * G:]

    def candidates(self, spaces, a):
        """For each of the 15 sets, its candidate or None."""
        each, found = [self.equations(*spaces, a, j) for j in range(4)], []
        for X in range(1, 16):
            A, b = (np.vstack([each[j][side] for j in range(4) if X >> j & 1]) for side in (0, 1))
            K = self.solve(A, b)
            found.append(list(K[:, 0]) if K is not None and len(self.span(A)) == self.kappa else None)
        return found

    # Encodings.lean

    def encode_symbols(self, s):
        entry = padded([int(x) for x in s])
        return [b for i in range(up(len(s), 3)) for b in binary(16, sum(self.p**j * entry(3 * i + j) for j in range(3)))]

    def encode_set(self, length, S):
        return pad_to(8, [int(i in S) for i in range(length)])

    def encode_key(self, seed, P, T, t):
        rest = [i for i in range(self.R) if i not in P]
        return binary(8, 1) + binary(8, self.set_byte) + seed + self.encode_set(self.half + self.w, P) + self.encode_symbols(
            [T[i, j] for i in P for j in P if i < j] + [T[i, j] for i in P for j in rest] + list(t[P]) + list(t[rest]))

    def pair_row(self, u):
        w = self.w
        return np.hstack([u[:, :w], u[:, 2 * w:3 * w], u[:, w:2 * w], -u[:, 3 * w:4 * w]]) % self.p

    def encode_V(self, V, Vperp):
        G = self.G
        basis, P = self.echelon(np.hstack([self.pair_row(V), V[:, 2 * G:]]), 2 * G)
        rest, rows = [j for j in range(2 * G) if j not in P], self.pair_row(identity(2 * G))
        pair_dot = np.kron(np.diag([1, -self.sign('theta')]), self.block_dot)
        theta = self.solve(np.vstack([rows[:, P].T, Vperp[:, :2 * G] @ pair_dot]), np.vstack([zeros(len(P), 1), Vperp[:, 2 * G:]]))
        return self.encode_set(2 * G, P) + self.encode_symbols(
            list(basis[:len(P), rest + [2 * G]].flatten()) + list((theta[:, 0] @ rows % self.p)[rest]))

    def encode_Gamma(self, Gamma):
        w, G = self.w, self.G
        X, Z = np.hstack([Gamma[:, :w], Gamma[:, 2 * w:3 * w]]), np.hstack([Gamma[:, 3 * w:4 * w], -Gamma[:, w:2 * w]])
        P = self.echelon(X)[1]
        kept = np.isin(range(G), P)
        basis, pivots = self.echelon(
            np.hstack([np.where(kept, X, Z), np.where(kept, Z, -self.sign('exchange') * X), Gamma[:, 2 * G:]]), G)
        assert pivots == list(range(G))
        return self.encode_set(G, set(range(G)) - set(P)) + self.encode_symbols(
            [basis[i, G + j] for i in range(G) for j in range(i, G)] + list(basis[:, 2 * G]))

    # KEM.lean

    def header(self, j, x):
        return first(8 * 128, padded([b for c in b'eKEM-code-equiv' for b in binary(8, c)] + binary(8, j) + binary(8, self.set_byte) + x))

    def stream(self, j, x):
        page = cache(lambda number: H(self.header(j, x + binary(64, number))))
        return lambda i: page(i // (8 * 136))(i % (8 * 136))

    def tree(self, j, x, y):
        size = len(pad_to(512, y)) // 64
        return [b for i in range(64) for b in
                first(8 * 272, H(self.header(j, x + binary(8, i)) + first(size, lambda l: padded(y)(size * i + l))))]

    def read_values(self, s):
        return [number(first(8 * 46, lambda b: s(8 * (46 * i + (45 - b // 8)) + b % 8))) for i in range(self.n)]

    def read_half(self, s):
        value = [self.sign('order') * v for v in self.read_values(s)]
        return {i for i in range(self.n)
                if sum(value[i] < value[j] or value[i] == value[j] and i < j for j in range(self.n)) < self.half}

    def read_symbols(self, s, samples):
        """For p = 37 the integers below 37^3 are kept."""
        p, read = self.p, [number(first(16, lambda b: s(16 * i + b))) for i in range(samples)]
        return [x // p**j % p for x in read if x < 65536 // p**3 * p**3 for j in range(3)]

    def expand(self, seed):
        s, T = self.read_symbols(H(self.header(9, seed)), self.samples), zeros(self.R, self.R)
        if len(s) < self.symbols:
            return None
        s = iter(s)
        for i in range(self.half + self.w):
            for j in range(i + 1, self.R):
                T[i, j] = next(s)
        return self.graph(T - T.T, np.array([next(s) for _ in range(self.R)]))

    # The seeds of Section 7.4, which are not in Lean

    def key_choices(self, rho):
        s = first(512, H(self.header(0, binary(8, 1) + rho)))
        coins, start = self.stream(1, s + binary(8, 1)), 512 + 8 * up(self.n, 8)
        value = self.read_values(lambda i: coins(start + i))
        order = sorted(range(self.n), key=lambda i: (value[i], i), reverse=True)
        return first(512, self.stream(1, s + binary(8, 0))), np.argsort(order), first(self.n, lambda i: coins(512 + i))

    def message(self, rho, key_id):
        s = first(512, H(self.header(0, binary(8, 2) + rho + first(256, H(self.header(6, [0] * 256 + key_id))))))
        return self.read_symbols(self.stream(1, s + binary(8, 1)), 272)[:self.kappa]

    def session(self, rho):
        """What a line of vectors.txt says, apart from the secret key and the decapsulated key."""
        seed, perm, negates = self.key_choices(rho)
        C0 = self.expand(seed)
        key = C0 is not None and self.make_key(C0, perm, negates)
        if not key:
            return ['stop']
        P, T, t, a = key
        pk = self.encode_key(seed, P, T, t)
        long_id = first(8 * 64, H(self.header(7, []) + self.tree(8, [], pk)))
        key_id = long_id[:8 * 32]
        K = self.message(rho, key_id)
        named = key_id + self.encode_symbols(K)
        s = self.stream(3, named)
        spaces = self.make_spaces(C0, self.graph(T, t), self.read_half(s), self.read_half(lambda i: s(8 * 46 * self.n + i)), K)
        if spaces is None:
            return ['stop']
        ct = self.encode_V(*spaces[:2]) + self.encode_Gamma(spaces[2]) + first(8 * 272, H(self.header(12, named)))
        digest = first(8 * 272, H(self.header(11, long_id) + self.tree(16, key_id, ct)))
        shared = first(8 * 64, H(self.header(4, named) + digest))
        sets = ''.join('-' if x is None else 'K' if x == K else 'o' for x in self.candidates(spaces, a))
        return [str(len(pk) // 8), str(len(ct) // 8)] + [to_bytes(x[:64]).hex() for x in (key_id, first(64, H(ct)), shared)] + [sets]


def differences(fault=None):
    lines = [x.split() for x in VECTORS.read_text().splitlines() if x.startswith('set')]
    lines = [x for x in lines if int(x[2]) <= LONGEST]
    for x in lines:
        p, n, w, kappa, seed, set_byte, slack = map(int, x[1:8])
        expected = x[8:] if x[8] == 'stop' else [x[i] for i in (9, 11, 13, 17, 19, 25)]
        yield Scheme(p, n, w, kappa, set_byte, slack, fault).session(binary(512, seed)) != expected


found = list(differences())
assert not any(found)
print(f'{len(found)} examples agree')
for fault in 'iota', 'order', 'theta', 'exchange', 'quarter':
    assert any(differences(fault))
    print(f'a wrong sign is caught: {fault}')
