"""A second implementation of SPEC.md, which checks the known answers. Slow and not constant-time. Needs NumPy.

Usage: python3 reference.py SET [TEST_NUMBER]
"""
import struct
import sys
from hashlib import shake_128, shake_256
from pathlib import Path

import numpy as np

q, J, M, K = 65521, 15, 757, 16
SETS = {"fixed-128": (32768, 384), "fixed-toy": (1024, 68)}  # k, t


def pack(numbers):
    return np.asarray(numbers).astype("<u2").tobytes()


def unpack(data):
    return np.frombuffer(data, "<u2").astype(np.int64) % q


class Stream:
    def __init__(self, data):
        self.shake, self.buffer, self.used = shake_256(data), b"", 0

    def read(self, n):
        self.used += n
        if self.used > len(self.buffer):
            self.buffer = self.shake.digest(2 * self.used)
        return self.buffer[self.used - n:self.used]

    def draw(self, n):
        return n * int.from_bytes(self.read(48), "little") >> 384


def evaluate(P, x):
    y = np.zeros_like(x)
    for p in reversed(P):
        y = (y * x + p) % M
    return y


def interpolate(xs, vs):
    """The coefficients of the polynomial through K points."""
    P, N = np.zeros(K, np.int64), np.eye(1, K, dtype=np.int64)[0]  # N vanishes on the earlier points.
    for x, v in zip(xs, vs):
        P = (P + (v - evaluate(P, x)) * pow(int(evaluate(N, x)), -1, M) % M * N) % M
        N = (np.concatenate(([0], N[:-1])) - x * N) % M
    return list(P)


def decode(x, v):
    """Berlekamp-Welch: find nonzero (Q, E) with Q(x) = v E(x). The points with E(x) != 0 are then correct."""
    N = len(x)
    if N < K:
        return None
    e = (N - K) // 2
    V = np.array([[pow(int(a), d, M) for a in x] for d in range(e + K)])
    A = np.hstack([np.vstack([V, -v * V[:e + 1] % M]), np.eye(2 * e + K + 1, dtype=np.int64)])
    for c in range(N):  # Clear column c. The rows that are left are dependencies among the original rows.
        nonzero = np.flatnonzero(A[:, c])
        if len(nonzero):
            pivot = A[nonzero[0]]
            A = np.delete((A - np.outer(A[:, c] * pow(int(pivot[c]), -1, M) % M, pivot)) % M, nonzero[0], 0)
    if len(A) == 0:
        return None
    good = evaluate(A[0, N + e + K:], x) != 0
    P = interpolate(x[good][:K], v[good][:K])
    return P if 2 * int((evaluate(P, x) == v).sum()) - N >= K else None


class Kem:
    def __init__(self, name):
        self.k, self.t = SETS[name]

    def prefix(self, label):
        return b"exchange" + struct.pack("<HHIHHHH", label, 0, self.k, self.t, J, M, K)

    def H(self, label, data):
        return Stream(self.prefix(label) + data)

    def row(self, seed, i):
        head = self.prefix(1) + seed

        def B(block, counter):
            return shake_128(head + struct.pack("<QQQ", i, block, counter)).digest(168)

        blocks = b"".join(B(block, 0) for block in range((self.k + 83) // 84))
        row = np.frombuffer(blocks, "<u2")[:self.k].astype(np.int64)
        for j in np.flatnonzero(row >= q):
            counter = 0
            while row[j] >= q:
                counter += 1
                row[j] = np.frombuffer(B(j // 84, counter), "<u2")[j % 84]
        return row

    def error_vectors(self, stream):
        """The first halves and the second halves of J error vectors."""
        vectors = np.zeros((J, 2 * self.k), np.int64)
        for vector in vectors:
            for _ in range(self.t):
                position = stream.draw(2 * self.k)
                vector[position] = (vector[position] + stream.draw(q)) % q
        return vectors[:, :self.k], vectors[:, self.k:]

    def tag_and_key(self, pk, ct0, P):
        stream = self.H(6, self.H(5, self.H(3, pk).read(64) + ct0).read(64) + pack(P))
        return stream.read(64), stream.read(32)

    def generate(self, seed, sigma):
        s, b = self.error_vectors(self.H(2, seed + sigma))
        owner, column = np.nonzero(s)
        values = s[owner, column]
        for a in range(self.k):  # The sums stay below 2^53, so floating point is exact.
            b[:, a] += np.bincount(owner, self.row(seed, a)[column] * values, J).astype(np.int64)
        return seed + pack(b % q), s

    def encapsulate(self, pk, rho):
        assert len(pk) == 32 + 2 * J * self.k
        stream = self.H(4, self.H(3, pk).read(64) + rho)
        P = [stream.draw(M) for _ in range(K)]
        w, c = self.error_vectors(stream)
        for a in np.flatnonzero(w.any(axis=0)):
            row = self.row(pk[:32], a)
            for j in np.flatnonzero(w[:, a]):
                c[j] += w[j, a] * row
        y = (unpack(pk[32:]).reshape(J, -1) @ w.T).ravel() + evaluate(P, np.arange(J * J))
        ct0 = pack(c % q) + pack(y % q)
        tag, key = self.tag_and_key(pk, ct0, P)
        return ct0 + tag, key

    def decapsulate(self, pk, s, ct):
        n = 2 * J * self.k
        assert len(ct) == n + 2 * J * J + 64
        z = (unpack(ct[n:-64]) - (s @ unpack(ct[:n]).reshape(J, -1).T).ravel()) % q
        P = decode(np.flatnonzero(z < M), z[z < M])
        if P is None:
            return None
        tag, key = self.tag_and_key(pk, ct[:-64], P)
        return key if tag == ct[-64:] else None


if __name__ == "__main__":
    for line in (Path(__file__).parent / "KAT.txt").read_text().splitlines():
        name, number, *expected = line.split()
        if [name, number][:len(sys.argv) - 1] != sys.argv[1:]:
            continue
        kem, random = Kem(name), shake_256(f"{name} {number}".encode()).digest(224)
        pk, s = kem.generate(random[:32], random[32:96])
        ct, key = kem.encapsulate(pk, random[160:])
        got = kem.decapsulate(pk, s, ct)
        assert got in (key, None)
        found = [shake_256(pk).hexdigest(16), shake_256(ct).hexdigest(16), key.hex(), "agreed" if got else "restart"]
        print(name, number, "match" if found == expected else f"MISMATCH {found}", flush=True)
