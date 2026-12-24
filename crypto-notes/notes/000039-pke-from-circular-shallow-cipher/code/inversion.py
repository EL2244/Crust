#!/usr/bin/env python3
"""Recovers the key of x -> 1/(x xor k) + k' from known plaintexts,
when blocks are elements of GF(2^n) written in a self-dual basis."""
import random
from itertools import combinations


class Field:
    """GF(2^n) in the basis g^i + g^-i, 1 <= i <= n, where g has prime order p = 2n + 1.
    This is a basis when 2 and -1 generate the units modulo p, and it is then self-dual."""

    def __init__(self, n):
        self.n, self.p = n, 2 * n + 1
        self.one = (1 << n) - 1

    def polynomial(self, a):
        mirrored = int(format(a, f"0{self.n}b")[::-1], 2)
        return a << 1 | mirrored << (self.n + 1)

    def mul(self, a, b):
        a, b, c = self.polynomial(a), self.polynomial(b), 0
        while b:
            c ^= a * (b & -b)
            b &= b - 1
        return (c ^ c >> self.p) >> 1 & self.one

    def inv(self, a):
        result = self.one
        for _ in range(self.n - 1):
            a = self.mul(a, a)
            result = self.mul(result, a)
        return result


def parity(a):
    return bin(a).count("1") & 1


def solve(rows):
    """One solution of a linear system over GF(2), or None. Bit 0 of a row is its constant."""
    pivots = {}
    for row in rows:
        while row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row == 1:
            return None
        if row:
            pivots[row.bit_length()] = row
    solution = 1
    for length in sorted(pivots):
        solution |= parity(pivots[length] & solution) << (length - 1)
    return solution >> 1


def attack(F, pairs):
    """For pair i the unknowns are the block w_i = 1/(x_i xor k) and the bit that says
    whether adding k' to it overflowed."""
    n, width = F.n, F.n + 1
    rows = []
    for (i, (xi, yi)), (j, (xj, yj)) in combinations(enumerate(pairs), 2):
        shared = F.inv(xi ^ xj) ^ (yi - yj) % 2**n | 1 << n
        row = (shared ^ F.one) << i * width | shared << j * width
        rows.append(row << 1 | (yi < yj))
    solution = solve(rows)
    if solution is None:
        return None
    # The system fixes the differences w_0 xor w_i, and each gives (x_0 xor k)(x_i xor k).
    w = [solution >> i * width & F.one for i in range(3)]
    x = [pair[0] for pair in pairs[:3]]
    q1, q2 = (F.mul(x[0] ^ x[i], F.inv(w[0] ^ w[i])) for i in (1, 2))
    k = x[0] ^ F.mul(q1 ^ q2, F.inv(x[1] ^ x[2]))
    return k, (pairs[0][1] - F.inv(x[0] ^ k)) % 2**n


def main():
    rng = random.Random(1)
    for n in (23, 30, 41):
        F, found, trials = Field(n), 0, 5
        a, b = rng.getrandbits(n), rng.getrandbits(n)
        assert F.mul(a, F.inv(a)) == F.one and parity(F.mul(a, b)) == parity(a & b)
        for _ in range(trials):
            key = rng.getrandbits(n), rng.getrandbits(n)
            plaintexts = rng.sample(range(2**n), 2 * n + 10)
            pairs = [(x, (F.inv(x ^ key[0]) + key[1]) % 2**n) for x in plaintexts]
            found += attack(F, pairs) == key
        print(f"n = {n}: {2 * n + 10} known plaintexts, key found in {found} of {trials} trials")


if __name__ == "__main__":
    main()
