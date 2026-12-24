#!/usr/bin/env python3
"""The AND gate from a carry, and the reduction that is built on it, on 64-bit blocks.
The permutation and the function f are toys: this tests identities, not security."""
import random
from itertools import product

N = 64
MOD = 2**N
SEED_BITS = 3
MULTIPLIER = 0x9E3779B97F4A7C15
MULTIPLIER_INVERSE = pow(MULTIPLIER, -1, MOD)
rng = random.Random(1)


def P(x):
    for _ in range(3):
        x = (x ^ x >> N // 2) * MULTIPLIER % MOD
    return x


def P_inverse(x):
    for _ in range(3):
        x = x * MULTIPLIER_INVERSE % MOD
        x ^= x >> N // 2
    return x


def circuit(z, u, i, xor, and_):
    """g_i(z, u) = f_z(u) z_i, on any kind of wire. The wire z[0] carries the constant 1."""
    t = [xor(z[h + 1], z[0]) if u >> h & 1 else z[h + 1] for h in range(SEED_BITS)]
    return and_(xor(t[0], and_(t[1], t[2])), z[i])


POSITIONS = list(product(range(SEED_BITS + 1), range(N)))


def decrypt(X, ciphertext):
    """The secret-key scheme. It works on masks and never sees the seed z or the key k'."""
    parts, bit = ciphertext
    for (i, j), (u, public, a) in zip(POSITIONS, parts):
        gates = iter(public)

        def and_(K1, K2):
            rho = next(gates)
            Y = (P(rho[0] ^ K1) + P(rho[1] ^ K2) - P(rho[2] ^ K1 ^ K2)) % MOD
            return P_inverse((rho[3] + Y // 2) % MOD)

        mask = circuit(X, u, i, lambda K1, K2: K1 ^ K2, and_)
        bit ^= (mask ^ a * X[i]) >> j & 1
    return bit


def encrypt_zero_without_key(seed, known_pair):
    """The reduction. It works on wires (bit, label) and never sees k or k'."""
    def xor(w1, w2):
        return w1[0] ^ w2[0], w1[1] ^ w2[1]

    def and_(w1, w2):
        wires = w1, w2, xor(w1, w2)
        bits = [b for b, _ in wires] + [w1[0] & w2[0]]
        x, y = zip(*(known_pair() for _ in bits))
        y = [y[h] if b else P(x[h]) for h, b in enumerate(bits)]
        Y = (y[0] + y[1] - y[2]) % MOD
        public.append([x[h] ^ wires[h][1] for h in range(3)] + [(y[3] - Y // 2) % MOD])
        return bits[3], x[3]

    parts, bit = [], 0
    for i, j in POSITIONS:
        u, public = rng.getrandbits(SEED_BITS), []
        _, label = circuit(seed, u, i, xor, and_)
        a = circuit([b for b, _ in seed], u, 0, int.__xor__, int.__and__)
        bit ^= (label ^ a * seed[i][1]) >> j & 1
        parts.append((u, public, a))
    return parts, bit


def trial(leading_zeros):
    k, k_prime = rng.getrandbits(N), rng.getrandbits(N - leading_zeros)

    def known_pair():
        x = rng.getrandbits(N)
        return x, (P(x ^ k) + k_prime) % MOD

    seed = [(1, 0)] + [(rng.getrandbits(1), rng.getrandbits(N)) for _ in range(SEED_BITS)]
    X = [label ^ b * k for b, label in seed]
    return decrypt(X, encrypt_zero_without_key(seed, known_pair)) == 0


if __name__ == "__main__":
    for zeros in (0, 8, 16):
        good = sum(trial(zeros) for _ in range(200))
        print(f"k' < 2^{N - zeros}: {good} of 200 ciphertexts made without the key decrypt to 0")
