"""The conditions on the parameters, the sizes, the numbers of test patterns, and the worked examples of the specification."""

from collections import Counter
from functools import reduce
from hashlib import shake_256
from itertools import combinations, product
from math import comb, exp, log2
from sets import agree, down, lgC, sets


def irreducible(f):
    def rem(a, b):
        while a.bit_length() >= b.bit_length():
            a ^= b << a.bit_length() - b.bit_length()
        return a

    return all(rem(f, g) for g in range(2, 1 << (f.bit_length() + 1) // 2))


def patterns(R, X):
    """number of allowed patterns; i < j are the places of the first two altered blocks"""
    e = R - X['K']
    N = comb(R, e)
    for n, row in enumerate(X['C'], 1):
        cost = Counter()
        for ls in product(range(1, X['most'] + 1), repeat=n):
            cost[sum(ls) + X['eta'] * max(ls)] += 2 ** (sum(ls) - n)
        for i, j in combinations(range(R), 2):
            x = 2 * (X['K'] - n) + 1 - i - j
            if 0 <= x < len(row):
                N += comb(R - 1 - j, e + n - 2) * comb(e + n, n) * sum(v for c, v in cost.items() if c <= row[x])
    return N


def ranks(n, t, b):
    """the sampler on 8t bytes"""
    out = []
    for i in range(t // 8):
        g = 8 + (t % 8 if i == t // 8 - 1 else 0)
        x = int.from_bytes(b[64 * i : 64 * i + 8 * g], 'little')
        for j in range(8 * i, 8 * i + g):
            q, x = divmod(x * (n - j), 2 ** (64 * g))
            out.append(q)
    return out


xof = lambda d, s, n: shake_256(bytes([d]) + s).digest(n)
row = lambda K, i, n: xof(26, K + i.to_bytes(4, 'little'), n)


def mul(x, y, X):
    z = 0
    for j in range(X['h'] - 1, -1, -1):
        z = z << 1 ^ (z >> X['h'] - 1) * (1 << X['h'] | X['poly']) ^ (y >> j & 1) * x
    return z


def value(p, x, X):
    return reduce(lambda z, c: mul(z, x, X) ^ c, p[::-1], 0)


point = lambda s, i: value([i >> j & 1 for j in range(8)], 0x41CD, s.low)
slots = lambda s, r: [value(list(r.to_bytes(3, 'little')), j + 1, s.up) for j in range(s.G)]


def inner(s, msg, i, G):
    """point at level 2, symbols, multipliers, inner message"""
    x, P, f = int.from_bytes(msg, 'little'), [], []
    for X, e, g in zip((s.up, s.low), (i, point(s, i)), G):
        P.append(value([x >> X['h'] * j & 2 ** X['h'] - 1 for j in range(X['K'])], e, X))
        f.append(1 + g % (2 ** X['h'] - 1))
        x >>= X['h'] * X['K']
    return [point(s, i), *P, *f, mul(f[0], P[0], s.up) << s.low['h'] | mul(f[1], P[1], s.low)]


def chain(s, x):
    v, z = bytes(26), 0
    for j in range(s.kappa):
        y = xof(30, x + j.to_bytes(2, 'little') + v, 52)
        v = y[:26]
        z ^= int.from_bytes(y[26:], 'little')
    return z.to_bytes(26, 'little')


def mask(s, tag, j, alpha):
    """The last l_A bits of a mask."""
    n = j * s.L + alpha
    x = xof(18, bytes([s.id]) + tag[:80] + (n // 64 * 8 + n % 8).to_bytes(4, 'little'), 128)
    return (int.from_bytes(x[16 * (n // 8 % 8) :][:16], 'little') % 2**s.la).to_bytes(-(-s.la // 8), 'little')


def check(s):
    U, V, k, ta, tb, la, lb, m, L = s.up, s.low, s.k, s.ta, s.tb, s.la, s.lb, s.m, s.L
    # Lengths and ranges.
    assert (
        m % 8 == 0
        and k % 128 == 0
        and s.G == 6
        and s.G * s.R == lb
        and la <= 128
        and la * lb % 8 == 0
        and ta == tb
        and (L, U['h'], V['h']) == (256, 8, 16)
        and U['h'] * U['K'] + V['h'] * V['K'] == m
    )
    assert (
        s.M <= 768
        and U['lo'] == s.M // 8 < U['s'] <= U['clip'] <= s.M
        and U['K'] < V['K']
        and s.ct == 264 + -(-lb * (k + la) // 8)
    )
    assert (
        136 * -(-la * ta // 17) >= 8 * la * ta
        and 102 + m // 8 <= 102 + 264 // 8 < 136
        and s.kappa <= 2**16
        and 2 + 40 + 32 + 56 < 136
        and 40 + 232 == 2 * 136
        and 32 + 80 <= 200
        and 32 + 232 == 264
    )
    # Different slots read different masks, and the index of a row has at most 20 bits.
    N = s.lb * s.L
    at = {(n // 64 * 8 + n % 8, n // 8 % 8) for n in range(N)}
    assert len(at) == N and {n for n, _ in at} == set(range(N // 8))
    assert k + N <= 2**20
    # The moduli are the least irreducible ones, and the points of level 2 lie in a copy of the field with 256 elements.
    for X in (U, V):
        assert (
            X['poly'] == next(q for q in range(99) if irreducible(1 << X['h'] | q))
            and X['K'] <= s.R - 2
            and s.R <= 2 ** X['h']
            and all(c == sorted(c, reverse=True) for c in X['C'])
        )
    assert (
        value([s.up['poly'] + 256 >> j & 1 for j in range(9)], 0x41CD, s.low) == 0
        and s.up['poly'] == 0b11011
        and len({point(s, i) for i in range(256)}) == 256
    )
    assert all(mul(point(s, x), point(s, y), V) == point(s, mul(x, y, U)) for x in range(256) for y in (2, 3, 255))


def examples(s):
    seed, message = bytes([s.id, *range(40)]), bytes(range(s.m // 8))
    hexadecimal = lambda xs: [['%02x' % x for x in xs]]
    agree('example: row 1', [row(seed, 1, 16).hex()])
    b = ranks(s.n, s.ta, bytes(i % 256 for i in range(8 * s.ta)))
    agree('example: ranks b_0, b_1, b_8, b_9', [b[:2] + b[8:10]])
    agree('example: chain', [chain(s, seed + bytes(range(32)) + message)[:16].hex()])
    agree('example: mask', [mask(s, bytes(range(80)), 0, 77).hex()])
    agree('example: points 4, 8, 16', hexadecimal(point(s, i) for i in (4, 8, 16)))
    x = inner(s, message, 11, (0x07060504, 0x0B0A0908))
    agree('example: inner block', hexadecimal(x))
    agree('example: its slots', hexadecimal(slots(s, x[-1])))


if __name__ == '__main__':
    S = sets()
    for s in S:
        check(s)
    examples(S[0])
    agree('bytes of public key, ciphertext', [(s.pk, s.ct) for s in S])
    agree('test patterns at levels 1, 2', [(patterns(s.R, s.up), patterns(s.R, s.low)) for s in S])
    miss = lambda s: -log2(1.02 * s.la * 2 ** (lgC(s.k, s.ta) - lgC(s.n, s.ta)) + 2.001 * s.la * exp(-256))
    agree('-lg Pr[the weight check rejects a key]', [down(miss(s)) for s in S])
