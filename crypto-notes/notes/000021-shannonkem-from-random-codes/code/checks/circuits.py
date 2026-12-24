"""Circuit sizes, in integer arithmetic with the cost of a hash query rounded up."""

from math import ceil, log2
from sets import TRIES, agree, h, sets, up

cdiv = lambda a, b: -(-a // b)
GS = lambda s, t: t * (4 * s.k + 63 * t + 64402)  # Gamma_S(t)


def encrypt(s):  # Gamma_S(t_B), Gamma_E, Q_0, Q_E; without the chain
    g, q = GS(s, s.tb), s.lb * s.tb // 17 + s.lb + s.R + 3
    return (
        g,
        s.lb * (g + s.k * (2 * s.tb + 2) + s.la * (2 * s.k + 23) + 42) + 2,
        q,
        s.lb * (s.tb + 1) * cdiv(s.k + s.la, 1088) + q,
    )


LINK = 208  # gates of the chain for each of its queries
C1, C2 = (tuple(cdiv(encrypt(s)[j] + y * s.kappa, 2**x) for s in sets()) for j, x, y in ((1, 30, LINK), (3, 16, 1)))
KEC = 24 * 6400 + 1088  # one evaluation of Keccak-f and the addition of one block of input


def keygen(s):  # key generation without the matrix, and with it
    y = (
        (TRIES * cdiv(s.la * s.ta, 17) + 1) * ceil(h)
        + TRIES * (23400 + 63 * s.ta + 2**14) * s.la * s.ta
        + 64 * s.k * s.la * s.ta
    )
    return y, y + s.k * cdiv(s.k + s.la, 1088) * ceil(h)


LE = tuple((KEC * (s.t19 + s.t24) + 2**11).bit_length() for s in sets())  # lg e
LK = 40, 42, 43  # lg c_K


def naf(n):  # number of nonzero digits of the non-adjacent form
    w = 0
    while n:
        if n & 1:
            n -= 2 - (n & 3)
            w += 1
        n >>= 1
    return w


def products(s, t):  # gates for the ranks of one secret vector
    g = t // 8
    return sum(6 * (naf(2 * s.k - j) - 1) * (64 * (8 if j // 8 < g - 1 else 8 + t % 8) + 20) for j in range(t))


def costs(s):
    k, ta, tb, la, lb, R, b, L, i = s.k, s.ta, s.tb, s.la, s.lb, s.R, s.b, s.L, s.i
    h1, h2 = s.up['h'], s.low['h']
    s.c1, s.c2, s.e, s.cK = C1[i], C2[i], 2 ** LE[i], 2 ** LK[i]
    s.ns, s.J, s.kp = lb * L, cdiv(k + la, 1088), k + la
    J = s.J
    s.KA, s.KK, s.KB, s.N0 = (k + s.ns) * J, TRIES * cdiv(la * ta, 17) + 1, s.ns // 8 + R, lb * s.kp * (tb + 1)
    assert k % 128 == 0 and s.ns % 64 == 0
    assert (
        b == 8
        and 2 * k < 2**19
        and k + s.ns < 2**19
        and s.KK < 2**19
        and s.B <= 2**20
        and s.o < 256
        and s.c < 64
        and la <= 128
        and lb <= 128
        and (h1, h2) == (8, 16)
        and s.ns < 2**15
        and ta <= tb
    )
    # The sampler.
    assert (
        all(products(s, t) <= 23400 * t for t in (ta, tb))
        and max(naf(2 * k - j) for j in range(tb)) <= 10
        and 40960 + 42 + 23400 <= 64402
        and 32 * 107 + 42 == 3466
    )
    # Encryption, with the message code and the chain.
    s.GS, s.GE, s.Q0, s.QE = encrypt(s)
    s.nb = lb * tb // 17 + 3
    assert 273 + 8 * lb * tb <= 136 * s.nb
    GM = 6932 * R
    s.GC = 2 * R * (s.up['K'] * h1**2 + s.low['K'] * h2**2) + GM + 6 * R * (h1**2 + h2**2) + 384 * lb + 2
    assert (
        s.GC <= 2**19
        and s.GE + LINK * s.kappa <= s.c1 * 2**30
        and s.QE + s.kappa <= s.c2 * 2**16
        and max(la * k, 8 * s.ct) < 2**25 - 2**10
    )
    # The hashes of the public key and the ciphertext.
    s.bpk, s.bct = s.t19, s.t24
    s.e0 = KEC * (s.bpk + s.bct)
    assert s.e0 + 2**11 < s.e <= 2**33
    # Key generation.
    other, total = keygen(s)
    assert other + 2**33 <= s.cK // 4
    assert total + 2**33 <= s.cK and TRIES == 100 and J < 2**8 and (2 * k + 2 * la * ta) * (k + 21) <= 64 * k * la * ta
    assert 3 * (la + 21) + 17 * la + 2400 + 900 + 4 * la + 19 + 14 * la + 8 * la + 1 + 63 + 2**10 < 2**14 and (
        s.bpk,
        s.bct,
    ) == tuple(8 * ((cdiv(8 * x, 512) + 1) // 17 + 1) + y for x, y in ((s.pk, 4), (s.ct, 5)))


if __name__ == '__main__':
    S = sets()
    lg = lambda x: up(log2(x), 2)
    for s in S:
        costs(s)
    agree("J, n_s, K_B, K_A, K'_A, Q_0", [(s.J, s.ns, s.KB, s.KA, s.KK, s.Q0) for s in S])
    agree('c_1, c_2', zip(C1, C2))
    agree('Gamma_E / 2^30, Q_E / 2^16', [(up(s.GE / 2**30, 2), up(s.QE / 2**16, 2)) for s in S])
    agree('lg of Gamma_C, Gamma_S', [(lg(s.GC), lg(s.GS)) for s in S])
    agree('blocks for pkh, digest; lg of gates', [(s.bpk, s.bct, lg(s.e0 + 514)) for s in S])
    agree('lg of c_K, e', zip(LK, LE))
