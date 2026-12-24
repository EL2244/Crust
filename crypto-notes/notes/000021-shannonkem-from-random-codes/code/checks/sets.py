"""The three parameter sets, and helpers that the other scripts share."""

import os
from fractions import Fraction
from math import ceil, floor, lgamma, log, log2, pi

if not __debug__:
    raise SystemExit('the checks are assertions, which python -O removes')

HERE = os.path.dirname(os.path.abspath(__file__))
POLY = {8: 27, 16: 43}  # pi_l, for fields with 2^8 and 2^16 elements
h, hd = 2**17.2, 2**7.6  # gates and layers of a hash query
w = 1088  # bits in a block of hash output
VARPI, TRIES = 0.99, 100  # lower bound on the pass rate of the overlap test; number of candidates


def read(name):
    with open(os.path.join(HERE, name)) as f:
        return f.read()


def fields(name):
    """The words of each line of a file, without comments."""
    return [l.split() for l in read(name).splitlines() if l.strip() and l[0] != '#']


class Set:
    """Letters are those of the paper: ta, tb, la, lb are t_A, t_B, l_A, l_B, and cr is c_r. Sizes are in bytes."""

    def __init__(s, i):
        f = fields('sets/family.txt')[i]
        s.i, s.name = i, f[0]
        s.id, s.lg_kappa, s.kb = int(f[1], 0), int(f[2]), int(f[3])
        s.kappa = 2**s.lg_kappa
        s.fail1, s.failU, s.failbar, s.eps = map(int, f[4:8])  # checked by failures.py
        r = [list(map(int, l)) for l in fields('sets/%s.set' % s.name)]
        s.k, s.ta, s.tb, s.la, s.lb, s.m, s.R, s.b = r.pop(0)
        s.n, s.L = 2 * s.k, 2**s.b
        s.G = s.lb // s.R  # components in an inner block
        s.M = s.G * s.la  # its noisy bits
        levels = []
        for _ in (1, 2):
            d = dict(zip('h K lo clip s eta most'.split(), r.pop(0)))
            d['poly'] = POLY[d['h']]
            d['C'] = [[x for x in r.pop(0) if x] for _ in range(d['K'])]
            while not d['C'][-1]:
                d['C'].pop()
            levels.append(d)
        s.up, s.low = levels  # levels 1 and 2 of the message code
        assert r.pop(0) == [3]
        s.cls = [(q[0] + 2 * s.k + s.la * s.ta, q[2], q[3]) for q in r]  # the three classes of keys
        s.B, s.o, s.c = s.cls[2]  # B_1, B_2, B_3 of the overlap test
        s.m0 = (192, 256, 320)[i]  # -lg of the bound on the rare events of an implementation
        s.pk = 40 + s.la * s.k // 8
        s.ct = 264 + s.lb * s.k // 8 + -(-s.la * s.lb // 8)
        # blocks of SHAKE256 for the hashes of a public key and of a ciphertext
        s.t19, s.t24 = [
            8 * ((8 + 8 * -(-n // 64)) // 136 + 1) + (520 + x) // 136 + 1 for n, x in ((s.pk, 0), (s.ct, 64))
        ]
        s.lam, s.beta, s.eta = (143, 207, 272)[i], (83, 116, 148.5)[i], (157, 221, 285)[i]  # key search on AES
        s.cr = (216, 277, 341)[i]
        s.r = s.k + s.la + s.cr


def sets():
    return [Set(i) for i in range(3)]


def lgC(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def baseline(n, r, t):
    """lg of the iterations that Prange's algorithm needs for success probability 1/2."""
    return lgC(n, t) - lgC(r, t) + log2(log(2))


def quantum_baseline(n, r, t):
    """lg of the gate-depth product of Grover search on it, at one gate and one layer for an iteration."""
    return lgC(n, t) - lgC(r, t) + 2 * log2(pi / 8)


def fmt(x, d=1):
    return '%.*f' % (d, x)


def up(x, d=1):
    return fmt(ceil(x * 10**d - 1e-9) / 10**d, d)


def down(x, d=0):
    return fmt(floor(x * 10**d + 1e-9) / 10**d, d)


PRINTED = {
    name.strip(): [x.strip() for x in values]
    for name, *values in (l.split('|') for l in read('printed.txt').splitlines() if l.strip() and l[0] != '#')
}


def printed(name, s):
    """The numbers that printed.txt lists under this name for the set s, exactly."""
    x = [int(y) if y.denominator == 1 else y for y in map(Fraction, PRINTED[name][s.i].split())]
    return x[0] if len(x) == 1 else x


def agree(name, values):
    """Asserts that the computed values, one for each set, are those of printed.txt."""
    values = [' '.join(map(str, x)) if isinstance(x, (tuple, list)) else str(x) for x in values]
    assert values == PRINTED[name], (name, values)
