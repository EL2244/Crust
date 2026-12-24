"""The lattice VRF, written from ../SPEC.md alone. Slow, and not constant time.

A vector over R is an int64 array of shape (elements, 256).
"""
import hashlib
from bisect import bisect_right
from functools import cache
from itertools import accumulate
from types import SimpleNamespace

import numpy as np
from mpmath import exp, floor, mp, mpf

mp.prec = 320

# Section 1: notation and parameters

J = 45045
PARAMETERS = dict(
    hash=(hashlib.shake_128, hashlib.shake_256, hashlib.shake_256),
    T=(128, 192, 256),
    ranks=((3, 4, 9, 36), (4, 6, 14, 48), (6, 8, 17, 63)),
    weight=(512, 512, 576),
    layer1=((2**15, 4, 6), (2**14, 4, 6), (2**16, 4, 7)),
    layer2=((2**20, 16, 4), (2**22, 16, 4), (2**23, 32, 4)),
    lam=((5, 10), (4, 14), (7, 19)),
    delta=((24, 48), (24, 84), (36, 100)),
    q=(2**48 - 5 * 2**27 + 1, 2**52 - 15 * 2**29 + 1, 2**52 - 15 * 2**29 + 1),
    Delta=(2**25, 2**27, 2**27),
    radices=((4, 4, 4, 2), (4, 4, 4, 4), (4, 4, 4, 4)),
    binding=(8, 10, 13), cell=(3, 4, 4), logQ=(200, 256, 328),
    m=(4, 8, 8), beta=(34, 25, 33), G=(2**13, 2**15, 2**15),
    var=(1450, 2188, 1830), kappa=(230, 370, 322), Z=(190, 234, 214),
    mu=(1 + 2**-7, 1 + 2**-8, 1 + 2**-8),
    body=(852, 1256, 1672), longest=(99, 254, 326),
    pk_bytes=(323328, 671232, 859136), coin=(16, 16, 16))
# The set of ../proofs.md, section 9, is category 1 with these changes. Gauss and the walk read coin bytes.
TIGHT = dict(ranks=(3, 4, 9, 44), logQ=224, longest=111, pk_bytes=347904, coin=20)
HINT = (31135, 27894, 24729, 21684, 18801, 16114, 13648, 11420, 9437, 7701, 6205, 4934, 3872, 2999,
        2291, 1726, 1283, 941, 680, 485, 341, 236, 161, 108, 72, 47, 30, 19, 12, 7, 5, 3)
HINT_TABLES = [(0, 2**16 - f, 2**16) for f in HINT]


class Refused(Exception):
    """The verifier refuses, or the prover drops an attempt. The argument names the check."""


def need(condition, check):
    if not np.all(condition):
        raise Refused(check)


@cache
def parameters(category, tight=False):
    P = SimpleNamespace(category=category,
                        **{k: v[(1, 3, 5).index(category)] for k, v in PARAMETERS.items()} | (TIGHT if tight else {}))
    P.n = [*P.ranks[:2], *[P.ranks[2]] * 4, P.ranks[3]]
    P.Q, P.p = 2**P.logQ, (P.q - 1) // P.Delta
    P.modulus = dict(enumerate([P.layer1[0], P.layer2[0]] + [P.q] * 5, 1))
    P.base = {1: P.layer1[1], 2: P.layer2[1]}
    P.blocks = dict(enumerate([P.layer1[2], P.layer2[2], *P.radices], 1))
    P.rows = {i: P.blocks[i] * P.n[i] for i in range(1, 7)} | {7: P.binding}
    P.bits = {i: (q - 1).bit_length() for i, q in P.modulus.items()}
    P.A = {i: matrix(P, i, xof(P, 0, le(i, 1))) for i in range(1, 7)}
    P.Fc, P.Fz = coder_table(mpf(P.var) / P.kappa, 8), coder_table(mpf(P.var), P.Z)
    P.Gc, P.Gz = gauss_table(mpf(P.var) / (4 * P.kappa), P.coin), gauss_table(mpf(P.var), P.coin)
    return P


def le(a, n):
    return int(a).to_bytes(n, "little")


def integer(data):
    return int.from_bytes(data, "little")


def pack(L, numbers):
    groups = (numbers[i:i + 8] for i in range(0, len(numbers), 8))
    return b"".join(le(sum(int(a) << L * i for i, a in enumerate(g)), len(g) * L // 8) for g in groups)


def unpack(L, data):
    groups = (data[i:i + L] for i in range(0, len(data), L))
    return [integer(g) >> i & 2**L - 1 for g in groups for i in range(0, 8 * len(g), L)]


def shift(f, j):
    """X^j f, for 0 <= j < 256."""
    return np.concatenate([-f[..., 256 - j:], f[..., :256 - j]], axis=-1)


class Matrix:
    """A matrix over R mod q. Products use a floating-point FFT on 13-bit limbs, with the rounding checked."""
    TWIST = np.exp(1j * np.pi * np.arange(128) / 256)

    def __init__(self, A, q):
        self.q, self.limbs = q, self.spectra(A, -(-(q - 1).bit_length() // 13))

    def spectra(self, a, count):
        limbs = [a >> 13 * k & 8191 for k in range(count - 1)] + [a >> 13 * (count - 1)]
        return [np.fft.fft((f[..., :128] + 1j * f[..., 128:]) * self.TWIST).transpose(2, 0, 1).copy()
                for f in limbs]

    def times(self, vectors):
        """The product with each of several vectors."""
        if len(vectors) > 8:
            return np.concatenate([self.times(vectors[i:i + 8]) for i in range(0, len(vectors), 8)])
        assert abs(vectors).max() < 2**26
        z, total = self.spectra(vectors.transpose(1, 0, 2), 2), 0
        for k in reversed(range(len(self.limbs) + 1)):
            f = sum(a @ z[k - i] for i, a in enumerate(self.limbs) if 0 <= k - i < 2)
            f = np.fft.ifft(f.transpose(2, 1, 0).copy()) * self.TWIST.conj()
            f = np.concatenate([f.real, f.imag], axis=-1)
            whole = np.rint(f)
            assert abs(f - whole).max() < 0.05
            total = (total * 128 % self.q * 64 + whole.astype(np.int64)) % self.q
        return total


# Section 2: streams

class Stream:
    def __init__(self, sponge):
        self.sponge, self.buffer, self.at = sponge, b"", 0

    def read(self, n):
        self.at += n
        if self.at > len(self.buffer):
            self.buffer = self.sponge.digest(self.at * 5 // 4 + 4096)
        return self.buffer[self.at - n:self.at]

    def integers(self, size, count):
        data = self.read(size * count)
        return [integer(data[i:i + size]) for i in range(0, len(data), size)]

    def uniform(self, M, count):
        L, out = (M - 1).bit_length(), []
        while len(out) < count:
            out += [a for u in self.integers((L + 7) // 8, count - len(out)) if (a := u % 2**L) < M]
        return out

    def ternary(self, elements):
        return np.reshape(self.uniform(255, 256 * elements), (-1, 256)) % 3 - 1

    def fixed_weight(self, w, elements):
        out = []
        for i in range(256 * elements, 0, -1):
            u = integer(self.read(24))
            out.append((-1)**(u % 2) if u // 2 * i >> 191 < w else 0)
            w -= abs(out[-1])
        return np.reshape(out, (-1, 256))

    def gauss(self, theta, count, coin):
        rising = theta[::-1]
        return np.array([(-1)**(u % 2) * (len(theta) - bisect_right(rising, u // 2))
                         for u in self.integers(coin, count)])


def xof(P, tag, data):
    return Stream(P.hash(b"FanOutVRF" + le(P.category, 1) + le(tag, 1) + data))


# Section 3: keys

def matrix(P, i, stream):
    return np.reshape(stream.uniform(P.modulus[i], P.rows[i] * P.n[i - 1] * 256), (P.rows[i], -1, 256))


def part(f, a, tau, r):
    return np.roll(f, -a * tau, axis=-1) * (np.arange(256) // tau % r == 0)


class PublicKey:
    """Parses a key, which is step 1 of Verify."""

    def __init__(self, P, pk):
        need(len(pk) == P.pk_bytes, "key length")
        self.P, self.bytes, self.sponge = P, pk, xof(P, 3, pk).sponge
        self.layer, at = {}, 0
        for i in range(1, 8):
            size = 32 * P.rows[i] * P.bits[i]
            t = np.reshape(unpack(P.bits[i], pk[at:at + size]), (-1, 1, 256))
            need(t < P.modulus[i], "key range")
            A = P.A[i] if i < 7 else matrix(P, 7, xof(P, 2, pk[:at]))
            self.layer[i] = Matrix(np.concatenate([t, A], axis=1), P.modulus[i])
            at += size
        assert at == len(pk)

    def phi(self, i, cs, zs):
        """c t_i + A_i z mod q_i, for several pairs (c, z)."""
        return self.layer[i].times(np.concatenate([cs[:, None], zs], axis=1))


def secrets(P, seed):
    stream = xof(P, 1, seed)
    s = [stream.fixed_weight(P.weight, P.n[0])] + [stream.ternary(n) for n in P.n[1:]]
    return s, {i: stream.ternary(P.rows[i]) for i in range(1, 8)}


def key_layer(P, i, s, e, earlier):
    """The coefficients of t_i, given the encodings of the earlier layers."""
    q = P.modulus[i]
    if i <= 2:
        M = np.concatenate([q // P.base[i]**d * s[i] for d in range(1, P.blocks[i] + 1)])
    elif i <= 6:
        M = np.concatenate([P.Delta * part(s[i], a, 4**(i - 3), P.blocks[i]) for a in range(P.blocks[i])])
    else:
        M = 0
    A = P.A[i] if i < 7 else matrix(P, 7, xof(P, 2, earlier))
    return ((M + e[i] - Matrix(A, q).times(s[i - 1][None])[0]) % q).ravel()


def keygen(P, seed):
    need(len(seed) == 32, "seed length")
    s, e = secrets(P, seed)
    pk = b""
    for i in range(1, 8):
        pk += pack(P.bits[i], key_layer(P, i, s, e, pk))
    return SimpleNamespace(seed=seed, s=s, e=e, pk=PublicKey(P, pk))


# Section 4: the function and the claim

class Input:
    """H, Dot and Out for one key and one input."""

    def __init__(self, pk, x):
        self.pk, self.P, self.x = pk, pk.P, x
        P = pk.P
        # Q is a power of 256, so Uniform(Q) never repeats. Row k of b holds byte k of each coefficient.
        b = np.frombuffer(self.H(0).read(P.n[6] * 32 * P.logQ), np.uint8)
        b = b.reshape(P.n[6], 256, -1).transpose(2, 0, 1).astype(float)
        n = np.arange(256)
        self.b = [(b[..., (k - n) % 256] * np.where(n <= k, 1, -1)).reshape(len(b), -1) for k in range(P.m)]

    def H(self, tag, data=b""):
        sponge = self.pk.sponge.copy()
        sponge.update(le(len(self.x), 8) + self.x + le(tag, 1) + data)
        return Stream(sponge)

    def dot(self, zs):
        """Dot of several vectors. The sums stay below 2^(8 + 26 + 14), so doubles are exact."""
        z = zs.reshape(len(zs), -1).astype(float)
        sums = np.stack([z @ b.T for b in self.b], axis=1).astype(np.int64).tolist()
        return [[sum(a << 8 * k for k, a in enumerate(one)) % self.P.Q for one in row] for row in sums]

    def out(self, w):
        P = self.P
        return self.H(2, pack(P.beta, [2**P.beta * (J * a % P.Q) // P.Q for a in w])).read(32)


def evaluate(sk, x):
    X = Input(sk.pk, x)
    return X.out(X.dot(sk.s[6][None])[0])


def centres(P, claim):
    places = 8 * len(claim) // P.m
    U = P.Q >> places
    return U, [a * U + U // 2 for a in unpack(places, claim)]


def clear(P, claim):
    U, v = centres(P, claim)
    return all(2**P.beta * J * (a - P.G * U) // P.Q == 2**P.beta * J * (a + P.G * U) // P.Q for a in v)


def claim_of(P, w, n):
    places = 8 * n // P.m
    return pack(places, [a // (P.Q >> places) for a in w])


def shortest_claim(P, w):
    for n in range(1, P.longest + 1):
        if clear(P, claim := claim_of(P, w, n)):
            return claim
    raise Refused("no clear claim")


# Section 5: expansion

def stretch(pk, c, z, cut):
    """cut(i, k, u, W) is call number k of Cut in layer i, on the whole vector u."""
    P = pk.P
    for i in 1, 2:
        q, B, digits = P.modulus[i], P.base[i], P.blocks[i]
        y = 0
        for d, phi in enumerate(np.split(pk.phi(i, c[None], z[None])[0], digits), 1):
            y = y + B**(d - 1) * (cut(i, d - 1, (phi - q // B**d * y) % q, q // B) % B)
        z = y - B**digits * cut(i, digits, y, B**digits)
    return z


def cut_with_masks(masks):
    return lambda i, k, u, W: (u - masks[i - 1][k * len(u):(k + 1) * len(u)]) // W


def buckets(P, i, u, W):
    """Each coefficient's bucket, and the direction in which its hint acts."""
    rho = u % W
    return np.minimum(rho, W - 1 - rho) // P.delta[i - 1], np.where(rho < W // 2, -1, 1)


def keeps(a, h, W):
    need((h <= a) & (a < W - h), "guard")


def fan(pk, c, z, guard=False):
    P, zs = pk.P, z[None]
    h = lambda tau: (c % 2).reshape(-1, tau).sum(axis=0)[:, None, None]
    for i in range(3, 7):
        tau, r = 4**(i - 3), P.blocks[i]
        cs = np.zeros((tau, 256), np.int64)
        for j in range(tau):
            cs[j, ::tau] = c[j::tau]
        phi = pk.phi(i, cs, zs)
        # Coefficient (g r + d) tau + k of block a of vector j becomes (g r + a) tau + k of vector j + d tau.
        zeta = (phi // P.Delta).reshape(tau, r, P.n[i], -1, r, tau)
        zs = np.einsum("jalgdk->djlgak", zeta).reshape(r * tau, P.n[i], 256)
        if guard:
            keeps(phi % P.Delta, h(tau), P.Delta)
            keeps(zs, h(r * tau), P.p)
    return zs[:P.T]


def first_message(X, claim, c, zs, guard=False):
    P = X.P
    U, v = centres(P, claim)
    cs = np.zeros((P.T, 256), np.int64)
    cs[:, 0] = c[:P.T]
    phi = X.pk.phi(7, cs, zs)
    psi = [(cj, (a - cj * b) % P.Q) for cj, row in zip(c.tolist(), X.dot(zs)) for a, b in zip(row, v)]
    if guard:
        keeps(phi % P.Delta, c[:P.T, None, None] % 2, P.Delta)
        for cj, a in psi:
            keeps(a % (P.G * U), cj % 2 * U // 2, P.G * U)
    binding = (phi // P.Delta).astype("<u8").ravel().view(np.uint8).reshape(-1, 8)[:, :P.cell].tobytes()
    return le(len(claim), 2) + claim + binding + b"".join(le(a - a % (P.G * U), P.logQ // 8) for _, a in psi)


def challenge(X, message):
    data = X.H(1, message).read(X.P.T // 8)
    return [data[j // 8] >> j % 8 & 1 for j in range(X.P.T)]


# Section 6: verification

def coder_shares(nu, C):
    g = [exp(-s * s / (2 * nu)) for s in range(-C, C + 1)]
    total = sum(g)
    return [(2**16 - 2 * C - 1) * a / total for a in g]


def coder_table(nu, C):
    f = [1 + int(floor(a)) for a in coder_shares(nu, C)]
    f[C] += 2**16 - sum(f)
    return [0, *accumulate(f)]


def decode(pk, body):
    """Steps 3 and 4 of Verify. Returns c, z and the result of Stretch."""
    P, M = pk.P, integer(body)

    def read(F):
        nonlocal M
        low = M & 65535
        s = bisect_right(F, low) - 1
        M = (M >> 16) * (F[s + 1] - F[s]) + low - F[s]
        return s

    def cut(i, k, u, W):
        bucket, direction = buckets(P, i, u, W)
        hint = np.zeros_like(u)
        hint[bucket < 32] = [read(HINT_TABLES[b]) for b in bucket[bucket < 32]]
        return u // W + direction * hint

    c = np.array([read(P.Fc) - 8 for _ in range(P.T)] + [0] * (256 - P.T))
    z = np.reshape([read(P.Fz) - P.Z for _ in range(256 * P.n[0])], (-1, 256))
    stretched = stretch(pk, c, z, cut)
    need(M == 0, "coder")
    return c, z, stretched


def verify(pk, x, proof):
    """The output, for a parsed PublicKey. Raises Refused otherwise."""
    P = pk.P
    body, claim = proof[:P.body], proof[P.body:]
    need(1 <= len(claim) <= P.longest, "claim length")
    need(clear(P, claim), "not clear")
    c, _, z = decode(pk, body)
    X = Input(pk, x)
    need(c[:P.T] % 2 == challenge(X, first_message(X, claim, c, fan(pk, c, z))), "challenge")
    return X.out(centres(P, claim)[1])


# Section 7: proving. A state is one vector over R: c, then z, then the masks.

def gauss_table(nu, coin):
    g = [exp(-y * y / (2 * nu)) for y in range(int(22 * nu**0.5) + 3)]
    total = 2 * sum(g) - 1
    tails = list(accumulate(g[:0:-1]))[::-1]
    return [theta for a in tails if (theta := int(floor(256**coin * a / total)))]


def split(P, y):
    c, z, m1, m2 = np.split(y, list(accumulate([1, P.n[0], P.rows[1] + P.n[1]])))
    return c[0], z, (m1, m2)


def draw(P, stream):
    y = [2 * stream.gauss(P.Gc, P.T, P.coin), np.zeros(256 - P.T, np.int64), stream.gauss(P.Gz, 256 * P.n[0], P.coin)]
    for i in 1, 2:
        terms = stream.gauss(P.Gz, 512 * (P.rows[i] + P.n[i]), P.coin)
        y.append(terms[::2] + P.lam[i - 1] * terms[1::2])
    return np.concatenate(y).reshape(-1, 256)


def expand(X, claim, y, guard=False):
    c, z, masks = split(X.P, y)
    return first_message(X, claim, c, fan(X.pk, c, stretch(X.pk, c, z, cut_with_masks(masks)), guard), guard)


def walk(sk, y, bits, stream):
    P = sk.pk.P
    L1, L2 = (1 + a * a for a in P.lam)
    S = mpf(P.var * L1 * L2)
    V = np.concatenate([np.eye(1, 256, dtype=np.int64), sk.s[0], sk.e[1], sk.s[1], sk.e[2], sk.s[2]])
    weights = np.repeat([P.kappa * L1 * L2, L1 * L2, L2, L1],
                        [1, P.n[0], P.rows[1] + P.n[1], P.rows[2] + P.n[2]])[:, None]
    N = int((weights * V * V).sum())
    for j, bit in enumerate(bits):
        u = integer(stream.read(P.coin)) * mpf(P.mu) / 256**P.coin
        if not bit:
            continue
        step = shift(V, j)
        I = int((weights * y * step).sum())
        g = lambda n: exp(-(n * n * N + 2 * n * abs(I)) / (2 * S))
        away = sum(g(n) - g(n + 1) for n in range(1, 24, 2))
        back = sum(g(-n) - g(-n - 1) for n in range(1, 24, 2)) if -N <= I < N else 1 - away
        need(u < away + back, "walk")
        y = y + (1 if I >= 0 else -1) * (1 if u < away else -1) * step
    return y


def symbols(pk, y):
    """The pairs (table, place of the symbol in it), in the verifier's order."""
    P = pk.P
    c, z, masks = split(P, y)
    out = [(P.Fc, s + 8) for s in c[:P.T].tolist()] + [(P.Fz, s + P.Z) for s in z.ravel().tolist()]

    def cut(i, k, u, W):
        wanted = cut_with_masks(masks)(i, k, u, W)
        bucket, direction = buckets(P, i, u, W)
        hint = (wanted - u // W) * direction
        need((hint == 0) | (hint == 1) & (bucket < 32), "code")
        out.extend((HINT_TABLES[b], s) for b, s in zip(bucket[bucket < 32], hint[bucket < 32].tolist()))
        return wanted

    stretch(pk, c, z, cut)
    return out


def encode(P, pairs, M=0):
    for F, s in reversed(pairs):
        high, low = divmod(M, F[s + 1] - F[s])
        M = high * 2**16 + low + F[s]
    need(M < 256**P.body, "code")
    return le(M, P.body)


def prove(sk, x, rnd, dropped=None, claim=None):
    """The list dropped gets the reason for each dropped attempt. Only tests pass a claim of their own."""
    need(len(rnd) == 32, "rnd length")
    P, X = sk.pk.P, Input(sk.pk, x)
    claim = claim or shortest_claim(P, X.dot(sk.s[6][None])[0])
    for a in range(4096):
        stream = X.H(3, sk.seed + rnd + le(a, 2))
        try:
            y = draw(P, stream)
            y = walk(sk, y, challenge(X, expand(X, claim, y)), stream)
            c, z, _ = split(P, y)
            need(abs(c).max() <= 8 and abs(z).max() <= P.Z, "bound")
            expand(X, claim, y, guard=True)
            return encode(P, symbols(sk.pk, y)) + claim
        except Refused as reason:
            if dropped is not None:
                dropped.append(str(reason))
    raise Refused("no attempt succeeded")
