"""A second implementation of the LWE component and of the combination, for the test vectors. It is not constant-time."""
import hashlib
import numpy as np

Q = 8191
#       pid: id, key bytes, n, l_A, blocks for a column, (t_0, t_1, t_2, t_3)
SETS = {0xc1: (0xb7, 32, 3072, 16, 47, (1916, 2856, 1162, 210)),
        0xc3: (0xb4, 32, 4096, 20, 62, (3069, 4078, 1045, 0)),
        0xc5: (0xb6, 48, 5120, 25, 77, (3836, 5100, 1304, 0)),
        0xc8: (0xb7, 32, 128, 16, 2, (80, 119, 48, 9)),  # the toy sets of the self-test
        0xc9: (0xb6, 48, 128, 25, 2, (80, 119, 48, 9))}
LB, HEAD = 16, 272  # the sender's secret vectors; bytes of salt and tag


def X(d, s, n):
    return hashlib.shake_256(bytes([d]) + s).digest(n)

def pack(numbers, bits):
    a = np.asarray(numbers, np.int64).ravel()
    return np.packbits((a[:, None] >> np.arange(bits) & 1).astype(np.uint8), bitorder='little').tobytes()

def unpack(s, bits):
    return np.unpackbits(np.frombuffer(s, np.uint8), bitorder='little').reshape(-1, bits).astype(np.int64) @ (1 << np.arange(bits))

def times(a, b):
    """A product of matrices. Floating point is exact here, since all sums stay under 2^53."""
    return (np.asarray(a, np.float64) @ np.asarray(b, np.float64)).astype(np.int64)

def middle(a):
    return (a >= 2048) & (a <= 6143)


class Lwe:
    """The LWE component, with the key pair of one seed."""

    def __init__(self, pid, sigma2):
        _, self.kb, self.n, self.la, self.blocks, counts = SETS[pid]
        self.pid, self.L = bytes([pid]), np.repeat(np.arange(4), counts)
        self.message_bytes, self.body_bytes = LB * self.la // 8, LB * (self.n + self.la) * 13 // 8
        secrets = X(53, self.pid + sigma2, 120)
        stream = X(48, self.pid + secrets[:80], 136 + 8 * self.n * self.la)
        self.zeta, self.seed = secrets[80:], stream[:40]
        self.At = np.array([self.column(j) for j in range(self.n)], np.float64)  # the transpose of A
        u, self.v = self.sample(stream[136:])
        self.y = (u + times(self.v, self.At)) % Q
        assert check_public_key(self.y)
        self.pk = self.seed + pack(self.y, 13)
        self.pkh = tree(51, self.pid, b'', self.pk, 64)

    def column(self, j):
        a = np.frombuffer(X(58, self.pid + self.seed + j.to_bytes(4, 'little'), 136 * self.blocks), '<u2') & 8191
        column, spares = a[:self.n], (x for x in a[self.n:] if x != Q)
        for p in np.flatnonzero(column == Q):
            column[p] = next(spares, 0)
        return column

    def sample(self, coins):
        """One secret vector for every 8n bytes, as the rows of two matrices."""
        r = np.frombuffer(coins, '<u4').astype(np.int64).reshape(-1, 2 * self.n)
        return np.hsplit((np.sort(r >> 2 << 2 | self.L, axis=-1) & 3) * (1 - 2 * (r & 1)), 2)

    def encrypt(self, salt, message):
        """The pre-key and the core ciphertext."""
        stream = X(49, self.pid + self.seed + salt + message, 272 + 8 * self.n * LB)
        x, w = self.sample(stream[272:])
        z = x + times(w, self.At.T)
        b = times(w, self.y.T).ravel() + 4096 * unpack(message, 1)
        return stream[:40], salt + stream[40:272] + pack(np.concatenate([z.ravel(), b]) % Q, 13)

    def decode(self, body):
        z, b = np.split(unpack(body, 13), [LB * self.n])
        return pack(middle((b - times(z.reshape(LB, self.n), self.v.T).ravel()) % Q), 1)

    def derive(self, pre_key, core):
        return X(52, self.pid + pre_key + core[:32] + tree(56, self.pid, self.pkh, core, 56), self.kb)

    def relabel(self, ct):
        return ct[:208] + bytes(a ^ b for a, b in zip(ct[208:HEAD], self.pkh)) + ct[HEAD:]

    def encaps(self, salt, message):
        pre_key, core = self.encrypt(salt, message)
        return self.relabel(core), self.derive(pre_key, core)

    def decaps(self, ct):
        """The key and the validity bit."""
        core = self.relabel(ct)
        pre_key, again = self.encrypt(core[:40], self.decode(core[HEAD:]))
        return self.derive(pre_key if again == core else self.zeta, core), again == core


def check_public_key(y):
    n, count = y.shape[1], middle(y).sum(1)
    return bool((y != Q).all() and (4 * count >= n).all() and (4 * count <= 3 * n).all())

def tree(d, pid, prefix, s, n):
    stripes = np.frombuffer(s + bytes(-len(s) % 64), np.uint8).reshape(-1, 8, 8)
    leaves = b''.join(X(d, pid + bytes([l + 1]) + bytes(5) + stripes[:, l].tobytes(), 64) for l in range(8))
    return X(d, pid + bytes(6) + prefix + leaves, n)


class Combination:
    """Everything outside the two components, for one hedging key. `inputs` is a list of two entropy inputs."""

    def __init__(self, pid, hedge):
        self.ids, self.kb = bytes([SETS[pid][0], pid]), SETS[pid][1]
        keys = X(33, self.ids + hedge, 96)
        self.h1, self.h2 = keys[:48], keys[48:]

    def coins(self, d, info, inputs):
        return b''.join(r[:40] + X(55, self.ids + bytes([d]) + info + self.h2 + r[40:], 48) for r in inputs)

    def sigma2(self, inputs):
        return X(57, self.ids + self.coins(57, self.ids, inputs), 48)

    def salt_and_message(self, lwe, inputs):
        s = X(54, lwe.pid + lwe.pkh + self.coins(54, lwe.pkh, inputs), 40 + lwe.message_bytes)
        return s[:40], s[40:]

    def check_value(self, pkh1, pk2):
        return X(56, self.ids + pkh1 + X(28, self.ids + pk2, 64), 32)

    def shared_key(self, pk2, ct1, ct2, k1, k2):
        hashed = hashlib.sha3_384(bytes([29]) + self.ids + X(28, self.ids + pk2, 64) + ct2).digest()
        return X(27, self.ids + k1 + k2 + ct1[:48 - self.kb] + hashed[:80 - self.kb], self.kb)
