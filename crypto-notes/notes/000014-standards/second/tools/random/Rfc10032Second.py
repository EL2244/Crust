#!/usr/bin/env python3
"""Rfc10032Second.py SEED COUNT: vectors on random inputs from Python's strings and integers. A block is an integer,
the S-box comes from logarithms, each lane runs by itself, and decryption is checked on what encryption gives."""
import functools, operator, random, sys
rng = random.Random(int(sys.argv[1]))
line = lambda op, args, *out: print("second." + op, *args, "=>", *out)
bits = lambda n: "".join(rng.choice("01") for _ in range(n))
hexa = lambda X: "x" + (f"{int(X, 2):0{len(X) // 4}x}" if X else "")
join = lambda blocks: "".join(f"{b:0128b}" for b in blocks)
cut = lambda X, n: [X[i:i + n] for i in range(0, len(X) - n + 1, n)]
ints = lambda X: [int(b, 2) for b in cut(X, 128)]
pad = lambda X, n: X + "0" * (-len(X) % n)
xor = lambda xs: functools.reduce(operator.xor, xs, 0)
show = lambda V: hexa(join(b for S in V for b in S))
lengths = lambda a, b: int.from_bytes(a.to_bytes(8, "little") + b.to_bytes(8, "little"), "big")
C0, C1 = 0x000101020305080d1522375990e97962, 0xdb3d18556dc22ff12011314273b528dd

double = lambda b: (b << 1 ^ (b >> 7) * 0x11b)
power = [1]
for _ in range(254):
    power.append(power[-1] ^ double(power[-1]))
inverse = {0: 0, **{b: power[-i % 255] for i, b in enumerate(power)}}
SBOX = [xor((inverse[b] * 257 >> 8 - i) & 255 for i in range(5)) ^ 0x63 for b in range(256)]

def round_(x, rk):
    s = [SBOX[b] for b in x.to_bytes(16, "big")]
    s = [s[5 * i % 16] for i in range(16)]
    s = [xor(s[c:c + 4]) ^ s[c + r] ^ double(s[c + r] ^ s[c + (r + 1) % 4]) for c in range(0, 16, 4) for r in range(4)]
    return int.from_bytes(bytes(s), "big") ^ rk

class Variant:
    def __init__(self, k, D):
        self.k, self.D, self.lanes, self.n = k, D, max(D, 1), 8 if k == 128 else 6
        self.R = (256 if k == 128 else 128) * self.lanes

    def step(self, S, *M):
        T = [round_(S[j - 1], S[j]) for j in range(self.n)]
        for j, m in zip((0, 4), M):
            T[j] ^= m
        return T

    def absorb(self, V, X):
        return [self.step(S, *ints(X)[i::self.lanes]) for i, S in enumerate(V)]

    def context(self, S, i):
        c = (i << 8 | self.lanes - 1) << 112
        return [b ^ c if j in (3, self.n - 1) else b for j, b in enumerate(S)]

    def init(self, key, nonce):
        (k0, *k1), (n0, *n1) = ints(key), ints(nonce)
        if self.k == 128:
            S, M = [k0 ^ n0, C1, C0, C1, k0 ^ n0, k0 ^ C0, k0 ^ C1, k0 ^ C0], [(n0, k0)] * 10
        else:
            k1, n1 = k1[0], n1[0]
            S, M = [k0 ^ n0, k1 ^ n1, C1, C0, k0 ^ C0, k1 ^ C1], [(k0,), (k1,), (k0 ^ n0,), (k1 ^ n1,)] * 4
        return [functools.reduce(lambda S, m: self.step(self.context(S, i), *m), M, S) for i in range(self.lanes)]

    def mask(self, V, X):
        if self.k == 128:
            z = [S[1] ^ S[6] ^ S[2] & S[3] for S in V] + [S[2] ^ S[5] ^ S[6] & S[7] for S in V]
        else:
            z = [S[1] ^ S[4] ^ S[5] ^ S[2] & S[3] for S in V]
        return "".join("01"[a != b] for a, b in zip(X, join(z)))

    def close(self, S, a, b):
        t = S[2 if self.k == 128 else 3] ^ lengths(a, b)
        for _ in range(7):
            S = self.step(S, *[t] * (2 if self.k == 128 else 1))
        return S

    def tag(self, S, t):
        return [xor(S[:7])] if t == 128 else [xor(S[:self.n // 2]), xor(S[self.n // 2:])]

    def finalize(self, V, t, a, m):
        return join(map(xor, zip(*(self.tag(self.close(S, a, m), t) for S in V))))

    def start(self, ad, key, nonce):
        return functools.reduce(self.absorb, cut(pad(ad, self.R), self.R), self.init(key, nonce))

    def encrypt(self, t, msg, ad, key, nonce):
        V, ct = self.start(ad, key, nonce), ""
        for X in cut(pad(msg, self.R), self.R):
            ct, V = ct + self.mask(V, X), self.absorb(V, X)
        return ct[:len(msg)], self.finalize(V, t, len(ad), len(msg))

    def finalize_lanes(self, V, t, n):
        V = [self.close(S, n, t) for S in V]
        return V, join(b for S in V[(self.k, t) != (128, 128):] for b in self.tag(S, t))

    def finalize_mac(self, V, t, n):
        V, tags = self.finalize_lanes(V, t, n)
        S = V[0]
        if self.lanes > 1:
            for v in cut(tags, self.R // self.lanes):
                S = self.step(S, *ints(v))
            S = self.close(S, self.lanes, t)
        return join(self.tag(S, t))

IDS = {(128, 0): 32, (256, 0): 33, (128, 2): 34, (128, 4): 35, (256, 2): 36, (256, 4): 37}
for c in range(int(sys.argv[2])):
    r = rng.randrange(1, 9); X = bits(rng.randrange(30)); Y = bits(len(X)); n = rng.randrange(32)
    line("and", ["b" + X, "b" + Y], "b" + "".join(min(a, b) for a, b in zip(X, Y)))
    line("CtEq", ["b" + X, "b" + Y], f"b{int(X == Y)}")
    line("CtEq", ["b" + X, "b" + X], "b1")
    line("ZeroPad", ["b" + X, r], "b" + pad(X, r))
    line("ZeroPadBlock", ["b" + X, n + 1], "b" + pad(X, n + 1) if 0 < len(X) <= n + 1 else "fail")
    line("Split", ["b" + X, r], *("b" + b for b in cut(X, r)))
    line("SplitInTwo", ["b" + (Z := bits(2 * r)), r], "b" + Z[:r], "b" + Z[r:])
    line("Truncate", ["b" + X, n], "b" + X[:n] if n <= len(X) else "fail")
    line("Tail", ["b" + X, n], "b" + X[len(X) - n:] if n <= len(X) else "fail")
    line("combined_ct", ["b" + X, "b" + Z], "b" + X + Z)
    line("bits", [hexa(Z := bits(8 * r))], "b" + Z)
    line("Byte", [x := rng.randrange(256)], f"b{x:08b}")
    line("LE64", [x := rng.getrandbits(64)], "x" + x.to_bytes(8, "little").hex())
    line("Repeat", [n, r], r << n)
    line("concat", map(hexa, cut(Z := bits(128 * r), 128)), hexa(Z))
    line("AESRound", [hexa(X := bits(128)), hexa(Y := bits(128))], hexa(join([round_(int(X, 2), int(Y, 2))])))
    for k in 128, 256:
        A = Variant(k, D := c % 6); t = rng.choice((128, 256)); v = [k, D]
        V = [[rng.getrandbits(128) for _ in range(A.n)] for _ in range(A.lanes)]
        key, nonce, X = bits(k), bits(k), bits(A.R)
        line("Update", v + [show(V), *map(hexa, cut(X, 128 * A.lanes))], show(A.absorb(V, X)))
        line("Init", v + [hexa(key), hexa(nonce)], show(A.init(key, nonce)))
        line("Absorb", v + [show(V), hexa(X)], show(A.absorb(V, X)))
        line("Enc", v + [show(V), hexa(X)], show(A.absorb(V, X)), hexa(A.mask(V, X)))
        line("Dec", v + [show(V), hexa(A.mask(V, X))], show(A.absorb(V, X)), hexa(X))
        for n in 0, 1, rng.randrange(1, A.R), A.R - 1, A.R:
            line("DecPartial", v + [show(V), "b" + A.mask(V, X[:n])],
                 *((show(A.absorb(V, pad(X[:n], A.R))), "b" + X[:n]) if 0 < n < A.R else ["fail"]))
        a, m = rng.getrandbits(64), rng.getrandbits(64)
        if k == 256 and D:
            line("addContext", [D, show(V)], show(A.context(S, i) for i, S in enumerate(V)))
        for t in 128, 256:
            w = v + [t]
            line("Finalize", w + [show(V), a, m], hexa(A.finalize(V, t, a, m)))
            msg, ad = bits(rng.randrange(3 * A.R)), bits(rng.randrange(3 * A.R))
            ct, tag = A.encrypt(t, msg, ad, key, nonce)
            rest = ["b" + ad, hexa(key), hexa(nonce)]
            line("Encrypt", w + ["b" + msg] + rest, "b" + ct, hexa(tag))
            line("Decrypt", w + ["b" + ct, hexa(tag)] + rest, "b" + msg)
            i = rng.randrange(t)
            line("Decrypt", w + ["b" + ct, hexa(tag[:i] + "10"[int(tag[i])] + tag[i + 1:])] + rest, "fail")
            n = rng.choice((0, 1, rng.randrange(2 * A.R)))
            line("Stream", w + [n, hexa(key), hexa(nonce)], "b" + A.encrypt(t, "0" * n, "", key, nonce)[0])
            line("Stream", w + [n + 9, hexa(key)], "b" + A.encrypt(t, "0" * (n + 9), "", key, "0" * k)[0])
            line("Mac", w + rest, hexa(A.finalize_mac(A.start(ad, key, nonce), t, len(ad))))
            if D:
                W, tags = A.finalize_lanes(V, t, a)
                line("finalizeLanes", w + [show(V), a], show(W), hexa(tags))
                line("FinalizeMac", w + [show(V), a], hexa(A.finalize_mac(V, t, a)))
            if (k, D) in IDS:
                msg, ad = msg[len(msg) % 8:], ad[len(ad) % 8:]
                both = hexa("".join(A.encrypt(t, msg, ad, key, nonce)))
                line("encrypt", [IDS[k, D], t, hexa(key), hexa(nonce), hexa(msg), hexa(ad)], both)
                line("decrypt", [IDS[k, D], t, hexa(key), hexa(nonce), both, hexa(ad)], hexa(msg))
