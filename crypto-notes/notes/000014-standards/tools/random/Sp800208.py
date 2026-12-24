#!/usr/bin/env python3
"""Sp800208.py SEED COUNT: vectors on random inputs. No outside implementation has the key generation of this
document, so it is computed here from the prose of the text, with hashlib and the trees of Rfc8391.py."""
import hashlib, random, sys
import Rfc8391
from Rfc8391 import address, be, x

HASHES = {1: lambda m: hashlib.sha256(m).digest(), 2: lambda m: hashlib.sha256(m).digest()[:24],
          3: lambda m: hashlib.shake_256(m).digest(32), 4: lambda m: hashlib.shake_256(m).digest(24)}

class Family(Rfc8391.Family):
    """The functions of 5.1 to 5.4."""
    def __init__(self, k):
        self.k, self.w, self.n, self.len2 = k, 16, [24, 32][k % 2], 3
        self.len1, self.len = 2 * self.n, 2 * self.n + 3
        self.F, self.H, self.Hmsg, self.PRF, self.PRFkeygen = (
            lambda key, m, i=i: HASHES[k](be(i, [4, 32][k % 2]) + key + m) for i in range(5))

    def key(self, s, place, i):
        """s is S_XMSS followed by SEED."""
        return [self.PRFkeygen(s[:self.n], s[self.n:] + place + be(0, 4) + be(i, 4) + be(j, 4) + bytes(8)) for j in range(self.len)]

class Module:
    """A cryptographic module with the tree t of layer L. root is that of the top tree, if L is not the top layer."""
    def __init__(self, f, h, d, L, t, s, prf, seed, root=None):
        self.f, self.h, self.k, self.L, self.t, self.s, self.prf, self.seed = f, h, h // d, L, t, s, prf, seed
        self.place, self.idx = address(L, t), t << h // d
        self.own = f.node(s + seed, seed, self.place, self.k, 0)
        self.root = root or self.own

    def secret(self):
        return f"{self.t} {self.idx} {x(self.s)} {x(self.prf)} {x(self.root)} {x(self.seed)}"

    def shown(self):
        return f"{self.t} {self.idx} {x(self.f.key(self.s + self.seed, self.place, 0)[0])} {x(self.prf)} {x(self.root)} {x(self.seed)}"

    def sign(self, m, size=None):
        f, idx, leaf, s = self.f, self.idx, self.idx % 2**self.k, self.s + self.seed
        r = bytes(f.n) if self.L else f.PRF(self.prf, be(idx, 32))
        digest = m if self.L else f.Hmsg(r + self.root + be(idx, f.n), m)
        ots = f.sign(f.key(s, self.place, leaf), digest, self.seed, self.place + be(0, 4) + be(leaf, 4))
        self.idx += 1
        return b"".join([be(idx, size or -(-self.h // 8)), r, *ots,
                         *(f.node(s, self.seed, self.place, j, leaf >> j ^ 1) for j in range(self.k))])

def ceremony(rng, f, h, count, skips, oid=0):
    """The line for external key generation, the public key, and the modules with their certified roots."""
    p, n = oid or f"{f.k} {h} 2", f.n
    top = Module(f, h, 2, 1, 0, *(rng.randbytes(n) for _ in range(3)))
    draws = [(rng.randbytes(n), rng.randbytes(n), k) for k in skips]
    t, made, pk = 0, [], be(oid or h, 4) + top.root + top.seed
    while len(made) < count and t < len(skips) and t + skips[t] < 2**(h // 2):
        m = Module(f, h, 2, 0, t, *draws[t][:2], top.seed, top.root)
        top.idx += skips[t]
        sig = top.sign(m.own)
        made += [(m, sig)] * (skips[t] == 0)
        t = top.idx
    result = " ".join([x(pk), *(f"{m.t} {x(sig)}" for m, sig in made), *(m.shown() for m, _ in made)])
    line = (f"External.keygen{'*' * (not oid)} {p} {count} {x(top.s)} {x(top.seed)} {x(top.prf)} " +
            " ".join(f"{x(a)} {x(b)} {k}" for a, b, k in draws) + f" => {result if len(made) == count else 'fail'}")
    return line, pk, made

def external(f, h, made, which, idx, message, oid=0):
    """The line for external signing with module number which, and the signature."""
    m, above = made[which]
    m.idx = (m.t << m.k) + idx
    before, table = m.secret(), " ".join(f"{m.t} {x(sig)}" for m, sig in made)
    sig = m.sign(message) + above[-(-h // 8) + f.n:]
    return f"External.sign{'*' * (not oid)} {oid or f'{f.k} {h} 2'} {x(message)} {before} {table} => {m.shown()} {x(sig)}", sig

def main(rng, count):
    for turn in range(count):
        f = Family(turn % 4 + 1)
        k, n = f.k, f.n
        s, m, seed, prf, a, long = (*(rng.randbytes(n) for _ in range(4)), rng.randbytes(32), rng.randbytes(rng.randrange(300)))
        print(f"HSS.External.publicKey {x(a)} => {x(be(2, 4), a)}\nHSS.External.signature {x(s)} {x(a)} {x(m)} => {x(be(1, 4), s, a, m)}")
        print(f"T192 {x(a[:24], long[:turn])} => {x(a[:24])}\nhash {k} {x(long)} => {64 if k < 3 else 136} {2**61} {x(HASHES[k](long))}")
        print(f"F {k} {x(s)} {x(m)} => {x(f.F(s, m))}\nH {k} {x(s)} {x(m, seed)} => {x(f.H(s, m + seed))}")
        print(f"PRF {k} {x(s)} {x(a)} => {x(f.PRF(s, a))}\nH_msg {k} {x(s, m, seed)} {x(long)} => {x(f.Hmsg(s + m + seed, long))}")
        print(f"PRFkeygen {k} {x(s)} {x(m, a)} => {x(f.PRFkeygen(s, m + a))}")
        i = rng.getrandbits(32)
        sk = [f.PRFkeygen(s, seed + a[:16] + be(i, 4) + be(j, 4) + a[24:]) for j in range(f.len)]
        print(f"wots_sk {k} 32 {x(s)} {x(seed)} {x(a)} {i} => {x(*sk)}")
        d, e = rng.choice([(1, 32), (2, 32), (3, 20), (12, 5), (64, 1)])
        L = rng.randrange(d)
        for t in rng.getrandbits((d - 1 - L) * e), 2**((d - 1 - L) * e) - 1, 2**((d - 1 - L) * e):
            print(f"address* {k} {d * e} {d} {L} {t} =>", x(address(L, t), bytes(20)) if t >> (d - 1 - L) * e == 0 else "fail")
        sig = rng.randbytes(size := -(-d * e // 8)), rng.randbytes(n), rng.randbytes((f.len + e) * n)
        print(f"parts* {k} {d * e} {d} {x(*sig)} => {int.from_bytes(sig[0], 'big')} {x(sig[2])}")
        if turn not in (1, 3, 4, 5):
            continue
        top, i = Module(f, 2, 1, 0, 0, s, prf, seed), rng.randrange(4)
        top.idx = i
        print(f"XMSS_keyGen* {k} 2 {x(s)} {x(prf)} {x(seed)} {i} {x(long)} => 0 {x(be(2, 4), top.root, seed)} {x(top.sign(long, 4))}")
        h, d, pk = 27, 9, rng.randbytes(4 + 2 * n)
        for L in 0, rng.randrange(1, 8), 8:
            t, other = rng.getrandbits(3 * (8 - L)), seed if L == 8 else pk[-n:]
            key = Module(f, h, d, L, t, s, prf, other, None if L == 8 else pk[4:-n])
            print(f"XMSS'_keyGen* {k} {h} {d} {L} {t} {x(pk)} {x(s)} {x(seed)} {x(prf)} => {key.shown()} {x(be(h, 4), key.own, other)}")
            for key.idx in 8 * t - 1, 8 * t + 8, 8 * t + turn:
                message, before = m if L else long, key.secret()
                sig = key.sign(message) if key.idx >> 3 == t else None
                key.idx < 0 or print(f"XMSS'_sign* {k} {h} {d} {x(message)} {L} {before} =>", f"{key.shown()} {x(sig)}" if sig else "fail")
            L == 0 or print(f"XMSS'_sign* {k} {h} {d} {x(m, bytes(1))} {L} {before} => fail")
        line, pk, made = ceremony(rng, f, 4, 1 + turn % 2, [[0], [1, 0, 0, 0], [0, 0], [0, 1, 0, 0]][turn % 4])
        print(line, external(f, 4, made, turn % 2, turn % 4, long)[0], sep="\n")

if __name__ == "__main__":
    main(random.Random(int(sys.argv[1])), int(sys.argv[2]))
