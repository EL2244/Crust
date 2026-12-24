#!/usr/bin/env python3
"""Rfc8391.py SEED COUNT: vectors on random inputs for the inner functions, which no outside implementation
exposes, and for w = 4, which none has. They are computed here from the prose of the text, with hashlib. The inputs
are drawn by Python's Mersenne Twister."""
import hashlib, math, random, sys

x = lambda *s: "x" + b"".join(s).hex()
be = lambda v, n: v.to_bytes(n, "big")
xor = lambda a, b: bytes(i ^ j for i, j in zip(a, b))
address = lambda layer, tree, *words: be(layer, 4) + be(tree, 8) + b"".join(be(v, 4) for v in words)
digits = lambda v, w, k: [v // w**i % w for i in reversed(range(k))]
lengths = lambda n, w: (8 * n // int(math.log2(w)), int(math.log2(8 * n // int(math.log2(w)) * (w - 1)) / math.log2(w)) + 1)
HASHES = {1: lambda m: hashlib.sha256(m).digest(), 2: lambda m: hashlib.sha512(m).digest(),
          3: lambda m: hashlib.shake_128(m).digest(32), 4: lambda m: hashlib.shake_256(m).digest(64)}

class Family:
    """The functions of 5.1 and what is built on them. place is the first 12 bytes of an address."""
    def __init__(self, k, w=16):
        self.k, self.w, self.n = k, w, 32 * (2 - k % 2)
        self.len1, self.len2 = lengths(self.n, w)
        self.len = self.len1 + self.len2
        self.F, self.H, self.Hmsg, self.PRF = (lambda key, m, i=i: HASHES[k](be(i, self.n) + key + m) for i in range(4))

    def chain(self, v, start, steps, seed, a):
        for j in range(start, start + steps):
            key, mask = (self.PRF(seed, a[:24] + be(j, 4) + be(i, 4)) for i in (0, 1))
            v = self.F(key, xor(v, mask))
        return v

    def encode(self, m):
        msg = digits(int.from_bytes(m, "big"), self.w, self.len1)
        return msg + digits(sum(self.w - 1 - d for d in msg), self.w, self.len2)

    def chains(self, values, starts, ends, seed, a):
        return [self.chain(v, s, e - s, seed, a[:20] + be(i, 4)) for i, (v, s, e) in enumerate(zip(values, starts, ends))]

    def expand(self, s):
        return [self.PRF(s, be(i, 32)) for i in range(self.len)]

    def public(self, sk, seed, a):
        return self.chains(sk, [0] * self.len, [self.w - 1] * self.len, seed, a)

    def sign(self, sk, m, seed, a):
        return self.chains(sk, [0] * self.len, self.encode(m), seed, a)

    def join(self, left, right, seed, a):
        key, m0, m1 = (self.PRF(seed, a[:28] + be(i, 4)) for i in range(3))
        return self.H(key, xor(left, m0) + xor(right, m1))

    def ltree(self, nodes, seed, a, height=0):
        if len(nodes) == 1:
            return nodes[0]
        pairs = [self.join(*nodes[2 * i:2 * i + 2], seed, a[:20] + be(height, 4) + be(i, 4)) for i in range(len(nodes) // 2)]
        return self.ltree(pairs + nodes[len(pairs) * 2:], seed, a, height + 1)

    def key(self, s, place, i):
        return self.expand(self.PRF(s, place + be(0, 4) + be(i, 4) + bytes(12)))

    def leaf(self, s, seed, place, i):
        return self.ltree(self.public(self.key(s, place, i), seed, place + be(0, 4) + be(i, 4)), seed, place + be(1, 4) + be(i, 4))

    def parent(self, left, right, seed, place, height, index):
        """The node at this height and index, from its children."""
        return self.join(left, right, seed, place + be(2, 4) + be(0, 4) + be(height - 1, 4) + be(index, 4))

    def node(self, s, seed, place, height, index):
        if height == 0:
            return self.leaf(s, seed, place, index)
        return self.parent(*(self.node(s, seed, place, height - 1, 2 * index + b) for b in (0, 1)), seed, place, height, index)

    def signature(self, h, d, size, idx, s, prf, seed, m, sibling=None, top=0):
        """The root and the signature. sibling, if given, replaces the nodes off the path from leaf idx to the root,
        and top is the address of the tree on the top layer."""
        t, layers = h // d, []
        for j in range(d):
            leaf, place = idx >> j * t & (1 << t) - 1, address(j, idx >> (j + 1) * t if j < d - 1 else top)
            auth = [sibling() if sibling else self.node(s, seed, place, k, leaf >> k ^ 1) for k in range(t)]
            root = self.leaf(s, seed, place, leaf)
            for k in range(t):
                pair = (auth[k], root) if leaf >> k & 1 else (root, auth[k])
                root = self.parent(*pair, seed, place, k + 1, leaf >> k + 1)
            layers.append((leaf, place, auth, root))
        r = self.PRF(prf, be(idx, 32))
        sig, m = be(idx, size) + r, self.Hmsg(r + root + be(idx, self.n), m)
        for leaf, place, auth, above in layers:
            sig += b"".join(self.sign(self.key(s, place, leaf), m, seed, place + be(0, 4) + be(leaf, 4)) + auth)
            m = above
        return root, sig

def formats(rng, name, h, d, size, others):
    """A signature for identifier 1, and what the lengths and the identifier in the key refuse."""
    f = Family(1)
    s, prf, seed, m = (rng.randbytes(32) for _ in range(4))
    root, sig = f.signature(h, d, size, rng.randrange(2**h), s, prf, seed, m, lambda: rng.randbytes(32))
    pk = be(1, 4) + root + seed
    print(f"{name}.verify {x(sig)} {x(m)} {x(pk)} => b1\n{name}.verify {x(sig)} {x(s)} {x(pk)} => b0")
    for a, b in [(sig + b"\0", pk), (sig[:-1], pk), (b"", pk), (sig, pk + b"\0"), *((sig, pk[:k]) for k in (0, 3, 4, 67)),
                 *((sig, be(k, 4) + pk[4:]) for k in (0, 257, 2**24 + 1, 0xDDDDDDDD, *others))]:
        print(f"{name}.verify {x(a)} {x(m)} {x(b)} => b0")

def draws(f, h, d, s, prf, seed):
    """Key generation in which no draw, or one draw, fails."""
    t, q = h // d, f"{f.k} {f.w} {h} {d} {x(s)}"
    root = f.node(s, seed, address(d - 1, 0), t, 0)
    keys = (f.key(s, address(y, k), i)[0] if k < 2**((d - 1 - y) * t) else bytes(f.n)
            for y in range(d) for k in range(2**h + 1) for i in range(2**t))
    all = f"0 {x(prf)} {x(root)} {x(seed)} {x(be(h, 4), root, seed)} {x(*keys)}"
    print(f"XMSSMT_draws* {q} {x(prf)} {x(seed)} => {all}\nXMSSMT_draws* {q} {x(prf)} {x(seed)} {d - 1} 1 0 0 => {all}")
    for args in (f"fail {x(seed)}", f"{x(prf)} fail", f"{x(prf)} {x(seed)} 0 0 0 0", f"{x(prf)} {x(seed)} {d - 1} 0 1 1",
                 f"{x(prf)} {x(seed)} 0 {2**(h - t) - 1} {2**t - 1} {f.len - 1}"):
        print(f"XMSSMT_draws* {q} {args} => fail")
    for args in f"fail {x(seed)}", f"{x(prf)} fail", f"{x(prf)} {x(seed)} 0 0", f"{x(prf)} {x(seed)} {2**h - 1} {f.len - 1}":
        print(f"XMSS_keyGen* {f.k} {f.w} {h} {x(s)} {args} => fail")

def main(rng, count):
    formats(rng, "XMSS", 10, 1, 4, (2, 4, 7, 13))
    formats(rng, "XMSSMT", 20, 2, 3, (2, 9, 17, 33))
    setters = {"LayerAddress": 0, "KeyAndMask": 7, "OTSAddress": 4, "ChainAddress": 5, "HashAddress": 6,
               "LTreeAddress": 4, "TreeHeight": 5, "TreeIndex": 6}
    for turn in range(count):
        a, v, t = rng.randbytes(32), rng.getrandbits(32), rng.getrandbits(64)
        i, j = sorted(rng.randrange(33) for _ in "ij")
        print(f"part {x(a)} {i} {j - i} => {x(a[i:j])}\ntoInt {x(a[i:j])} => {int.from_bytes(a[i:j], 'big')}")
        print(f"toByte {int.from_bytes(a[i:j], 'big')} {j} => {x(bytes(i), a[i:j])}")
        for name, k in setters.items():
            print(f"set{name} {x(a)} {v} => {x(a[:4 * k], be(v, 4), a[4 * k + 4:])}")
        print(f"setType {x(a)} {v} => {x(a[:12], be(v, 4), bytes(16))}\nsetTreeAddress {x(a)} {t} => {x(a[:4], be(t, 8), a[12:])}")
        print(f"getTreeHeight {x(a)} => {int.from_bytes(a[20:24], 'big')}\ngetTreeIndex {x(a)} => {int.from_bytes(a[24:28], 'big')}")
        bits = format(t % 2**(2 * j), f"0{2 * j}b")
        print(f"significant {i} {2 * j} {int(bits, 2)} => {int('0' + bits[:i], 2)} {t % 2**i}")
        for w, k in (4, 4), (16, 2):
            print(f"base_w {x(a[:j])} {w} {i} =>" if i <= k * j else "#", *digits(int.from_bytes(a[:j], "big"), w, k * j)[:i])
            print(f"len {v % 300 + 1} {w} =>", *lengths(v % 300 + 1, w))
        f = Family(turn % 4 + 1, [16, 4][turn // 4 % 2])
        p, n, w = f"{f.k} {f.w}", f.n, f.w
        s, m, seed, prf, long = (*(rng.randbytes(n) for _ in range(4)), rng.randbytes(rng.randrange(300)))
        print(f"F {p} {x(s)} {x(m)} => {x(f.F(s, m))}\nH {p} {x(s)} {x(m, seed)} => {x(f.H(s, m + seed))}")
        print(f"PRF {p} {x(s)} {x(a)} => {x(f.PRF(s, a))}\nH_msg {p} {x(s, m, seed)} {x(long)} => {x(f.Hmsg(s + m + seed, long))}")
        for start in range(w + 2):
            steps = rng.choice([0, max(w - 1 - start, 0), max(w - start, 0), rng.randrange(w)])
            print(f"chain {p} {x(s)} {start} {steps} {x(seed)} {x(a)} =>",
                  x(f.chain(s, start, steps, seed, a)) if steps == 0 or start + steps < w else "fail")
        for e in m, bytes(n), b"\xff" * n:
            print(f"baseWithChecksum {p} {x(e)} =>", *f.encode(e))
        print(f"RAND_HASH {p} {x(s)} {x(m)} {x(seed)} {x(a)} => {x(f.join(s, m, seed, a))}")
        print(f"seeds {p} {x(s)} {v} {t} {j} => {x(f.PRF(s, be(v, 32)))} {x(f.PRF(f.PRF(s, be(j, 32)), be(t, 32)))}")
        print(f"treeHash {p} 32 {x(s)} {x(seed)} {(2 * v + 1) * 2**(i % 2) % 2**31} {i % 2 + 1} {x(a)} => fail")
        if turn >= 8:
            continue
        sk = f.expand(s)
        pk, sig = f.public(sk, seed, a), f.sign(sk, m, seed, a)
        print(f"WOTS_genSK {p} {x(s)} -1 => {x(*sk)}\nWOTS_genSK {p} {x(s)} {rng.choice([0, f.len - 1])} => fail")
        inner = f.PRF(f.PRF(s, be(j % 2, 32)), be(t, 32))
        print(f"keys {p} {x(s)} {v} {t} {j % 2} =>", *(x(*f.expand(f.PRF(k, be(v, 32)))) for k in (s, inner)))
        print(f"WOTS {p} {x(s)} {x(m)} {x(seed)} {x(a)} => {x(*pk)} {x(*sig)}")
        print(f"WOTS.verify {p} {x(m)} {x(*sig)} {x(*pk)} {x(a)} {x(seed)} => b1")
        print(f"WOTS.verify {p} {x(prf)} {x(*sig)} {x(*pk)} {x(a)} {x(seed)} => b0")
        print(f"ltree {p} {x(*sig)} {x(seed)} {x(a)} => {x(f.ltree(sig, seed, a))}")
        if w == 4:
            draws(f, *[(3, 3), (4, 2)][turn % 2], s, prf, seed)
            print(f"treeHash {p} 32 {x(s)} {x(seed)} {v // 4 * 4} 2 {x(a)} => {x(f.node(s, seed, a[:12], 2, v // 4))}")
            for name, h, d, size in ("XMSS", 2, 1, 4), ("XMSSMT", 4, 4, 1):
                v |= 8  # a tree other than the first on layer 2
                root, sig = f.signature(h, d, size, v % 2**h, s, prf, seed, long)
                q, pk = f"{p} {h}" + f" {d}" * (d > 1), x(be(h, 4), root, seed)
                print(f"{name}_keyGen* {q} {x(s)} {x(prf)} {x(seed)} => 0 {x(prf)} {x(root)} {x(seed)} {pk}")
                print(f"{name}_sign* {q} {v % 2**h} {x(s)} {x(prf)} {x(root)} {x(seed)} {x(long)} => {v % 2**h + 1} {x(sig)}")
                print(f"{name}_verify* {q} {x(sig)} {x(long)} {pk} => b1")

if __name__ == "__main__":
    main(random.Random(int(sys.argv[1])), int(sys.argv[2]))
