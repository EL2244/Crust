#!/usr/bin/env python3
"""Rfc9420Second.py SEED COUNT: vectors on random inputs. Trees are nested pairs here, hashes and HMAC come from the
standard library, and signature keys from the package cryptography. With "text" for SEED, the figures of the text."""
import hashlib, hmac, random, sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
x = lambda s: "x" + s.hex()
many = lambda items: " ".join([str(len(items)), *map(str, items)])
u = lambda n, w: n.to_bytes(w)
H = lambda s: hashlib.sha256(s).digest()

def vec(s):
    n = len(s)
    return (u(n, 1) if n < 64 else u(0x4000 + n, 2) if n < 16384 else u(0x80000000 + n, 4)) + s

def leaf(key, parent_hash=None):
    source = b"\2" if parent_hash is None else b"\3" + vec(parent_hash)
    return vec(key) + vec(key + b"s") + b"\0\1" + vec(b"id") + b"\2\0\1\2\0\1\0\0\2\0\1" + source + b"\0" + vec(b"")

class Node:
    """value is None, the encoding of a leaf, or [key, parent hash, unmerged leaves]."""
    def __init__(self, depth, first=0):
        self.value, self.leaves = None, range(first, first + 2**depth)
        self.position = 2 * first + 2**depth - 1
        self.children = [Node(depth - 1, first), Node(depth - 1, first + 2**(depth - 1))] if depth else []
    def nodes(self):
        return self.children[0].nodes() + [self] + self.children[1].nodes() if self.children else [self]
    def encoded(self, gone=()):
        if self.value is None or not self.children and self.leaves[0] in gone:
            return None
        if not self.children:
            return self.value
        key, ph, unmerged = self.value
        return vec(key) + vec(ph) + vec(b"".join(u(L, 4) for L in unmerged if L not in gone))
    def resolution(self):
        if self.value is None:
            return [n for c in self.children for n in c.resolution()]
        return [self.position] + ([2 * L for L in self.value[2]] if self.children else [])
    def hash(self, gone=()):
        e = self.encoded(gone)
        e = b"\0" if e is None else b"\1" + e
        if not self.children:
            return H(b"\1" + u(self.leaves[0], 4) + e)
        return H(b"\2" + e + b"".join(vec(c.hash(gone)) for c in self.children))
    def path(self, L):
        """From the leaf up: each ancestor with its child on the copath."""
        if not self.children:
            return []
        near, far = self.children if L in self.children[0].leaves else self.children[::-1]
        return near.path(L) + [(self, far)]
    def vector(self, gone=()):
        e = [n.encoded(gone) and bytes([1, 2 if n.children else 1]) + n.encoded(gone) or b"\0" for n in self.nodes()]
        while e and e[-1] == b"\0":
            e.pop()
        return vec(b"".join(e))
    def commit(self, L, key):
        ph = b""
        for p, _ in self.path(L):
            p.value = None
        for i, (p, s) in reversed(list(enumerate(self.path(L)))):
            if s.resolution():
                p.value = [key + bytes([i]), ph, []]
                ph = H(vec(p.value[0]) + vec(ph) + vec(s.hash()))
        self.nodes()[2 * L].value = leaf(key, ph)
    def add(self, L, key):
        self.nodes()[2 * L].value = leaf(key)
        for p, _ in self.path(L):
            if p.value:
                p.value[2] = sorted(p.value[2] + [L])

def figure(depth, names, unmerged={}):
    """The nodes in order, with _ for a blank one."""
    t = Node(depth)
    for n, name in zip(t.nodes(), names):
        if name != "_":
            n.value = [name.encode(), b"", unmerged.get(name, [])] if n.children else leaf(name.encode())
    return t, lambda s: many([names.index(c) for c in s])

def text():
    print("# 2.1.2")
    for s, n in ("9d7f3e7d", 494878333), ("7bbd", 15293), ("25", 37), ("3f", 63), ("4040", 64), ("7fff", 16383), \
                ("80004000", 16384), ("bfffffff", 2**30 - 1), ("00", 0):
        print(f"header {n} => x{s}\nlength x{s}ff => {n} xff")
    print(f"header {2**30} => fail")
    for s in "", "40", "403f", "80003fff", "800040", "c000000040000000", "c0", "ff":
        print(f"length x{s} => fail")
    print("# 2.1.1, and selectors that no case lists")
    for i, s, ok in (16, "00", 1), (16, "0107", 1), (16, "0207", 0), (16, "01", 0), (17, "0400010002", 1), \
                    (17, "03000100", 0), (11, "000101aa", 1), (11, "00020301aa00", 1), (11, "000000", 0), \
                    (11, "0a0a00", 0), (12, "0100000002", 1), (12, "0200000002", 1), (12, "03", 1), (12, "04", 1), \
                    (12, "00", 0), (12, "05", 0), (13, "020901aa000000000000000100", 1), (13, "030000", 0), \
                    (4, "000800", 0), (4, "000000", 0), (3, "02030000", 0), (7, "020001020002020003", 1), \
                    (8, "0501aa000100", 1), (9, "01aa", 1), (10, "00", 1), (6, "000200010000000000000000000000" "00", 0), \
                    (15, "000000010000000201020304", 1), (0, "00010000", 0), (0, "00020005", 0):
        print(f"again {i} x{s} => {'x' + s if ok else 'fail'}")
    print("# Figure 10")
    t, at = figure(3, "A_BX__D_EYF___H", {"X": [1]})
    for n, r in (3, "XB"), (4, ""), (12, ""), (7, "XBYH"):
        print(f"resolution {x(t.vector())} {n} => {at(r)}")
    print("# Figure 11, Table 2")
    t, _ = figure(3, "ATB____WEXFYG__")
    at = lambda s: many(["ATBUCVDWEXFYGZH".index(c) for c in s])
    for L, direct, co, filtered in (0, "TUW", "BVY", "TW"), (1, "TUW", "AVY", "TW"), (4, "XYW", "FZU", "XYW"), \
                                   (5, "XYW", "EZU", "XYW"), (6, "ZYW", "HXU", "YW"):
        print(f"paths 3 {2 * L} => {at(direct)} {at(co)}\nfiltered {x(t.vector())} {L} => {at(filtered)}")
    for L, M, i in (0, 1, 0), (0, 6, 1), (4, 6, 1), (6, 4, 0), (0, 2, "fail"), (0, 0, "fail"):
        print(f"meeting {x(t.vector())} {L} {M} => {i}")
    print("# Figures 16 and 17")
    small, large = figure(1, "AXB")[0].vector(), figure(2, "AXBY")[0].vector()
    print(f"resize {x(small)} => 2 {x(small)} 0 {x(figure(0, 'A')[0].vector())}")
    print(f"resize {x(large)} => 3 {x(large)} 1 {x(small)}")
    print("# Figure 21")
    t = figure(3, "ATBUC_DWE_FYG", {"W": [5], "Y": [5]})[0]
    print(f"without {x(t.vector())} 1 5 => {x(figure(3, 'ATBUC_DWE__YG')[0].vector())}\nparents {x(t.vector())} => 1 1")
    print("# Figure 28, and vectors that are no trees")
    t = figure(3, "AWBXC_DYEZF")[0].vector()
    print(f"tree {x(t)} => {x(t)}\nsize 3 => 15 7")
    entry, parent = b"\1\1" + leaf(b"A"), b"\1\2\1P\0\0"
    for s in b"", entry + b"\0", parent, entry + entry, b"\0":
        print(f"tree {x(vec(s))} => fail")
    print(f"tree {x(vec(entry + parent))} => {x(vec(entry + parent))}")
    print("# B")
    t = Node(2)
    for L in range(4):
        t.add(L, b"ABCD"[L:L + 1])
    for L in 0, 1, 2:
        t.commit(L, b"abc"[L:L + 1])
    print(f"valid 1 {x(t.vector())} x => 1 1 0")
    print("# 7.9: the field of the root does not enter its parent hash")
    for above, ok in (b"", 1), (b"x", 0):
        t = figure(1, "APB")[0]
        t.value[1] = b"x"
        t.children[0].value = leaf(b"A", H(vec(b"P") + vec(above) + vec(t.children[1].hash())))
        print(f"valid 1 {x(t.vector())} x => {ok} {ok} 0")
    print("# 12.1.3, 13.5")
    for L, d in (0, 0), (1, 1), (2, 2), (3, 2), (4, 3), (7, 3), (8, 4):
        print(f"depth {L} => {d}")
    print("grease =>", *(int(f"{i:x}a{i:x}a", 16) for i in range(15)))
    print("# 12.2, 12.4")
    t, member, new = figure(2, "A_B_C")[0].vector(), lambda L: b"\1" + u(L, 4), leaf(b"N")
    ctx = lambda ext=b"": b"\0\1\0\1\0" + bytes(8) + b"\0\0" + vec(ext)
    remove, update, psk = lambda L: b"\0\3" + u(L, 4), b"\0\2" + new, lambda n=32, t=b"\1\0": b"\0\4" + t + vec(bytes(n))
    resume = lambda usage: psk(32, bytes([2, usage, 0]) + bytes(8))
    init, gce, reinit = b"\0\6\0", lambda e=b"": b"\0\7" + vec(e), lambda v=1: b"\0\5\0" + u(v, 2) + b"\0\1\0"
    for ps, want, ext in ([], "1 1 0 b", b""), ([psk()], "0 1 0 b1", b""), ([psk(31)], "0 1 0 b0", b""), \
            ([psk(), psk()], "0 0 0 b11", b""), ([resume(1), resume(2), resume(3)], "0 1 0 b100", b""), \
            ([remove(1)], "1 1 0 b1", b""), ([remove(0)], "1 0 0 b1", b""), ([remove(3)], "1 1 0 b0", b""), \
            ([remove(1), remove(1)], "1 0 0 b11", b""), ([update, remove(1)], "1 0 0 b01", b""), \
            ([reinit()], "0 1 0 b1", b""), ([reinit(0)], "0 1 0 b0", b""), ([reinit(), psk()], "0 0 0 b11", b""), \
            ([init], "1 0 1 b1", b""), ([init, init], "1 0 0 b11", b""), ([init, remove(1), psk()], "1 0 1 b111", b""), \
            ([init, remove(1), remove(2)], "1 0 0 b111", b""), ([init, gce()], "1 0 0 b11", b""), \
            ([gce(b"\0\7\0")], "1 1 0 b1", b"\0\7\0"), ([gce(), gce()], "1 0 0 b11", b""), \
            ([gce(b"\0\7\0\0\7\0")], "1 1 0 b1", b"\0\7\0\0\7\0"):
        print(f"list 1 {x(t)} 0 {x(new)} {many([x(member(1)) + ' ' + x(p) for p in ps])} => {want} {x(ctx(ext))}")
    print(f"distinct {x(ctx(bytes([0, 7, 0, 0, 8, 0])))} => 1\ndistinct {x(ctx(bytes([0, 7, 0, 0, 7, 0])))} => 0")
    print("# 7.3, 11.1, 11.2")
    caps = lambda v=1, s=1, e=b"", p=b"", c=b"": b"\2" + u(v, 2) + b"\2" + u(s, 2) + vec(e) + vec(p) + vec(c)
    need = lambda e=b"", p=b"", c=b"": b"\0\3" + vec(vec(e) + vec(p) + vec(c))
    for c, ext, ok in (caps(), b"", 1), (caps(2), b"", 0), (caps(1, 2), b"", 0), (caps(), b"\0\7\0", 0), \
            (caps(e=b"\0\7"), b"\0\7\0", 1), (caps(), need(b"\0\2", b"\0\7"), 1), (caps(), need(b"\0\6"), 0), \
            (caps(), need(p=b"\0\10"), 0), (caps(), need(c=b"\0\1"), 0), (caps(c=b"\0\1"), need(c=b"\0\1"), 1), \
            (caps(), b"\0\3\0", 0):
        print(f"meet 1 {x(c)} {x(ctx(ext))} => {ok}")
    first = ctx()[:12] + b"\1" + ctx()[13:]
    print(f"reinit {x(first)} {x(reinit())} => 1\nreinit {x(ctx())} {x(reinit())} => 0\nreinit {x(first)} {x(init)} => 0")

def expand(secret, label, context, n):
    info, out, block = u(n, 2) + vec(b"MLS 1.0 " + label) + vec(context), b"", b""
    while len(out) < n:
        block = hmac.digest(secret, block + info + bytes([len(out) // 32 + 1]), "sha256")
        out += block
    return out[:n]

if sys.argv[1] == "text":
    sys.exit(text())
rng = random.Random(int(sys.argv[1]))
for _ in range(int(sys.argv[2])):
    d = rng.randrange(1, 5)
    t, fresh = Node(d), lambda: rng.randbytes(4)
    t.add(2**d - 1, fresh())
    for _ in range(rng.randrange(3 * 2**d)):
        L = rng.randrange(2**d - 1)
        if t.nodes()[2 * L].value is None:
            t.add(L, fresh())
        elif rng.random() < 0.7:
            t.commit(L, fresh())
        else:
            for n in [t.nodes()[2 * L]] + [p for p, _ in t.path(L)]:
                n.value = None
    v, L = x(t.vector()), rng.randrange(2**d)
    print(f"hashes 1 {v} =>", *(x(n.hash()) for n in t.nodes()))
    print(f"valid 1 {v} x => 1 1 0\nparents {v} => 1 1")
    print(f"filtered {v} {L} =>", many([p.position for p, s in t.path(L) if s.resolution()]))
    gone = rng.sample(range(2**d - 1), min(2, 2**d - 1))
    print(f"without {v} {many(gone)} => {x(t.vector(gone))}")
    for n in t.nodes():
        print(f"resolution {v} {n.position} =>", many(n.resolution()))
    if parents := [n for n in t.nodes() if n.children and n.value]:
        p = rng.choice(parents)
        p.value[0] = fresh()
        print(f"valid 1 {x(t.vector())} x => 0 0 0")
        p.value[2] = [2**d] + p.value[2]
        print(f"parents {x(t.vector())} => 0 {int(len(p.value[2]) == 1)}")
    secret, label, context, n = rng.randbytes(32), fresh(), rng.randbytes(rng.choice([0, 63, 64, 300])), rng.randrange(99)
    print(f"expand 1 {x(secret)} {x(label)} {x(context)} {n} => {x(expand(secret, label, context, n))}")
    print(f"expand 1 {x(secret)} {x(label)} {x(context)} {255 * 32 + 1} => fail")
    s, g, kind = secret, rng.randrange(5), rng.randrange(1, 4)
    for p, far in reversed(t.path(L)):
        s = expand(s, b"tree", b"left" if far is p.children[1] else b"right", 32)
    s = expand(s, b"application" if kind == 1 else b"handshake", b"", 32)
    for j in range(g):
        s = expand(s, b"secret", u(j, 4), 32)
    print(f"ratchet 1 {x(secret)} {d} {L} {kind} {g} => {x(expand(s, b'key', u(g, 4), 16))} {x(expand(s, b'nonce', u(g, 4), 12))}")
    short = rng.randbytes(rng.choice([0, 31, 32, 33]))
    print(f"sender-data 1 {x(secret)} {x(short)} => {x(expand(secret, b'key', short[:32], 16))} {x(expand(secret, b'nonce', short[:32], 12))}")
keys = [Ed25519PrivateKey.from_private_bytes(rng.randbytes(32)) for _ in range(5)]
pairs = [f"{x(k.private_bytes_raw())} {x(k.public_key().public_bytes_raw())}" for k in keys]
print(f"story {rng.choice([1, 3])} {many(pairs)} => 1 1 1 3 1 8 4 1 12 4 1 12")
