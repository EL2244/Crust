#!/usr/bin/env python3
"""Ascon and the parts of AES as circuits, and a slow reference for residue masks on FAEST's single tree.
lean.py has the recommended proof and functions. The class Ascon is the 128-bit form, which is five bits short (README, section 3).
This file checks completeness, degrees and byte counts, and that some cheating provers are rejected.
SHAKE stands in for every PRG and commitment. It is not constant time.   python3 ref.py"""
import hashlib, sys
from functools import reduce
from operator import xor
from crtmask import CHECKS, Span, apply, clmul, dot, gadget, mod

def H(bits, *parts):
    s = hashlib.shake_256(repr(parts).encode())
    return int.from_bytes(s.digest((bits+7)//8), "little") & ((1 << bits)-1)
def cut(x, n, count): return [x >> n*i & ((1 << n)-1) for i in range(count)]
def join(xs, n): return sum(int(x) << n*i for i, x in enumerate(xs))
def X(xs): return reduce(xor, xs, 0)

# K = F_2^128, held with one bit in each byte so that integer products never carry.
ONES, LOW = join([1]*256, 8), (1 << 1024)-1
def sp(x): return int.from_bytes(bytes(cut(x, 1, 128)), "little")
def unsp(x): return join(x.to_bytes(128, "little"), 1)
TAIL = sp(0x87)
def mul(a, b):
    r = a*b & ONES
    while r >> 1024: r = r & LOW ^ (r >> 1024)*TAIL & ONES
    return r

class PV:
    "The prover's wire: a polynomial in Delta, leading coefficient (the value) first."
    __slots__ = "c"
    def __init__(s, c): s.c = c
    def __xor__(s, o):
        a, b = s.c, (o.c if type(o) is PV else [o])
        if len(a) < len(b): a, b = b, a
        return PV([x ^ y for x, y in zip(a, b)] + a[len(b):])
    def __and__(s, o):
        if type(o) is not PV: return PV([mul(x, o) for x in s.c])
        r = [0]*(len(s.c)+len(o.c)-1)
        for i, x in enumerate(s.c):
            for j, y in enumerate(o.c): r[i+j] ^= mul(x, y)
        return PV(r)
    __rxor__, __rand__ = __xor__, __and__
class VV:
    "The verifier's wire: that polynomial at Delta, and its degree."
    __slots__ = "v", "d"
    def __init__(s, v, d): s.v, s.d = v, d
    def up(s, d): return mul(s.v, VV.pw[d-s.d]) if d > s.d else s.v
    def __xor__(s, o):
        if type(o) is not VV: o = VV(o, 0)
        d = max(s.d, o.d); return VV(s.up(d) ^ o.up(d), d)
    def __and__(s, o): return VV(mul(s.v, o.v), s.d+o.d) if type(o) is VV else VV(mul(s.v, o), s.d)
    __rxor__, __rand__ = __xor__, __and__

class Proof:
    """The salt is derived, so two different proofs of one statement would reveal the witness. The statement must
    therefore hold everything on which the circuit depends, and the prover must take the first valid counter."""
    relation, salt_bits = None, 128
    def bind(s, stmt): return s.relation, s.l, s.d, tuple(s.depths), s.grind, s.T, stmt
    def __init__(s, l, d, depths, grind, T):
        s.l, s.d, s.depths, s.grind, s.T = l, d, depths, grind, T
        s.b, s.n, s.G = sum(depths), d-1+CHECKS, gadget(depths)
        order = [(i, j) for j in range(1 << max(depths)) for i, b in enumerate(depths) if j < 1 << b]
        s.L = len(order); s.pos = {ij: s.L+t for t, ij in enumerate(order)}
        s.at = [sum(depths[:i]) for i in range(len(depths))]
        s.g = [join([dot(g, c) for c in s.G["lift"]], 1) for g in s.G["g"]]
        tau = len(depths)
        s.layout = [(l, tau), (s.n, 312), (128, CHECKS), (128, d-1), (128, T), (256, tau), (max(128, s.b), 1), (32, 1)]
    def hidden(s, c): return [c >> a & ((1 << b)-1) for a, b in zip(s.at, s.depths)]
    def copath(s, c):
        path = {p >> t for i, j in enumerate(s.hidden(c)) for p in [s.pos[i, j]] for t in range(p.bit_length())}
        return sorted(p ^ 1 for p in path if p > 1 and p ^ 1 not in path)
    def expand(s, salt, tree, c=0, missing=None):
        "Hash of the leaf commitments, sum of each repetition's tapes, b witness rows, residues of each mask."
        for p in range(1, s.L):
            if p in tree: tree[2*p], tree[2*p+1] = cut(H(256, "tree", salt, p, tree[p]), 128, 2)
        coms, sums, rows, res = {}, [], [], [0]*s.n
        for i, (b, di) in enumerate(zip(s.depths, s.hidden(c))):
            t = [0]*(1 << b)
            for j in range(1 << b):
                p = s.pos[i, j]
                r = H(256+s.l+s.n*b, "leaf", salt, p, tree[p]) if p in tree else missing[i]
                coms[p], t[j ^ di] = r & (2**256-1), r >> 256
            for e in range(b):
                row = X(t[1::2]); t = [x ^ y for x, y in zip(t[::2], t[1::2])]
                rows.append(row & ((1 << s.l)-1))
                for m, part in enumerate(cut(row >> s.l, b, s.n)): res[m] ^= mod(part << e, s.G["mods"][i]) << s.at[i]
            sums.append(t[0])
        return coms, sums, rows, res
    def tags(s, rows, res, products):
        return ([sp(apply(s.G["lift"], join([r >> c & 1 for r in rows], 1))) for c in range(s.l)] +
                [sp(apply(s.G["Wt"], res[m]) ^ apply(s.G["W"], join([p >> m & 1 for p in products], 1))) for m in range(s.n)])
    def check(s, h1, col):
        return [X(mul(sp(H(128, "R", h1, t, c)), x) for c, x in enumerate(col[:-CHECKS])) ^ col[t-CHECKS] for t in range(CHECKS)]
    def batch(s, h2, circuit, w):
        return X(f & sp(H(128, "chi", h2, i)) for i, f in enumerate(circuit(w) + [x & x ^ x for x in w]))

    def prove(s, stmt, circuit, w, cheat=None):
        stmt = s.bind(stmt)
        salt, tree = H(s.salt_bits, "salt", stmt), {1: H(128, "root", w, stmt)}
        coms, sums, rows, res = s.expand(salt, tree)
        fix = [(u ^ w) & ((1 << s.l)-1) for u in sums]
        us = [apply(s.G["lift"], sum(cut(u >> s.l, b, s.n)[m] << a for u, b, a in zip(sums, s.depths, s.at)))
              ^ clmul(s.G["M"], H(128-s.b, "top", w, stmt, m)) for m in range(s.n)]
        labels = [apply(rows, g) for g in s.g]
        zero = [H(s.n, "label", salt, e, L) for e, L in enumerate(labels)]
        garb = [zero[e] ^ H(s.n, "label", salt, e, L ^ w) ^ join([dot(s.G["f"][e], u) for u in us], 1) for e, L in enumerate(labels)]
        if cheat == "masks": garb = [g ^ 1 for g in garb]
        if cheat == "witness": fix[1] ^= 1
        v, u = s.tags(rows, res, zero), cut(w, 1, s.l) + [sp(x) for x in us]
        h1 = H(256, 1, stmt, list(coms.values()), fix, garb); ut = s.check(h1, u); h2 = H(256, 2, h1, ut, s.check(h1, v))
        A = s.batch(h2, circuit, [PV([a, b]) for a, b in zip(u[:s.l], v)]).c[::-1]
        assert len(A) == s.d+1 and (A[-1] == 0 or cheat)
        for m in range(s.d-1): A[m] ^= v[s.l+m]; A[m+1] ^= u[s.l+m]
        h3 = H(256, 3, h2, A[:-1])
        for ctr in range(2**32):
            c = H(128+s.grind, 4, h3, ctr)
            if c >> 128 == 0 and len(s.copath(c)) <= s.T: break
        parts = [fix, garb, map(unsp, ut), map(unsp, A[1:-1]), [tree[p] for p in s.copath(c)],
                 [coms[s.pos[ij]] for ij in enumerate(s.hidden(c))], [c], [ctr]]
        out = at = 0
        for p, (n, k) in zip(parts, s.layout): out |= join(p, n) << at; at += n*k
        return out.to_bytes((at+7)//8, "little")

    def verify(s, stmt, circuit, proof):
        x, parts, stmt = int.from_bytes(proof, "little"), [], s.bind(stmt)
        for n, k in s.layout: parts.append(cut(x, n, k)); x >>= n*k
        fix, garb, ut, A, seeds, missing, (c,), (ctr,) = parts
        salt, nodes, bits = H(s.salt_bits, "salt", stmt), s.copath(c), c & ((1 << s.b)-1)
        if x or len(nodes) > s.T or any(seeds[len(nodes):]): return False
        coms, _, rows, res = s.expand(salt, dict(zip(nodes, seeds)), c, missing)
        for i, (a, b) in enumerate(zip(s.at, s.depths)):
            for r in range(a, a+b): rows[r] ^= fix[i]*(c >> r & 1)
        q = s.tags(rows, res, [H(s.n, "label", salt, e, apply(rows, g)) ^ garb[e]*dot(g, bits) for e, g in enumerate(s.g)])
        delta, ut, A, pw = sp(apply(s.G["lift"], bits)), [sp(a) for a in ut], [sp(a) for a in A], [1]
        for _ in range(s.d): pw.append(mul(pw[-1], delta))
        VV.pw = pw
        h1 = H(256, 1, stmt, list(coms.values()), fix, garb)
        h2 = H(256, 2, h1, ut, [a ^ mul(b, delta) for a, b in zip(s.check(h1, q), ut)])
        a0 = s.batch(h2, circuit, [VV(a, 1) for a in q[:s.l]]).up(s.d)
        for m in range(s.d-1): a0 ^= mul(q[s.l+m], pw[m]) ^ mul(A[m], pw[m+1])
        return H(128+s.grind, 4, H(256, 3, h2, [a0]+A), ctr) == c

# ---- Ascon; bit 64*i + j of a state is bit j of lane i ----
SB = [4, 11, 31, 20, 26, 21, 9, 2, 27, 5, 8, 18, 29, 3, 6, 28, 30, 19, 7, 14, 0, 13, 17, 24, 16, 12, 1, 25, 22, 10, 15, 23]
rev = lambda x: join(cut(x, 1, 5)[::-1], 1)
SB = [rev(SB[rev(x)]) for x in range(32)]; SBI = [SB.index(x) for x in range(32)]
def anf(t): return [X(t[y] for y in range(len(t)) if y & x == y) for x in range(len(t))]
def matrix(f, n):
    cols = [f(1 << i) for i in range(n)]; S = Span(cols)
    taps = lambda cs: [[i for i in range(n) if cs[i] >> o & 1] for o in range(n)]
    return taps(cols), taps([S.solve(1 << i) for i in range(n)])
def lin(taps, s): return [X(s[i] for i in t) for t in taps]
def add(s, c): return [a ^ b for a, b in zip(s, c if type(c) is list else cut(c, 1, len(s)))]
ror = lambda x, r: (x >> r | x << 64-r) & (2**64-1)
LAM, LAMI = matrix(lambda s: join([x ^ ror(x, a) ^ ror(x, b) for x, (a, b) in
                                   zip(cut(s, 64, 5), ((19, 28), (61, 39), (1, 6), (10, 17), (7, 41)))], 64), 320)
RC = [(0xf0-15*r) << 128 for r in range(12)]
def layer(table, s):
    a, out = anf(table), [0]*320
    for j in range(64):
        m = {0: 1}
        def mono(x):
            if x not in m: m[x] = s[64*(x.bit_length()-1)+j] & mono(x ^ 1 << x.bit_length()-1)
            return m[x]
        out[j::64] = [X(mono(x) for x in range(32) if a[x] >> i & 1) for i in range(5)]
    return out
def keyed_layer(table, public, lane, w):
    "S-boxes on a public state plus the key in two lanes: affine in (k1, k2, k1 k2)."
    out = [0]*320
    for j in range(64):
        a = anf([table[join(public[j::64], 1) ^ k << lane] for k in range(4)])
        out[j::64] = [X(m for m, c in zip([1]+w[j:192:64], a) if c >> i & 1) for i in range(5)]
    return out
def fwd(s, rs): return reduce(lambda s, r: lin(LAM, layer(SB, add(s, RC[r]))), rs, s)
def back(s, rs): return reduce(lambda s, r: add(layer(SBI, lin(LAMI, s)), RC[r]), rs, s)
assert join(fwd(cut(0x0000080100cc0002, 1, 320), range(12)), 1) % 2**64 == 0x9b1e5494e934d681       # Ascon-Hash256's initial state, as SP 800-232 lists it
class Ascon:
    n, ybits, params = 128, 320, (832, 9, [11]*11, 9, 106)
    def F(s, k, h):
        mid = fwd(cut(h ^ k << 64, 1, 320), range(6))
        return join(add(fwd(mid, range(6, 12)), lin(LAM, cut(k << 192, 1, 320))), 1), join(mid, 1)
    def key(s, seed, k): return seed, s.F(k, H(320, "K", seed))[0]
    def run(s, k, pk, x):
        y, mid = s.F(k, H(320, "F", pk, x))
        return y, k | (k & k >> 64) << 128 | s.F(k, H(320, "K", pk[0]))[1] << 192 | mid << 512
    def call(s, w, mid, h, y):
        first = lin(LAM, keyed_layer(SB, cut(h ^ RC[0], 1, 320), 1, w))
        last = add(keyed_layer(SBI, lin(LAMI, cut(y, 1, 320)), 3, w), RC[11])
        return add(fwd(first, (1, 2, 3)), back(mid, (5, 4))) + add(fwd(mid, (6, 7, 8)), back(last, (10, 9)))
    def circuit(s, pk, x, y):
        return lambda w: ([w[j] & w[64+j] ^ w[128+j] for j in range(64)] +
                          s.call(w, w[192:512], H(320, "K", pk[0]), pk[1]) + s.call(w, w[512:], H(320, "F", pk, x), y))

# ---- AES with a public key: ten layers of inversion, with affine maps between them ----
gm = lambda a, b: mod(clmul(a, b), 0x11b)
INV = [0] + [next(b for b in range(256) if gm(a, b) == 1) for a in range(1, 256)]
aff = lambda x: mod(clmul(x, 0x1f), 0x101)
def aes_linear(s, mix):
    b = cut(s, 8, 16); b = [aff(b[5*i % 16]) for i in range(16)]
    return join([X(gm(c, b[i & 12 | (i+t) % 4]) for t, c in enumerate((2, 3, 1, 1))) for i in range(16)] if mix else b, 8)
AL = [matrix(lambda s: aes_linear(s, 1), 128)]*9 + [matrix(lambda s: aes_linear(s, 0), 128)]
SQ = matrix(lambda x: gm(x, x), 8)[0]
def frob(x, n): return reduce(lambda x, _: lin(SQ, x), range(n), x)
def bmul(a, b):
    p = [X(a[i] & b[t-i] for i in range(8) if 0 <= t-i < 8) for t in range(15)]
    return [X(p[t] for t in range(15) if mod(1 << t, 0x11b) >> o & 1) for o in range(8)]
def binv(x):
    x3 = bmul(x, frob(x, 1))
    return frob(bmul(bmul(x3, frob(x3, 2)), frob(bmul(x, frob(x3, 1)), 4)), 1)
def each(f, *ss): return [b for i in range(0, 128, 8) for b in f(*(s[i:i+8] for s in ss))]
F16 = (lambda S: [x for x in range(256) if frob(cut(x, 1, 8), 4) == cut(x, 1, 8) and S.add(x)])(Span())
def constants(a):
    ws = cut(a, 32, 4)
    for i in range(40):
        t = ws[-1]
        if i % 4 == 0: b = [aff(INV[x]) ^ 0x63 for x in cut(t, 8, 4)]; t = join(b[1:]+b[:1], 8) ^ mod(1 << i//4, 0x11b)
        ws.append(ws[-4] ^ t)
    return [join(ws[4*r:4*r+4], 32) ^ join([0x63]*16, 8) for r in range(1, 11)]
def trace(a, block):
    out = [block ^ a]
    for r, c in enumerate(constants(a)): out.append(aes_linear(join([INV[x] for x in cut(out[-1], 8, 16)], 8), r < 9) ^ c)
    return out
le = lambda h: int.from_bytes(bytes.fromhex(h), "little")
assert trace(le("000102030405060708090a0b0c0d0e0f"), le("00112233445566778899aabbccddeeff"))[-1] == le("69c4e0d86a7b0430d8cdb78070b4c55a")   # FIPS 197 (2001), appendix C.1
def aes_F(k, h, d):
    a, b = cut(h, 128, 2); t = trace(a, k ^ b)
    if d == 7: return t[10] ^ k, join(t[2:10:2], 128)
    hints = [Span(F16).solve(INV[gm(x, join(frob(cut(x, 1, 8), 4), 1))]) for x in cut(t[7], 8, 16)]
    return t[10] ^ k, join([t[3], t[6], join(hints, 4)], 128)

if __name__ == "__main__":
    for name in sys.argv[1:] or ("Ascon",):
        F = globals()[name](); P = Proof(*F.params); P.relation = name; k = H(F.n, "test key"); pk = F.key(H(128, "seed"), k); x = "an input"
        def attempt(y, w, cheat=None):
            c = F.circuit(pk, x, y); pi = P.prove((pk, x, y), c, w, cheat)
            return P.verify((pk, x, y), c, pi), len(pi) + F.ybits//8
        y, w = F.run(k, pk, x); ok, size = attempt(y, w)
        bad = [attempt(y ^ 1, w, "output")[0], attempt(*F.run(k ^ 1, pk, x), "key")[0]]
        bad += [attempt(y, w, c)[0] for c in ("masks", "witness")]
        print(f"{name}: {size} B with y; honest proof accepted: {ok}; cheating proofs accepted: {sum(bad)} of {len(bad)}", flush=True); assert ok and not any(bad)
