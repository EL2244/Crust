#!/usr/bin/env python3
"""The slim proof (README, section 2): its price, and a slow reference with hashed trees for the VRFs.
  price(bits, degree, ms)       fewest bytes within ms of proving, the relation's own work not counted
  python3 lean.py [name ...]    checks completeness, degrees and byte counts, and that some cheats fail
The first 128 witness bits are the trees' offset, and must be as hard to guess as an AES key. The proof is sound, but
is a proof of knowledge only with com=32. The reference is not constant time."""
import importlib.util, math, os, sys
from functools import lru_cache, reduce
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.append(HERE)
from crtmask import PRODUCTS, Span, apply, clmul, dot, gadget, mod
_s = importlib.util.spec_from_file_location("symmetric_ref", HERE+"/ref.py"); R = importlib.util.module_from_spec(_s); _s.loader.exec_module(R)
H, X, PV, VV, add, cut, each, join, lin, mul, sp, unsp = (getattr(R, n) for n in "H X PV VV add cut each join lin mul sp unsp".split())

# ---- prices ----
def masks(degree): return 4 if degree == 2 else degree+3
def split(tau, b): return [b//tau + (i < b % tau) for i in range(tau)]
@lru_cache(None)
def openings(depth, com):
    "log2 of Lemma 2's bound on one tree's openings. The union is over 2^128 seeds, 2N nodes and at most 32 trees."
    half = 2**(depth-1); mean = half*2.**(128-8*com); x = math.ceil(mean)+1
    while x*math.log(x/mean)-x+mean < (135+128+depth+1+5)*math.log(2): x += 1
    return math.log2(2*(half+x))
def line_error(depths, com): return 3*sum(openings(n, com) for n in depths)-math.log2(6)-512
def parts(bits, degree, tau, b, com, lam=128):
    return dict(seeds=lam//8*b, commitments=tau*com, witness=tau*math.ceil((bits-lam)/8),
                masks=masks(degree)*(lam+PRODUCTS[lam])//8, challenge=math.ceil(b/8)+4)
def candidates(bits, degree, tree="aes"):
    "AES times are fitted to lean.c. SHAKE times are eight-lane unit costs from model/timings.md, doubled."
    for tau in range(5, 19):
        for b in range(max(7*tau, math.ceil(103+math.log2(degree))), 128):
            depths = split(tau, b); com = next((c for c in range(17, 33) if line_error(depths, c) <= -128), None)
            if not com or depths[0] > 22: continue
            tape = lambda n: 8*com+bits-128+masks(degree)*n
            leaf = lambda n: 6.5+1.82*(2+math.ceil(tape(n)/128)) if tree == "aes" else 2*(58.8+53.4*math.ceil(tape(n)/1344))
            verify = (sum(leaf(n)*2**n for n in depths) + (30e3+60*bits if tree == "aes" else 100e3+150*bits))/1e6
            trials, p = degree*2.**(128-b), parts(bits, degree, tau, b, com)
            yield dict(bytes=sum(p.values()), prove=verify+trials*(2.7 if tree == "aes" else 106.8)/1e6, verify=verify, tau=tau, b=b,
                       com=com, depths=depths, leaves=sum(2**n for n in depths), trials=trials, parts=p)
def price(bits, degree, ms, tree="aes"):
    "Bytes exclude the value, which also serves as the salt."
    return min((p for p in candidates(bits, degree, tree) if p["prove"] <= ms), key=lambda p: (p["bytes"], p["prove"]), default=None)

# ---- the proof ----
class Lean:
    hidden, tags = R.Proof.hidden, R.Proof.tags
    def __init__(s, relation, l, d, tau, b, com=17):
        s.l, s.d, s.b, s.com, s.depths, s.n = l, d, b, 8*com, split(tau, b), masks(d)
        assert line_error(s.depths, com) <= -128
        s.id, s.G, s.at = (relation, l, d, tau, b, com), gadget(s.depths), [sum(s.depths[:i]) for i in range(tau)]
        s.g = [join([dot(g, c) for c in s.G["lift"]], 1) for g in s.G["g"]]
        s.layout = [(l-128, tau), (s.n, 312), (128, 4), (128, s.n-4), (128, b), (s.com, tau), (b, 1), (32, 1)]
    def salt(s, stmt): return H(256, "salt", s.id, stmt)
    def copath(s, c): return [(i, ((1 << n)+j >> h) ^ 1) for i, (n, j) in enumerate(zip(s.depths, s.hidden(c))) for h in range(n)]
    def expand(s, salt, tree, c=0, missing=None):
        coms, sums, rows, res = [], [], [], [0]*s.n
        for i, (n, di) in enumerate(zip(s.depths, s.hidden(c))):
            for p in range(2, 1 << n):
                if (i, p) in tree: a = H(128, "node", salt, i, p, tree[i, p]); tree[i, 2*p], tree[i, 2*p+1] = a, a ^ tree[i, p]
            t = [0]*(1 << n); coms.append([])
            for j in range(1 << n):
                leaf = tree.get((i, (1 << n)+j))
                if leaf is None: coms[i].append(missing[i]); continue
                tape, com = divmod(H(s.com+s.l-128+s.n*n, "leaf", salt, i, j, leaf), 1 << s.com)
                coms[i].append(com); t[j ^ di] = leaf | tape << 128
            for e in range(n):
                row = X(t[1::2]); t = [x ^ y for x, y in zip(t[::2], t[1::2])]; rows.append(row % (1 << s.l))
                for m, part in enumerate(cut(row >> s.l, n, s.n)): res[m] ^= mod(part << e, s.G["mods"][i]) << s.at[i]
            sums.append(t[0])
        return coms, sums, rows, res
    def lines(s, h1, tags, quadratic):
        return [X(mul(sp(H(128, "R", h1, t, c)), x) for c, x in enumerate(tags[:-4]+quadratic)) ^ tags[t-4] for t in range(4)]
    def batch(s, h2, high): return X(f & sp(H(128, "chi", h2, i)) for i, f in enumerate(high))
    def draw(s, h, ctr): return H(64, "grind", h, ctr) < 2**(s.b-64)//s.d and H(s.b, "delta", h, ctr)

    def prove(s, stmt, circuit, w, extra=0, cheat=None):
        "A statement must always get the same witness and the same extra, and so the same proof."
        salt, offset, tree = s.salt(stmt), w % 2**128, {}
        for i in range(len(s.depths)): a = H(128, "coins", salt, offset, i); tree[i, 2], tree[i, 3] = a, a ^ offset ^ (cheat == "offset" and i == 1)
        coms, sums, rows, res = s.expand(salt, tree)
        fix = [(u ^ w) % (1 << s.l) >> 128 for u in sums]
        us = [apply(s.G["lift"], sum(cut(u >> s.l, n, s.n)[m] << a for u, n, a in zip(sums, s.depths, s.at)))
              ^ clmul(s.G["M"], H(128-s.b, "coins", salt, offset, -1-m)) for m in range(s.n)]
        labels = [apply(rows, g) % 2**128 for g in s.g]; zero = [H(s.n, "label", salt, e, L) for e, L in enumerate(labels)]
        garb = [zero[e] ^ H(s.n, "label", salt, e, L ^ offset) ^ join([dot(s.G["f"][e], u) for u in us], 1) ^ (cheat == "masks") for e, L in enumerate(labels)]
        v, u = s.tags(rows, res, zero), cut(w, 1, s.l)+[sp(x) for x in us]
        ws = [PV([a, b]) for a, b in zip(u[:s.l], v)]; fs = circuit(ws)+[x & x ^ x for x in ws]
        assert max(len(f.c) for f in fs) == s.d+1 and (cheat or not any(f.c[0] for f in fs))
        low = [f.c+[0] for f in fs if len(f.c) <= 3]
        h = H(256, 1, salt, coms, fix, garb, extra); alpha = s.lines(h, u, [c[1] for c in low])
        h, A = H(256, 2, h, alpha, s.lines(h, v, [c[2] for c in low])), []
        if s.d > 2:
            A = s.batch(h, [f for f in fs if len(f.c) > 3]).c[:0:-1]
            for m in range(s.d-1): A[m] ^= v[s.l+m]; A[m+1] ^= u[s.l+m]
            h = H(256, 3, h, A)
        ctr = next(t for t in range(2**32) if s.draw(h, t)); c = s.draw(h, ctr)
        fields = [fix, garb, map(unsp, alpha), map(unsp, A[1:]), [tree[p] for p in s.copath(c)], [row[j] for row, j in zip(coms, s.hidden(c))], [c], [ctr]]
        out = at = 0
        for p, (n, k) in zip(fields, s.layout): out |= join(p, n) << at; at += n*k
        return out.to_bytes((at+7)//8, "little")

    def verify(s, stmt, circuit, proof, extra=0):
        if len(proof) != (sum(n*k for n, k in s.layout)+7)//8: return False
        x, fields = int.from_bytes(proof, "little"), []
        for n, k in s.layout: fields.append(cut(x, n, k)); x >>= n*k
        fix, garb, alpha, A, seeds, missing, (c,), (ctr,) = fields
        if x or not c: return False
        salt = s.salt(stmt); coms, _, rows, res = s.expand(salt, dict(zip(s.copath(c), seeds)), c, missing)
        for f, a, n in zip(fix, s.at, s.depths):
            for r in range(a, a+n): rows[r] ^= (f << 128)*(c >> r & 1)
        q = s.tags(rows, res, [H(s.n, "label", salt, e, apply(rows, g) % 2**128) ^ garb[e]*dot(g, c) for e, g in enumerate(s.g)])
        delta, alpha, A = sp(apply(s.G["lift"], c)), [sp(a) for a in alpha], [sp(a) for a in A]; VV.pw = pw = [1]
        for _ in range(s.d): pw.append(mul(pw[-1], delta))
        ws = [VV(a, 1) for a in q[:s.l]]; fs = circuit(ws)+[x & x ^ x for x in ws]
        h = H(256, 1, salt, coms, fix, garb, extra)
        h = H(256, 2, h, alpha, [z ^ mul(a, delta) for z, a in zip(s.lines(h, q, [f.up(2) for f in fs if f.d <= 2]), alpha)])
        if s.d > 2:
            a0 = s.batch(h, [f for f in fs if f.d > 2]).up(s.d)
            for m in range(s.d-1): a0 ^= mul(q[s.l+m], pw[m]) ^ mul(A[m], pw[m+1])
            h = H(256, 3, h, [a0]+A)
        return s.draw(h, ctr) == c

# ---- AES circuits. One description both makes the witness and lists the constraints; the values come from OpenSSL. ----
def aes(key, bits, block):
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
    return int.from_bytes(Cipher(algorithms.AES(key.to_bytes(bits//8, "little")), modes.ECB()).encryptor().update(block.to_bytes(16, "little")), "little")
AFF, C63 = R.matrix(R.aff, 8)[0], join([0x63]*16, 8)
half = lambda x, v: add(R.bmul(R.frob(x, 1), v), x)             # x^2 v = x
class Circuit:
    def __init__(s, w, at): s.w, s.at, s.out = w, at, []
    def take(s, n, make):
        if len(s.w) == s.at: s.w += make()
        s.at += n; return s.w[s.at-n:s.at]
    def inverse(s, x): v = s.take(8, lambda: R.binv(x)); s.out += half(x, v)+half(v, x); return v
    def hinted(s, x):
        h = s.take(4, lambda: cut(Span(R.F16).solve(R.INV[join(R.bmul(x, R.frob(x, 4)), 1)]), 1, 4))
        v = R.bmul(R.frob(x, 4), [X(h[j] for j in range(4) if R.F16[j] >> o & 1) for o in range(8)]); s.out += half(x, v); return v
    def encrypt(s, keys, block, end, plan):
        "Each word of the plan ends at a committed state. An S-box layer is evaluated (0), hinted (4) or only checked (*)."
        L = lambda r: R.AL[9 if r == len(keys)-2 else 0]
        up = lambda x, r: add(add(lin(L(r)[0], x), C63), keys[r+1]); down = lambda x, r: lin(L(r)[1], add(add(x, C63), keys[r+1]))
        x, r = add(keys[0], block), 0
        for word in plan.split():
            e = r+len(word); before, after = word.split("*")
            t = goal = end if e == len(keys)-1 and end else s.take(128, lambda: reduce(lambda x, i: up(each(R.binv, x), i), range(r, e), x))
            for how in before: x = up(each(s.hinted if how == "4" else R.binv, x), r); r += 1
            if after: t = each(R.binv, down(t, e-1))
            s.out += each(lambda a, b: half(a, b)+half(b, a), x, down(t, r)); x, r = goal, e
        return x
def schedule(key, inverse):
    ws, rc = [key[i:i+32] for i in range(0, len(key), 32)], 1; nk = len(ws)
    while len(ws) < 4*(nk+7):
        t = ws[-1]
        if len(ws) % nk == 0: t = add([b for i in (8, 16, 24, 0) for b in add(lin(AFF, inverse(t[i:i+8])), 0x63)], rc); rc = R.gm(rc, 2)
        ws.append(add(ws[-nk], t))
    return [sum(ws[i:i+4], []) for i in range(0, len(ws), 4)]
DEEP = "0*0 0*0 04*0"
class AesSum:
    n, ybits, params = 128, 128, (1856, 15)
    def run(s, k, pk, x): y = s.value(k, pk, x); C = Circuit(cut(k, 1, s.n), s.n); s.build(C, pk, x, y); return y, join(C.w, 1)
    def circuit(s, pk, x, y):
        def constraints(w): C = Circuit(w, s.n); s.build(C, pk, x, y); assert C.at == len(w); return C.out
        return constraints
    def key(s, seed, k): return seed, *(aes(k, 128, H(128, "K", seed) ^ i) for i in (0, 1))
    def value(s, k, pk, x): return X(aes(k, 128, a) for a in cut(H(256, "F", pk, x), 128, 2))
    def sum(s, C, keys, pk, x, y, plan): a, b = cut(H(256, "F", pk, x), 128, 2); C.encrypt(keys, b, add(C.encrypt(keys, a, None, plan), y), plan)
    def build(s, C, pk, x, y):
        keys = schedule(C.w[:128], C.inverse); s.sum(C, keys, pk, x, y, DEEP)
        for i in (0, 1): C.encrypt(keys, H(128, "K", pk[0]) ^ i, cut(pk[1+i], 1, 128), DEEP)
class AesMode(AesSum):
    params = (1152, 15)
    def F(s, k, bits, *point): a, b = divmod(H(bits+128, *point), 2**128); return aes(a, bits, k ^ b) ^ k
    def call(s, C, y, plan, bits, *point):
        a, b = divmod(H(bits+128, *point), 2**128); C.encrypt(schedule(cut(a, 1, bits), R.binv), add(C.w[:128], b), add(C.w[:128], y), plan)
    def key(s, seed, k): return seed, *(s.F(k, 128, "K", seed, i) for i in (0, 1))
    def value(s, k, pk, x): return s.F(k, 192, "F", pk, x)
    def build(s, C, pk, x, y):
        s.call(C, y, "0*0 "*4, 192, "F", pk, x)
        for i in (0, 1): s.call(C, pk[1+i], DEEP, 128, "K", pk[0], i)

# ---- the Ascon VRF (README, section 3). R.Ascon is its 128-bit form, which is five bits short. ----
def taps(*seed): return [[i for i in range(200) if r >> i & 1] for r in cut(H(160*200, *seed), 200, 160)]
class SelfBindingAscon:
    n, ybits, params = 136, 320, (840, 9)
    def lift(s, k): return k % 2**128 | (k & k >> 64) % 2**64 << 128 | k >> 128 << 192            # k1, k2, k1 AND k2, k3
    def half(s, k, h): k1, k2, k3 = cut(k, 64, 3); return R.fwd(cut(h ^ join((k1, 0, k3, 0, k2), 64), 1, 320), range(6))
    def key(s, seed, k):
        z, w = R.fwd(s.half(k, H(320, "K", seed)), range(6, 11)), cut(s.lift(k), 1, 200); p1 = join(add(z[:160], lin(taps("M1", seed), w)), 1)
        return seed, p1, join(add(z[160:], lin(taps("M2", seed, p1), w)), 1)
    def run(s, k, pk, x):
        mid = s.half(k, H(320, "F", pk, x)); y = add(R.fwd(mid, range(6, 12)), lin(R.LAM, cut(k % 2**128 << 192, 1, 320)))
        return join(y, 1), s.lift(k) | join(s.half(k, H(320, "K", pk[0])), 1) << 200 | join(mid, 1) << 520
    def call(s, w, mid, h, last):
        first, p = [0]*320, cut(h ^ R.RC[0], 1, 320)
        for j in range(64):
            a = R.anf([R.SB[join(p[j::64], 1) ^ (k & 5 | (k & 2) << 3)] for k in range(8)]); assert not any(a[5:])
            first[j::64] = [X(m for m, c in zip([1]+w[j:200:64], a) if c >> i & 1) for i in range(5)]
        return add(R.fwd(lin(R.LAM, first), (1, 2, 3)), R.back(mid, (5, 4))) + add(R.fwd(mid, (6, 7, 8)), R.back(last, (10, 9)))
    def circuit(s, pk, x, y):
        M = taps("M1", pk[0])+taps("M2", *pk[:2])
        return lambda w: ([w[j] & w[64+j] ^ w[128+j] for j in range(64)] + s.call(w, w[200:520], H(320, "K", pk[0]), add(lin(M, w), pk[1] | pk[2] << 160)) +
                          s.call(w, w[520:], H(320, "F", pk, x), add(R.keyed_layer(R.SBI, lin(R.LAMI, cut(y, 1, 320)), 3, w), R.RC[11])))

FUNCTIONS = {"ascon-self-binding": SelfBindingAscon, "ascon": R.Ascon, "aes-sum": AesSum, "aes-mode": AesMode}
def attempt(F, P, pk, x, y, w, cheat=None):
    stmt, circuit = (pk, x, y), F.circuit(pk, x, y)
    proof = P.prove(stmt, circuit, w, cheat=cheat)
    return P.verify(stmt, circuit, proof), len(proof)+F.ybits//8

if __name__ == "__main__":
    import json
    chosen = json.load(open(HERE+"/params.json"))               # written by calc.py
    for name in sys.argv[1:] or FUNCTIONS:
        F = FUNCTIONS[name](); k = H(F.n, "test key"); pk = F.key(H(128, "seed"), k); x = "an input"; y, w = F.run(k, pk, x)
        *shape, size = chosen[name]; ok, got = attempt(F, Lean(name, *F.params[:2], *shape), pk, x, y, w); assert ok and got == size
        P = Lean(name, *F.params[:2], 14, 120)
        bad = [attempt(F, P, pk, x, y ^ 1, w, "value")[0], attempt(F, P, pk, x, *F.run(k ^ 1, pk, x), "key")[0]]
        if name in ("ascon-self-binding", "ascon"): bad += [attempt(F, P, pk, x, y, w, c)[0] for c in ("masks", "offset")]
        print(f"{name}: (tau, b, com) = {tuple(shape)}, {got} B, accepted; cheating proofs accepted: {sum(bad)} of {len(bad)}", flush=True); assert not any(bad)
        if name == "aes-sum":
            *shape, size = chosen["aes-sum, 40 ms"]; ok, got = attempt(F, Lean(name, *F.params[:2], *shape), pk, x, y, w); assert ok and got == size
            print(f"{name}, at the set for hashed trees and 40 ms: (tau, b, com) = {tuple(shape)}, {got} B, accepted", flush=True)
