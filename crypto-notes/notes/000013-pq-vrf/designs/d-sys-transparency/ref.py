#!/usr/bin/env python3
"""Reference for the list proof (with its zero-knowledge wrapper), the lookup proofs and the anchored directory, at full parameters.
The sumcheck's prover is prover.c; the verifier is separate Python code and sees only the proof's bytes and public data.
    python3 ref.py list|time|cheat ascon|aes|anchor|carry [log2 rows]
    python3 ref.py lookup|lean ascon|aes
    python3 ref.py directory"""
import bisect, ctypes as ct, functools, hashlib, importlib.util, os, random, subprocess, sys, time
import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); SYM = os.path.join(HERE, "..", "d-symmetric"); sys.path.append(SYM)
_s = importlib.util.spec_from_file_location("symref", os.path.join(SYM, "ref.py")); R = importlib.util.module_from_spec(_s); _s.loader.exec_module(R)
import circuits as C
from crtmask import CHECKS, apply, clmul, dot
H, cut, join, X, sp, unsp, mul, PV, VV, add = R.H, R.cut, R.join, R.X, R.sp, R.unsp, R.mul, R.PV, R.VV, R.add
le = lambda b: int.from_bytes(b, "little"); rand = lambda: le(os.urandom(16))

# ---- VOLE-in-the-head with residue masks, and with further masks that pad an inner protocol's messages ----
class Transcript:
    def __init__(s, h): s.h = h
    def coin(s, *sent): s.h, c = divmod(H(384, "inner", s.h, sent), 2**128); return c
class Padded(R.Proof):
    def __init__(s, l, d, pads=0):
        super().__init__(l, d, [11]*11, *{9: (9, 106), 15: (10, 109)}[d])
        s.n += pads; s.layout = [(s.l, 11), (s.n, 312), (128, CHECKS), (128, pads), (128, d-1), (128, s.T), (256, 11), (128, 2), (32, 1)]
    def finish(s, h2, sent, wires, constraints):
        T, it = Transcript(h2), zip(sent, wires[s.l+s.d-1:])
        def read(n): m = [next(it) for _ in range(n)]; return *(pad ^ sp(x) for x, pad in m), sp(T.coin(*(x for x, _ in m)))
        fs = constraints(wires[:s.l], read)
        return T.h, s.batch(T.h, lambda _: fs, wires[:s.l])
    def prove(s, stmt, constraints, w, inner=lambda ask: 0):
        salt, tree = rand(), {1: rand()}; coms, sums, rows, res = s.expand(salt, tree)
        fix, parts = [(u ^ w) % 2**s.l for u in sums], [cut(u >> s.l, 11, s.n) for u in sums]
        us = [apply(s.G["lift"], join(p, 11)) ^ clmul(s.G["M"], rand() >> s.b) for p in zip(*parts)]
        labels = [apply(rows, g) for g in s.g]; zero = [H(s.n, "label", salt, e, L) for e, L in enumerate(labels)]
        garb = [zero[e] ^ H(s.n, "label", salt, e, L ^ w) ^ join([dot(s.G["f"][e], u) for u in us], 1) for e, L in enumerate(labels)]
        v, u = s.tags(rows, res, zero), cut(w, 1, s.l) + [sp(x) for x in us]
        h1 = H(256, 1, stmt, salt, s.layout, list(coms.values()), fix, garb); ut = s.check(h1, u); h2 = H(256, 2, h1, ut, s.check(h1, v))
        T, sent, pads = Transcript(h2), [], iter(us[s.d-1:])
        def ask(*m): m = [x ^ next(pads) for x in m]; sent.extend(m); return T.coin(*m)
        inner(ask); h, A = s.finish(h2, sent, [PV([a, b]) for a, b in zip(u, v)], constraints); A = A.c[::-1]; assert len(A) == s.d+1
        for m in range(s.d-1): A[m] ^= v[s.l+m]; A[m+1] ^= u[s.l+m]
        h3 = H(256, 3, h, A[:-1])
        for ctr in range(2**32):
            c = H(128+s.grind, 4, h3, ctr)
            if c >> 128 == 0 and len(s.copath(c)) <= s.T: break
        parts = [fix, garb, map(unsp, ut), sent, map(unsp, A[1:-1]), [tree[p] for p in s.copath(c)], [coms[s.pos[ij]] for ij in enumerate(s.hidden(c))], [c, salt], [ctr]]
        out = at = 0
        for p, (n, k) in zip(parts, s.layout): out |= join(p, n) << at; at += n*k
        return out.to_bytes((at+7)//8, "little")
    def verify(s, stmt, constraints, proof):
        if len(proof) != (sum(n*k for n, k in s.layout)+7)//8: return False
        x, parts = le(proof), []
        for n, k in s.layout: parts.append(cut(x, n, k)); x >>= n*k
        fix, garb, ut, sent, A, seeds, missing, (c, salt), (ctr,) = parts; nodes, bits = s.copath(c), c % 2**s.b
        if x or len(nodes) > s.T or any(seeds[len(nodes):]): return False
        coms, _, rows, res = s.expand(salt, dict(zip(nodes, seeds)), c, missing); rows = [r ^ fix[i//11]*(c >> i & 1) for i, r in enumerate(rows)]
        q = s.tags(rows, res, [H(s.n, "label", salt, e, apply(rows, g)) ^ garb[e]*dot(g, bits) for e, g in enumerate(s.g)])
        delta, ut, A, pw = sp(apply(s.G["lift"], bits)), [sp(a) for a in ut], [sp(a) for a in A], [1]
        for _ in range(s.d): pw.append(mul(pw[-1], delta))
        VV.pw = pw; h1 = H(256, 1, stmt, salt, s.layout, list(coms.values()), fix, garb)
        h, a0 = s.finish(H(256, 2, h1, ut, [a ^ mul(b, delta) for a, b in zip(s.check(h1, q), ut)]), sent, [VV(a, 1) for a in q], constraints); a0 = a0.up(s.d)
        for m in range(s.d-1): a0 ^= mul(q[s.l+m], pw[m]) ^ mul(A[m], pw[m+1])
        return H(128+s.grind, 4, H(256, 3, h, [a0]+A), ctr) == c

# ---- the list proof. A list is an array of bytes, one row for each entry ----
def eq(r):
    e = [1]
    for t in r: hi = [mul(v, t) for v in e]; e = [a ^ b for a, b in zip(e, hi)] + hi
    return e
def columns(a): return np.array([np.packbits(byte >> b & 1, bitorder="little") for byte in np.ascontiguousarray(a.T) for b in range(8)])
def at_point(cols, r):
    e = eq(r[8:15] + r[6:8] + r[:6] + r[15:])                  # prover.c takes the bits of the row index in the order 9-14, 7-8, 0-6, 15-
    planes = [le(np.packbits(p, bitorder="little")) for p in np.frombuffer(b"".join(x.to_bytes(128, "little") for x in e), np.uint8).reshape(-1, 128).T.copy()]
    return [le(bytes(dot(c, p) for p in planes)) for c in map(le, cols)]
def sumcheck(K, cols, nu, key, read):
    "The verifier's equations, on wires that hide the key and the messages."
    r, w, c, out = [read(0)[0] for _ in range(nu)], [0]*len(K.nodes), 0, []
    for n in K.out: w[n] ^= read(0)[0]
    for d in range(K.depth, -1, -1):
        for n, a, b in K.xors[d][::-1]: w[a] ^= w[n]; w[b] ^= w[n]
        if d == 0: break
        for m in range(nu): c1, c2, t = read(2); c = c ^ (c1 ^ c2) & r[m] ^ (c1 ^ c2 & t) & t; r[m] = t
        p, _ = read(1); c, s = c ^ p, []
        for m in range((len(K.ands[d])-1).bit_length()): c0, c2, t = read(2); p = c0 ^ (p ^ c2 ^ c2 & t) & t; s.append(t)
        A, B, la = read(2); mu, = read(0); out.append(A & B ^ p); c = c ^ A & la ^ B & mu
        for (n, a, b), e in zip(K.ands[d], eq(s)): w[a] ^= mul(mul(la, e), w[n]); w[b] ^= mul(mu, e)
    return out + [c ^ X(map(mul, at_point(cols, r), w)) ^ X(k & x for k, x in zip(key, w[K.rows:])) ^ w[K.rows+K.keys]]
@functools.cache
def library():
    os.makedirs(HERE+"/build", exist_ok=True)
    subprocess.run([*"clang -O3 -march=native -mprefer-vector-width=512 -shared -fPIC".split(), HERE+"/prover.c", "-o", HERE+"/build/prover.so"], check=True); L = ct.CDLL(HERE+"/build/prover.so")
    L.reserve(ct.c_size_t(1100 << 20)); return L
def aligned(a):
    a = np.frombuffer(b"".join(x.to_bytes(16, "little") for x in a) if type(a) is list else a.tobytes(), np.uint8)
    b = np.zeros(len(a)+2048, np.uint8); b = b[-b.ctypes.data % 64:]; b[:len(a)] = a; return b.ctypes
def vectors(cols): return aligned(cols.reshape(len(cols), -1, 64).transpose(1, 0, 2))
def run_prover(K, cols, nu, key, ask):
    r, w = [ask() for _ in range(nu)], [0]*len(K.nodes)
    for n in K.out: w[n] ^= ask()
    def oracle(p, n): ct.memmove(p, ask(*cut(le(ct.string_at(p, 32)), 128, n)).to_bytes(16, "little"), 16)
    args = aligned(np.array(K.nodes, np.int32)), len(K.nodes), vectors(cols), K.rows, bytes(key+[1]), nu, aligned(w), aligned(r), ct.CFUNCTYPE(None, ct.c_void_p, ct.c_int)(oracle)
    f = library().prove; t = time.process_time(); f(*args); return time.process_time()-t
def list_proof(K, rows, keys, spoil=lambda pi: pi):
    if len(rows).bit_count() != 1: return False, 0              # the sumcheck covers 2^nu rows, and would leave any others unchecked
    F, nu, cols, pks = type(keys[0]), len(rows).bit_length()-1, columns(rows), [k.pk for k in keys]
    P, stmt = Padded(F.l*len(keys), F.d, K.messages(nu)), (pks, H(256, K.nodes, K.out), hashlib.shake_128(rows.tobytes()).digest(32))
    def constraints(w, read):
        ws = C.split(w, F.l)
        return [f for pk, v in zip(pks, ws) for f in F.key_check(pk, v)] + sumcheck(K, cols, nu, [b for v in ws for b in F.key_bits(v)], read)
    pi = P.prove(stmt, constraints, join([k.w for k in keys], F.l), lambda ask: run_prover(K, cols, nu, [b for k in keys for b in F.key_bits(cut(k.w, 1, F.l))], ask))
    return P.verify(stmt, constraints, spoil(pi)), len(pi)

# ---- the alternating Ascon VRF ----
def arr(xs, n=40): return np.frombuffer(b"".join(x.to_bytes(n, "little") for x in xs), np.uint8).reshape(-1, n)
def E(k, h, inverse=False):
    k, x = np.ascontiguousarray(k).view("<u8").T, np.ascontiguousarray(h).view("<u8").T.copy(); U = np.uint64
    ror = lambda v, a: v >> U(a % 64) | v << U(-a % 64); up = lambda n: np.roll(x, -n, 0)
    lam = lambda m: np.array([v ^ ror(v, m*a) ^ ror(v, m*b) for v, (a, b) in zip(x, C.ROT)])
    if not inverse:
        x[1:3] ^= k
        for r in range(12):
            x[0] ^= x[4]; x[4] ^= x[3]; x[2] ^= x[1] ^ U(0xf0-15*r); x = x ^ ~up(1) & up(2); x[1] ^= x[0]; x[0] ^= x[4]; x[3] ^= x[2]; x[2] = ~x[2]
            if r == 11: x[3:] ^= k
            x = lam(1)
    else:
        for r in range(11, -1, -1):
            for m in range(6): x = lam(1 << m)
            if r == 11: x[3:] ^= k
            x[2] = ~x[2]; x[3] ^= x[2]; x[0] ^= x[4]; x[1] ^= x[0]; x = x ^ ~up(1) & (up(2) ^ ~up(3) & up(4)); x[2] ^= x[1] ^ U(0xf0-15*r); x[4] ^= x[3]; x[0] ^= x[4]
        x[1:3] ^= k
    return x.T.copy().view(np.uint8)
m320 = lambda a, b: C.gmul(a, b, C.P320)
def div320(a, b):
    for _ in range(319): b = m320(b, b); a = m320(a, b)
    return a
def by(a, u): return X(arr([m320(t, v) for v in range(256)])[u[:, i]] for i in range(40) for t in [m320(a, 1 << 8*i)])
def names(xs): return arr([H(320, "directory", x) for x in xs])
class Ascon:
    l, d, size, S = 512, 9, 40, R.Ascon()
    def __init__(s, odd=0):
        s.k, seed = rand(), rand() & ~1 | odd; y, mid = s.S.F(s.k, H(320, "K", seed))
        s.pk, s.w, s.ka = (seed, y), s.k | (s.k & s.k >> 64) << 128 | mid << 192, arr([s.k], 16)
    def key_bits(w): return w[:128]
    def key_check(pk, w): return [w[j] & w[64+j] ^ w[128+j] for j in range(64)] + Ascon.S.call(w, w[192:512], H(320, "K", pk[0]), pk[1])
    def mask(pk): return H(320, "alpha", pk) or 1, H(320, "beta", pk)
    def blocks(pk, xs): a, b = Ascon.mask(pk); return by(a, names(xs)) ^ arr([b])
    def labels(s, xs): return E(s.ka, Ascon.blocks(s.pk, xs), s.pk[0] & 1)
    def witness(s, a, y): return s.S.F(s.k, y if s.pk[0] & 1 else a)[1]
    def check(pk, w, mid, a, y): return Ascon.S.call(w, mid, *((y, a) if pk[0] & 1 else (a, y)))
    def rotation(odd, even):
        if (odd[0] & 1, even[0] & 1) != (1, 0): raise ValueError("rejected: parity")      # clients take the label's form from this bit
        (a, b), (c, d) = Ascon.mask(odd), Ascon.mask(even); g = div320(c, a); return C.ascon_rotation(g, m320(g, b) ^ d)

# ---- the AES permutation. The witness is the key, its schedule's 40 inverses, and 320 bits for each block ----
def schedule(k, inverse):
    ws = C.split(k, 32)
    for i in range(40):
        t = ws[-1]
        if i % 4 == 0:
            b = [add(C.linear(R.aff, inverse(i+j, x)), 0x63) for j, x in enumerate(C.split(t, 8))]; t = add(sum(b[1:]+b[:1], []), C.gmul(1, 1 << i//4, 0x11b))
        ws.append(add(ws[-4], t))
    return sum(ws, [])
half = lambda x, v: add(R.bmul(R.frob(x, 1), v), x)             # x^2 v = x
class Aes:
    l, d, size = 1088, 15, 16
    def __init__(s, _=0):
        s.k, seed, hints = rand(), rand(), []
        schedule(cut(s.k, 1, 128), lambda i, x: hints.append(R.INV[join(x, 1)]) or cut(hints[-1], 1, 8))
        s.pk = seed,; s.pk += tuple(map(le, s.labels([1 << 96, 2 << 96])))
        s.w = s.k | join(hints, 8) << 128 | join([s.witness(Aes.mask(s.pk) ^ i << 96, 0) for i in (1, 2)], 320) << 448
    def key_bits(w): return schedule(w[:128], lambda i, x: w[128+8*i:136+8*i])
    def key_check(pk, w):
        out = []
        def inverse(i, x): v = w[128+8*i:136+8*i]; out.extend(half(x, v) + half(v, x)); return v
        schedule(w[:128], inverse); return out + [f for i in (1, 2) for f in Aes.check(pk, w, w[128+320*i:], Aes.mask(pk) ^ i << 96, pk[i])]
    def mask(pk): return H(128, "beta", pk[0])
    def blocks(pk, xs): b = Aes.mask(pk); return arr([x ^ b for x in xs], 16)
    def labels(s, xs): return np.frombuffer(Cipher(algorithms.AES(s.k.to_bytes(16, "little")), modes.ECB()).encryptor().update(Aes.blocks(s.pk, xs).tobytes()), np.uint8).reshape(-1, 16)
    def witness(s, a, y): return R.aes_F(0, s.k | a << 128, 15)[1]
    def check(pk, w, mid, a, y):
        rk, out = [add(k, join([0x63]*16, 8)) for k in C.split(Aes.key_bits(w), 128)[1:]], []
        up, down = (lambda s, r: add(R.lin(R.AL[r][0], s), rk[r])), (lambda s, r: R.lin(R.AL[r][1], add(s, rk[r])))
        st = [add(w[:128], a), mid[:128], mid[128:256], cut(y, 1, 128)]
        for r, e, s, t in zip((0, 3, 6), (3, 6, 10), st, st[1:]):
            s, t = up(R.each(R.binv, s), r), R.each(R.binv, down(t, e-1))
            if r == 6:
                norm = [X(mid[256+4*i+j] for j in range(4) if R.F16[j] >> o & 1) for i in range(16) for o in range(8)]
                v = R.each(lambda x, n: R.bmul(R.frob(x, 4), n), s, norm); out += R.each(half, s, v); s = up(v, 7)
            out += R.each(lambda x, v: half(x, v) + half(v, x), s, down(t, e-2))
        return out
    def rotation(old, new): return C.aes_rotation(Aes.mask(old) ^ Aes.mask(new))

def lookup(key, xs, flip=0, lean=None):
    "lean = (trees, challenge bits) selects d-symmetric's slim proof."
    F, pk = type(key), key.pk; assert F is Ascon or max(xs) < 2**96
    pairs, l = [(le(a), le(y) ^ flip) for a, y in zip(F.blocks(pk, xs), key.labels(xs))], F.l + 320*len(xs)
    c = lambda w, _=0: F.key_check(pk, w) + [f for mid, p in zip(C.split(w[F.l:], 320), pairs) for f in F.check(pk, w, mid, *p)]
    w = key.w | join([key.witness(*p) for p in pairs], 320) << F.l
    if not lean: P = Padded(l, F.d); pi = P.prove((pk, pairs), c, w); return P.verify((pk, pairs), c, pi), len(pi) + F.size*len(xs)
    from lean import Lean
    P, stmt = Lean("lookup", l, F.d, *lean), (rand(), pk, pairs)
    pi = P.prove(stmt, c, w); return P.verify(stmt, c, pi), 16 + len(pi) + F.size*len(xs)

# ---- the anchored directory ----
CARRIED, REGISTERED, UPDATE = range(3)
def points(pk, ys): return np.hsplit(arr([H(1600, "entry", pk, le(y)) for y in ys], 200), 5)
def seal(r, h, u, d): return np.hstack([E(r, h[1]), u ^ E(r, h[2]), d ^ E(r, h[3])]), E(r, h[4])
def digest(pk, y, body, kind, com, epoch): return H(320, "digest", kind, com, epoch, H(256, pk, le(y), le(body)))
class Entries:
    "One epoch's entries of one kind. Auditors see y, body, com and the closing labels; u, d, r and p are secret."
    def __init__(s, key, kind, epoch, xs, d=None, y=None, closing=None):
        s.key, s.kind, s.epoch, s.u, s.closing, s.y = key, kind, epoch, names(xs), closing, key.labels(xs) if y is None else y
        s.d, s.h, s.com = 0*s.u if d is None else d, points(key.pk, s.y), [kind and H(256, rand(), x, "a value") for x in xs]
        s.r = E(key.ka, s.h[0])[:, :16]; s.body, s.p = seal(s.r, s.h, s.u, s.d)
        s.D = arr([digest(key.pk, y, b, kind, c, epoch) for y, b, c in zip(s.y, s.body, s.com)]); s.last = s.D if kind else s.d
    def anchor_rows(s): return np.hstack([s.y, s.body[:, :80]] + s.h[:3])
    def anchor_check(s):
        if s.key.pk[0] & 1: raise ValueError("rejected: parity")
        return C.anchor(*Ascon.mask(s.key.pk)), s.anchor_rows(), [s.key]
@functools.cache
def knowledge(key):
    "The proof of knowledge that is published with each key."
    P, c = Padded(512, 9), lambda w, _: Ascon.key_check(key.pk, w); pi = P.prove(key.pk, c, key.w); assert P.verify(key.pk, c, pi); return pi
def carry_rows(old, new):
    "The challenge, and the rows of the old entries and of the new anchors."
    seed = H(256, "carry", knowledge(old[0].key), knowledge(new.key), [hashlib.shake_128(a.tobytes()).digest(32) for a in [b.D for b in old+[new]] + [new.closing]]); g = cut(H(1280, seed), 320, 4)
    G = lambda p, u, d: E(arr([0], 16), by(g[0], p) ^ by(g[1], u) ^ by(g[2], d) ^ arr(g[3:]))
    m = arr([H(320, "pad", seed, i) for i in range(sum(len(b.y) for b in old+[new]))]); m, out = np.vstack([m, m[:1]]), []
    for b in old+[new]:
        n, gives, label = len(b.y), b is not new, b.closing if b is new else b.y; takes = b.kind == UPDATE or not gives; pads = E(new.key.ka, m[:n+1])
        s = G(b.p, b.u, b.last)*gives ^ G(label, b.u, b.d)*takes ^ pads[1:] ^ pads[:-1]
        out.append(np.hstack([label, b.body, b.D] + b.h + [m[:n], m[1:n+1], s[:, :20], arr([gives + 2*takes + 4*bool(b.kind)]*n, 1)])); m = m[n:]
    return g, np.vstack(out[:-1]), out[-1]
def audit(old, new, forge=False):
    if new.key.pk[0] & 1: return "rejected: parity"
    g, a, b = carry_rows(old, new); total = np.bitwise_xor.reduce(np.vstack([a, b])[:, -21:-1]); distinct = lambda ys: len(set(map(le, ys))) == len(ys)
    if forge: b[0, -21:-1] ^= total; total ^= total
    if len(new.y) != sum(len(e.y) for e in old if e.kind != UPDATE): return "rejected: count"
    if not (distinct(np.vstack([a, b])[:, :40]) and distinct(new.y)): return "rejected: repeated label"
    if total.any(): return "rejected: sum"
    if not list_proof(*new.anchor_check())[0]: return "rejected: anchor proof"
    K = C.carry(g); return "accepted" if list_proof(K, b, [new.key]*2)[0] and list_proof(K, a, [old[0].key, new.key])[0] else "rejected: carry proof"
def live(first):
    "Three epochs of updates to the first half, quarter and quarter of the names. Returns the entries, last digests and closing labels."
    out, d, p = [first], first.last.copy(), first.p.copy()
    for n in (len(d)//2, len(d)//4, len(d)//4): b = Entries(first.key, UPDATE, out[-1].epoch+1, range(n), d[:n].copy(), p[:n].copy()); out.append(b); d[:n], p[:n] = b.last, b.p
    return out, d, p
def instance(name, nu):
    xs = range(1 << nu)
    if name == "anchor": return Entries(Ascon(), REGISTERED, 0, xs).anchor_check()
    if name == "carry":
        xs = range(1 << nu-1); old, d, p = live(Entries(Ascon(), REGISTERED, 0, xs)); new = Entries(Ascon(), CARRIED, 4, xs, d, closing=p); g, rows, _ = carry_rows(old, new)
        return C.carry(g), rows, [old[0].key, new.key]
    F = dict(ascon=Ascon, aes=Aes)[name]; keys = [F(1), F(0)]
    return F.rotation(*(k.pk for k in keys)), np.hstack([k.labels(xs) for k in keys]), keys

def directory(n=2**15):
    xs = range(n); old, d, p = live(Entries(Ascon(), REGISTERED, 0, xs)); key = Ascon(); pk = key.pk
    rotate = lambda d=d, p=p, xs=xs, y=None: Entries(key, CARRIED, 4, xs, d, y, p); first = lambda a, b: np.vstack([b[:1], a[1:]]); swap = [1, 0, *xs[2:]]
    verdict = audit(old, rotate()); print("directory: honest rotation", verdict, flush=True); back = first(d, old[2].last); assert verdict == "accepted"
    for what, *args in (("last update dropped", rotate(back)), ("the same, with a forged share", rotate(back), True), ("the same, closing at its label", rotate(back, first(p, old[2].p))),
                        ("two histories swapped", rotate(d[swap], p[swap])), ("a name dropped", rotate(d[1:], p[1:], xs[1:])), ("a name replaced", rotate(xs=[n, *xs[1:]])),
                        ("an anchor at a false label", rotate(y=key.labels([n, *xs[1:]])))):
        verdict = audit(old, *args); print("  ", what + ":", verdict, flush=True); assert verdict != "accepted"
    now, d2, p2 = live(rotate()); verdict = audit(now, Entries(Ascon(), CARRIED, 8, xs, d2, closing=p2)); print("   second rotation", verdict); assert verdict == "accepted"
    leaves = {le(y): le(D) for b in now for y, D in zip(b.y, b.D)}; order = sorted(leaves); leaf = lambda at, D: H(256, "leaf", at, H(256, D))
    def halves(lo, hi, d): m = bisect.bisect_left(order, 1, lo, hi, key=lambda y: y >> 319-d & 1); return (lo, m), (m, hi)
    @functools.cache
    def node(lo, hi, d): return H(256, "node", *(node(*h, d+1) for h in halves(lo, hi, d))) if hi-lo > 1 else leaf(order[lo], leaves[order[lo]]) if hi > lo else 0
    def path(at):
        lo, hi, out = 0, len(order), []
        while hi-lo > 1: d = len(out); h, b = halves(lo, hi, d), at >> 319-d & 1; out.append(node(*h[1-b], d+1)); lo, hi = h[b]
        return out, (order[lo], H(256, leaves[order[lo]])) if hi > lo else None
    root = H(256, "root", pk, node(0, len(order), 0))
    def climbs(at, h, sibs, pk=pk):
        for d, s in list(enumerate(sibs))[::-1]: h = H(256, "node", *((s, h) if at >> 319-d & 1 else (h, s)))
        return H(256, "root", pk, h) == root
    def vacant(at, sibs, other, pk=pk): return (not other or other[0] != at) and climbs(at, H(256, "leaf", *other) if other else 0, sibs, pk)
    def denied(key, x): at = le(key.labels([x])[0]); return vacant(at, *path(at), key.pk)        # the path that goes with a direct proof under this key
    assert denied(key, n) and not denied(key, 7) and not denied(Ascon(), 7)
    def reopen(x, pk, y, d, r, *rest): body, p = seal(r[None], points(pk, [y]), names([x]), arr([d])); return digest(pk, y, body[0], *rest), p[0]
    def client(x, y, d, chain, last, past):
        "Returns the epochs of x's whole history, or None."
        epochs, want = [], d if chain and chain[0][2] == CARRIED else None
        for old_pk, at, before, r, kind, com, epoch in past:
            if not kind or reopen(x, old_pk, at, before, r, kind, com, epoch)[0] != want: return None
            epochs, want = [epoch] + epochs, before if kind == UPDATE else None
        for i, (sibs, r, kind, com, epoch) in enumerate(chain):
            D, p = reopen(x, pk, y, d, r, kind, com, epoch)
            if (kind == UPDATE) != (i > 0) or not climbs(le(y), leaf(le(y), D), sibs): return None
            y, d, epochs = p, D if kind else d, epochs + [epoch]*bool(kind)
        return epochs if chain and want is None and vacant(le(y), *last) and epochs == sorted(set(epochs)) else None
    def serve(x, stale=False):
        mine, rest = [b for b in now if x < len(b.y)], lambda b: (b.r[x], b.kind, b.com[x], b.epoch); end = mine.pop().y[x] if stale else mine[-1].p[x]
        return now[0].y[x], le(d[x]), [(path(le(b.y[x]))[0], *rest(b)) for b in mine], path(le(end)), [(b.key.pk, b.y[x], le(b.d[x]), *rest(b)) for b in old[::-1] if x < len(b.y)]
    some = range(0, n, 128); truth = lambda x: [b.epoch for b in old+now if b.kind and x < len(b.y)]
    right, stale, other = sum(client(x, *serve(x)) == truth(x) for x in some), sum(bool(client(x, *serve(x, True))) for x in some), sum(bool(client(x+1, *serve(x))) for x in some)
    absent = lookup(key, [n]); assert (right, stale, other, absent[0]) == (len(some), 0, 0, True)
    print(f"   of {len(some)} lookups: right history", right, "; accepted with the last entry withheld", stale, "; with another name's entries", other, "; absent name", absent,
          "; mean nonempty siblings", round(np.mean([sum(map(bool, path(a)[0])) for a in order[::7]]), 2), "at", len(order), "leaves")

if __name__ == "__main__":
    what, name, nu = (sys.argv[1:] + [None, 15][len(sys.argv)-2:]); nu = int(nu)
    if what not in ("directory", "list", "lookup", "lean", "cheat", "time"): sys.exit(print(__doc__, file=sys.stderr) or 2)
    os.urandom = random.Random(" ".join(sys.argv[1:])).randbytes      # these runs draw their coins from a fixed seed
    if what == "directory": directory()
    if what == "list": out = list_proof(*instance(name, nu)); print(f"list {name} 2^{nu}: (accepted, bytes) =", out); assert out[0]
    if what == "lookup":
        F = dict(ascon=Ascon, aes=Aes)[name]; xs = [15551234567 << 32 | v for v in range(3)]
        true, false = [lookup(F(odd), xs) for odd in range(1 + (F is Ascon))], lookup(F(), xs[:1], 1)
        print(f"lookup {name}: three labels", true, "false label", false); assert all(ok for ok, _ in true) and not false[0]
    if what == "lean":
        shape = dict(ascon=(9, 113), aes=(10, 115))[name]
        out = lookup(dict(ascon=Ascon, aes=Aes)[name](1), range(3), lean=shape); print(f"lean {name} {shape}: three labels", out); assert out[0]
    if what == "cheat":
        K, rows, keys = instance(name, nu); n = keys[0].size; out = {}
        bad = rows.copy(); bad[12345, n+3] ^= 4; out["one wrong bit"] = list_proof(K, bad, keys)[0]
        bad = rows.copy(); bad[[-5, -600], :n] = rows[[-600, -5], :n]; out["two labels swapped"] = list_proof(K, bad, keys)[0]      # in carry, rows of updates
        out["a message changed"] = list_proof(K, rows, keys, lambda pi: pi[:-5000] + bytes([pi[-5000] ^ 1]) + pi[-4999:])[0]
        out["false rows appended"] = list_proof(K, np.vstack([rows, rows[:512] ^ 1]), keys)[0]
        out["a zero byte added"] = list_proof(K, rows, keys, lambda pi: pi + bytes(1))[0]
        out["a zero byte removed"] = list_proof(K, rows, keys, lambda pi: pi.removesuffix(bytes(1)))[0]
        keys[-1].pk = type(keys[0])().pk; out["another public key"] = list_proof(K, rows, keys)[0]
        print(f"cheat {name}: accepted", out); assert not any(out.values())
    if what == "time":
        K, rows, keys = instance(name, nu); F, cols = type(keys[0]), columns(rows); key = [b for k in keys for b in F.key_bits(cut(k.w, 1, F.l))]
        ts = sorted(run_prover(K, cols, nu, key, Transcript(i).coin) for i in range(5))
        w, r, out = [rand() for _ in cols], [rand() for _ in range(nu)], aligned([0]); args = out, vectors(cols), len(cols), nu, aligned(w), aligned(r)
        sent = rows[:, :dict(anchor=120, carry=180).get(name)].tobytes(); t0 = time.process_time(); library().public_sum(*args); t1 = time.process_time()
        hashlib.shake_128(sent).digest(32); t2 = time.process_time()
        assert sp(le(ct.string_at(out.data, 16))) == X(map(mul, at_point(cols, [*map(sp, r)]), map(sp, w))); us = lambda t: f"{t/2**nu*1e6:.3f}"
        print(f"time {name} 2^{nu}: us a row: sumcheck {us(ts[2])} (five runs, {us(ts[0])} to {us(ts[4])}), auditor's sum {us(t1-t0)}, hashing the list {us(t2-t1)}")
