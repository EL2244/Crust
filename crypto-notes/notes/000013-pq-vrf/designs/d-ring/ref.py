#!/usr/bin/env python3
"""Slow reference implementation at full parameters. It checks completeness, degrees and byte counts, and that some naive
cheating provers fail. SHAKE stands in for every hash and generator. It is not constant time,
and its coins come from a seeded generator.
A circuit is a function on arrays over K. The verifier runs it once. The prover runs it along a line and interpolates."""
import ctypes, hashlib, math, os, random, subprocess, sys
from functools import lru_cache, reduce
from operator import xor
sys.dont_write_bytecode = True
import numpy as np, calc
from crtmask import apply, clmul, dot, gadget, mod
os.makedirs(calc.HERE+"/build", exist_ok=True)
subprocess.run(["gcc", "-O2", "-march=native", "-shared", "-fPIC", calc.HERE+"/kernel.c", "-o", calc.HERE+"/build/kernel.so"], check=True); LIB = ctypes.CDLL(calc.HERE+"/build/kernel.so")

def xof(n, *parts): return hashlib.shake_128(repr(parts).encode()).digest(n)
def H(n, *parts): return int.from_bytes(xof(-(-n//8), *parts), "little") % (1 << n)
def cut(x, n, count): return [x >> n*i & (1 << n)-1 for i in range(count)]
def join(xs, n): return sum(int(x) << n*i for i, x in enumerate(xs))
def X(xs): return reduce(xor, xs, 0)
def le(a): return int.from_bytes(bytes(a), "little")

# ---- arrays over K = F_2^128; the last axis holds two words ----
cat, total = np.concatenate, np.bitwise_xor.reduce
def K(xs): return np.array([cut(x, 64, 2) for x in xs], np.uint64).reshape(-1, 2)
def uniform(n, *parts): return np.frombuffer(xof(16*n, *parts), np.uint64).reshape(n, 2)
def bits(x, n): return K(cut(x, 1, n))
def words(x, n): return K(cut(x, 128, -(-n//128)))
def num(a): return join(a[:, 0], 1)
def ints(a): return [le(x) for x in a]
def call(name, shape, a, b, *sizes):
    arrays = [np.zeros(shape, np.uint64), np.ascontiguousarray(a), np.ascontiguousarray(b)]
    getattr(LIB, name)(*(ctypes.c_void_p(x.ctypes.data) for x in arrays), *map(ctypes.c_long, sizes)); return arrays[0]
def mul(a, b): a, b = np.broadcast_arrays(a, b); return call("products", a.shape, a, b, a.size//2)
ONE, BASIS = K([1]), K(1 << i for i in range(128))
def pack(a): return total(mul(cat([a, bits(0, -len(a) % 128)]).reshape(-1, 128, 2), BASIS), 1)
@lru_cache(None)
def inverse(x): return reduce(lambda r, i: mul(mul(r, r), K([x]) if i < 127 else ONE), range(128), ONE)
def horner(c, z): return reduce(lambda r, a: mul(r, z) ^ a, c[::-1], ONE ^ ONE)
def interpolate(f, n):
    "The n coefficients, lowest first, of the vector polynomial through f at the points 0, ..., n - 1."
    y = np.array([f(K([z])) for z in range(n)])
    for k in range(1, n): y[k:] = mul(y[k:] ^ y[k-1], np.array([inverse(z ^ k-1) for z in range(k, n)]))
    for k in range(n-2, -1, -1): y[k:-1] ^= mul(y[k+1:], K([k]))
    return y

class Wires:
    "One description of a circuit both makes the witness and lists the constraints."
    def __init__(s, given=None, line=None): s.given, s.line, s.zero, s.got = given, line, [], K([])
    def take(s, n, make):
        w = make() if s.given is None else s.given[len(s.got):][:n]; s.got = cat([s.got, w]); return w
    def equal(s, a, b=np.uint64(0)): s.zero.append(a ^ b)
    def one_hot(s, b, index):
        w = s.take(b-1, lambda: bits(index(), b-1)); s.equal(mul(w[1:], np.bitwise_xor.accumulate(w)[:-1])); return cat([w, total(w) ^ ONE])

# ---- VOLE-in-the-head with d-symmetric's residue masks ----
class Proof:
    def __init__(s, p):
        s.l, s.d = p["witness"], p["d"]; s.id = dict(s.__dict__, **p["params"])
        tau, s.b, s.grind, s.T = (s.id[k] for k in ("tau", "depth", "grind", "t_open"))
        s.n, s.depths = s.d+3, [s.b//tau+(i < s.b % tau) for i in range(tau)]
        order = [(i, j) for j in range(1 << s.depths[0]) for i, b in enumerate(s.depths) if j < 1 << b]
        s.pos, s.at, s.G = {ij: len(order)+t for t, ij in enumerate(order)}, [sum(s.depths[:i]) for i in range(tau)], gadget(s.depths)
        s.g = [join([dot(g, c) for c in s.G["lift"]], 1) for g in s.G["g"]]
        s.layout = [(128, 1), (s.l, tau), (s.n, 312), (128, 4), (128, s.d-1), (128, s.T), (256, tau), (128, 1), (32, 1)]
    def hidden(s, c): return [c >> a & (1 << b)-1 for a, b in zip(s.at, s.depths)]
    def copath(s, c):
        path = {p >> t for ij in enumerate(s.hidden(c)) for p in [s.pos[ij]] for t in range(p.bit_length())}
        return sorted(p ^ 1 for p in path if p > 1 and p ^ 1 not in path)
    def expand(s, h0, tree, c=0, missing=None):
        for p in range(2, len(s.pos)):
            if p in tree: tree[2*p], tree[2*p+1] = cut(H(256, "tree", h0, p, tree[p]), 128, 2)
        coms, sums, rows, res = {}, [], [], [0]*s.n
        for i, (b, di) in enumerate(zip(s.depths, s.hidden(c))):
            t = [0]*(1 << b)
            for j in range(1 << b):
                p = s.pos[i, j]; t[j ^ di], coms[p] = divmod(H(256+s.l+s.n*b, "leaf", h0, p, tree[p]) if p in tree else missing[i], 2**256)
            for e in range(b):
                row = X(t[1::2]); t = [x ^ y for x, y in zip(t[::2], t[1::2])]; rows.append(row % (1 << s.l))
                for m, part in enumerate(cut(row >> s.l, b, s.n)): res[m] ^= mod(part << e, s.G["mods"][i]) << s.at[i]
            sums.append(t[0])
        return coms, sums, rows, res
    def tags(s, rows, res, products):
        column = lambda xs, c: join([x >> c & 1 for x in xs], 1)
        return K([apply(s.G["lift"], column(rows, c)) for c in range(s.l)] + [apply(s.G["Wt"], res[m]) ^ apply(s.G["W"], column(products, m)) for m in range(s.n)])
    def check(s, h1, a): return total(mul(uniform(4*len(a)-16, "R", h1).reshape(4, -1, 2), a[:-4]), 1) ^ a[-4:]
    def batch(s, h2, circuit, y, z, line=None):
        "The masked sum of the constraints, divided by X^d, at X = 1/z. The array y holds the lines divided by X."
        W = Wires(y, line and (*line, z)); circuit(W)
        W.equal(mul(y, y)[:s.l], y[:s.l]); f, masks = cat(W.zero), y[s.l:-4][::-1]
        return total(mul(uniform(len(f), "chi", h2), f)) ^ mul(horner(masks, z), z)

    def prove(s, stmt, circuit, honest=True):
        W = Wires(); circuit(W); assert len(W.got) == s.l
        salt, tree = random.getrandbits(128), {p: random.getrandbits(128) for p in (2, 3)}; h0 = H(256, 0, s.id, stmt, salt)
        coms, sums, rows, res = s.expand(h0, tree)
        w = num(W.got); fix = [(u ^ w) % (1 << s.l) for u in sums]
        us = [apply(s.G["lift"], sum(cut(u >> s.l, b, s.n)[m] << a for u, b, a in zip(sums, s.depths, s.at))) ^ clmul(s.G["M"], random.getrandbits(128-s.b)) for m in range(s.n)]
        labels = [apply(rows, g) for g in s.g]; zero = [H(s.n, "label", h0, e, L) for e, L in enumerate(labels)]
        garb = [zero[e] ^ H(s.n, "label", h0, e, L ^ w) ^ join([dot(s.G["f"][e], u) for u in us], 1) for e, L in enumerate(labels)]
        u, v, h1 = cat([bits(w, s.l), K(us)]), s.tags(rows, res, zero), H(256, 1, h0, coms, fix, garb)
        alpha = ints(s.check(h1, u))
        h2 = H(256, 2, h1, alpha, ints(s.check(h1, v)))
        top, *A, beyond = ints(interpolate(lambda z: s.batch(h2, circuit, u ^ mul(v, z), z, (u, v)), s.d+2))
        assert beyond == 0 and (top == 0 or not honest)
        h3 = H(256, 3, h2, A)
        ctr, c = next((t, c) for t in range(2**32) for c in [H(128+s.grind, 4, h3, t)] if c >> 128 == 0 and c % (1 << s.b) and len(s.copath(c)) <= s.T)
        parts = [[salt], fix, garb, alpha, A[:-1], [tree[p] for p in s.copath(c)], [coms[s.pos[ij]] for ij in enumerate(s.hidden(c))], [c], [ctr]]
        out = at = 0
        for p, (n, k) in zip(parts, s.layout): out |= join(p, n) << at; at += n*k
        return out.to_bytes(-(-at//8), "little")
    def verify(s, stmt, circuit, proof):
        if len(proof) != (sum(n*k for n, k in s.layout)+7)//8: return False
        x, parts = le(proof), []
        for n, k in s.layout: parts.append(cut(x, n, k)); x >>= n*k
        (salt,), fix, garb, alpha, A, seeds, missing, (c,), (ctr,) = parts
        h0, nodes, index = H(256, 0, s.id, stmt, salt), s.copath(c), c % (1 << s.b)
        if x or not index or len(nodes) > s.T or any(seeds[len(nodes):]): return False
        coms, _, rows, res = s.expand(h0, dict(zip(nodes, seeds)), c, missing)
        for f, a, b in zip(fix, s.at, s.depths):
            for r in range(a, a+b): rows[r] ^= f*(c >> r & 1)
        q = s.tags(rows, res, [H(s.n, "label", h0, e, apply(rows, g)) ^ garb[e]*dot(g, index) for e, g in enumerate(s.g)])
        delta, h1 = K([apply(s.G["lift"], index)]), H(256, 1, h0, coms, fix, garb); z = inverse(le(delta))
        h2 = H(256, 2, h1, alpha, ints(s.check(h1, q) ^ mul(K(alpha), delta)))
        last = horner(cat([s.batch(h2, circuit, mul(q, z), z), K(A+[0])])[::-1], delta)
        return H(128+s.grind, 4, H(256, 3, h2, A+ints(last)), ctr) == c

# ---- Ascon; bit 64 i + j of a state is bit j of lane i ----
def chi(a, undo):
    r = lambda k: np.roll(a, -k, -3)
    return a ^ mul(r(1) ^ ONE, r(2) ^ mul(r(3) ^ ONE, r(4)) if undo else r(2))
def sbox(s, undo=False):
    a, steps = s.reshape(5, 64, 2).copy(), [(0, 4), (4, 3), (2, 1), "chi", (1, 0), (0, 4), (3, 2), (2, None)]
    for t in steps[::-1] if undo else steps:
        if t == "chi": a = chi(a, undo)
        else: a[t[0]] ^= ONE if t[1] is None else a[t[1]]
    return a.reshape(320, 2)
def linear(s, undo=False):
    for e in range(6 if undo else 1):
        s = cat([x ^ np.roll(x, -a << e, 0) ^ np.roll(x, -b << e, 0) for x, (a, b) in zip(s.reshape(5, 64, 2), ((19, 28), (61, 39), (1, 6), (10, 17), (7, 41)))])
    return s
RC = [bits(0xf0-15*r << 128, 320) for r in range(12)]
def ascon(s, a, b):
    "From the state after round a to the state after round b, in either direction."
    for r in range(a, b): s = linear(sbox(s ^ RC[r]))
    for r in range(b, a)[::-1]: s = sbox(linear(s, True), True) ^ RC[r]
    return s
assert num(ascon(bits(0x0000080100cc0002, 320), 0, 12)) % 2**64 == 0x9b1e5494e934d681       # Ascon-Hash256's initial state, as SP 800-232 lists it

# ---- the function. run gives (pk, v). circuit checks v, and returns pk as wires. ----
def point(*x): return bits(H(320, *x), 320)
def place(k, lanes): return cat([cat([k, bits(0, 320)])[64*i:][:64] for i in lanes])          # 4 stands for an empty lane
def rounds(W, s, cuts, back, end=None):
    for a, b in zip(cuts, cuts[1:]):
        t = end if b == cuts[-1] and end is not None else W.take(320, lambda: ascon(s, a, b))
        W.equal(ascon(s, a, b-back), ascon(t, b, b-back)); s = t
    return s
class Ascon:
    n, width, IN, OUT = 160, 320, (0, 4, 2, 4, 1), (4, 4, 4, 0, 1)
    def mask(s, k): return linear(place(k, s.OUT))
    def F(s, k, h): return num(ascon(h ^ place(k, s.IN), 0, 12) ^ s.mask(k))
    def key(s, k): return s.F(k, point("key"))
    def run(s, k, x): k = bits(k, s.n); return s.key(k), s.F(k, point("input", x))
    def affine(s, public, lanes, w, undo):
        "An S-box layer on a public state plus the key is affine in k1, k2, k3 and k1 AND k2."
        a, b, c, d, e = (sbox(public ^ place(np.repeat(bits(i, 3), 64, 0), lanes), undo) for i in range(5))
        return a ^ X(mul(t, place(w, [i]*5)) for i, t in enumerate((a ^ b, a ^ c, a ^ e, a ^ b ^ c ^ d)))
    def first(s, h, w): return linear(s.affine(h ^ RC[0], s.IN, w, False))
    def last(s, v, w): return s.affine(linear(v, True), s.OUT, w, True) ^ RC[11]
    def circuit(s, W, x, v, secret):
        k = W.take(160, lambda: bits(secret, 160)); both = W.take(64, lambda: mul(k[:64], k[64:128]))
        W.equal(both, mul(k[:64], k[64:128])); w = cat([k, bits(0, 32), both])
        rounds(W, s.first(point("input", x), w), (1, 6, 11), 2, s.last(bits(v, 320), w))
        return ascon(rounds(W, s.first(point("key"), w), (1, 6, 11), 2), 11, 12) ^ s.mask(w)

# ---- membership. Each circuit takes public data, then the prover's secrets (None for the verifier). ----
def lookup(ring, hots):
    rows = ring[np.minimum(np.arange(math.prod(map(len, hots))), len(ring)-1)]
    for h in hots: rows = total(mul(rows.reshape(-1, len(h), *ring.shape[1:]), h[:, None]), 1)
    return rows[0]
def selected(W, sizes, digits): return [W.one_hot(b, lambda: digits[a]) for a, b in enumerate(sizes)]
def in_table(ring, sizes, digits=None): return lambda W, pk: W.equal(pack(pk), lookup(ring, selected(W, sizes, digits)))
def through_host(ring, sizes, digits, own, lie):
    @lru_cache(1)
    def host(slopes, intercepts):
        return interpolate(lambda z: lookup(ring, selected(Wires(K(slopes) ^ mul(K(intercepts), z)), sizes, None)), len(sizes)+1)[1:] ^ K([lie])
    def device(W, pk):
        at = len(W.got); selected(W, sizes, digits)
        if W.line: W.equal(pack(pk), horner([own, *host(*(tuple(ints(a[at:len(W.got)])) for a in W.line[:2]))], W.line[2]))
    return device

# ---- tests ----
SCOPE = "a scope"
def attempt(p, F, k, ring, prover, verifier, honest=False, false=0, message="m"):
    P, v = Proof(p), F.run(k, SCOPE)[1] ^ false
    pi = P.prove((ring, SCOPE, "m", v), lambda W: prover(W, F.circuit(W, SCOPE, v, k)), honest)
    assert len(pi)+p["parts"]["value"] == p["bytes"]
    check = lambda pi: P.verify((ring, SCOPE, message, v), lambda W: verifier(W, F.circuit(W, SCOPE, v, None)), pi)
    assert not (honest and check(pi+b"\0")); return check(pi)
def report(name, p, F, k, *rest, cheats=True, **more):
    assert attempt(p, F, k, *rest, honest=True)
    if cheats: more.update(outsider=attempt(p, F, k ^ 1 << F.n-1, *rest), false_value=attempt(p, F, k, *rest, false=1), other_message=attempt(p, F, k, *rest, message="n"))
    assert not any(more.values()); print(f"{name}: accepted, {p['bytes']} B; rejected {len(more)}:", *more, flush=True)
def tables():
    F, p, k = Ascon(), calc.table(10), random.getrandbits(160); pk, sizes = words(F.run(k, SCOPE)[0], F.width), calc.selector(1024, p["d"])
    ring = np.array([words(random.getrandbits(F.width), F.width) for _ in range(1024)]); ring[777] = pk
    digits = [1 << 777//math.prod(sizes[:a]) % b for a, b in enumerate(sizes)]; h, V = H(256, bytes(ring)), in_table(ring, sizes)
    summed = ring.copy(); summed[777] = ring[0]; summed[0] = pk ^ ring[1] ^ ring[sizes[0]-1]
    three = attempt(p, F, k, H(256, bytes(summed)), in_table(summed, sizes, [3]+[1]*9), in_table(summed, sizes))
    report("through a host", p, F, k, h, through_host(ring, sizes, digits, pk, 0), V, cheats=False, lying_host=attempt(p, F, k, h, through_host(ring, sizes, digits, pk, 1), V))
    report("table, 2^10, ascon", p, F, k, h, in_table(ring, sizes, digits), V, sum_of_three_keys=three)
if __name__ == "__main__": random.seed("tables"); tables()
