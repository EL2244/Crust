#!/usr/bin/env python3
"""Residue masks, as in FAEST v3, for VOLE-in-the-head over F_2 (README, section 2).
  price(witness_bits, degree, preset="small" or budget=ms, level=1, mults=0)   as model/voleith.py
  gadget(depths)   the explicit bilinear algorithm, used by ref.py"""
import json, math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))+"/../../model")
import voleith as V

CHECKS = 4
PRODUCTS = {128: 312, 192: 312 + 3*64, 256: 312 + 3*128}    # further places have degree 8 and cost 24
EXTRA_MS = (0.12, 0.08)     # 624 or 312 short hashes and the linear maps, doubled as in timings.md

def price(bits, degree, preset="small", level=1, budget=None, **kw):
    lam, old = V.LAMBDA[level], (V._price, V._vole_layout)
    for s in ("small", "fast"): V._faest(s, lam), V._faest(s, 128)     # fill the caches before patching
    count = degree - 1 + CHECKS
    def patched(system, blocks, lam, tau, depth, *a, **k):
        p = old[0](system, blocks, lam, tau, depth, *a, **k)
        unit = (lam + PRODUCTS[lam]) / 8
        p.parts.update(masks=(degree-1)*unit, consistency=CHECKS*unit)
        p.bytes = math.ceil(sum(p.parts.values()))
        if depth // tau < 7 or depth > lam: p.bytes += 10**6           # too few moduli, or K too small
        p.params["depth"] = depth
        p.prove_ms += EXTRA_MS[0]; p.verify_ms += EXTRA_MS[1]
        return p
    V._price, V._vole_layout = patched, lambda b, l, s: (bits, 16*count, 0)
    try:
        p = (V.voleith(bits, degree, 2, preset, level, **kw) if budget is None else
             V.optimise(bits, degree, 2, budget - EXTRA_MS[0], level, system="voleith", **kw))
    finally:
        V._price, V._vole_layout = old
    return p if p and p.bytes < 10**6 else None

# ---- polynomials over F_2, as integers ----
def clmul(a, b):
    r = 0
    while b:
        low = b & -b; r ^= a*low; b ^= low
    return r
def mod(a, p):
    n = p.bit_length()
    while a.bit_length() >= n: a ^= p << (a.bit_length()-n)
    return a
def power(p, k): return 1 if k == 0 else clmul(p, power(p, k-1))
def _irreducibles(n): return (p for p in range(1 << n, 2 << n) if all(mod(p, q) for q in range(2, 2 << n//2)))
def irreducibles(n): return list(_irreducibles(n))
def dot(a, b): return (a & b).bit_count() & 1
def apply(cols, x):
    r = 0
    while x:
        low = x & -x; r ^= cols[low.bit_length()-1]; x ^= low
    return r
KP = (1 << 128) | 0x87

class Span:
    def __init__(s, vs=()):
        s.b, s.n = {}, 0
        for v in vs: s.add(v)
    def reduce(s, v):
        t = 0
        while v and v.bit_length() in s.b:
            w, u = s.b[v.bit_length()]; v ^= w; t ^= u
        return v, t
    def add(s, v):
        v, t = s.reduce(v)
        if v: s.b[v.bit_length()] = (v, t ^ (1 << s.n))
        s.n += 1
        return bool(v)
    def solve(s, v):
        v, t = s.reduce(v); assert v == 0
        return t

def _square(f, n): return sum(f << n*i for i in range(n) if f >> i & 1)
def _targets(p, n):
    return [sum((mod(1 << i+j, p) >> t & 1) << n*i+j for i in range(n) for j in range(n)) for t in range(n)]

def forms(p, rank, path=os.path.join(os.path.dirname(os.path.abspath(__file__)), "forms.json")):
    "Linear forms f such that the products f(a) f(b) span multiplication mod p. Random search, cached."
    cache = json.load(open(path)) if os.path.exists(path) else {}
    if str(p) in cache: return cache[str(p)]
    n = p.bit_length()-1; T = _targets(p, n); sq = {f: _square(f, n) for f in range(1, 1 << n)}
    w = next((a for a in range(2, 1 << n) if mod(clmul(a, a) ^ a ^ 1, p) == 0), None)
    tw = {f: sum(dot(f, mod(w << i, p)) << i for i in range(n)) for f in sq} if w else None
    while True:
        S = Span(T)
        while len(S.b) < rank:
            f = random.randrange(1, 1 << n)
            for g in ((f, tw[f], f ^ tw[f]) if w else (f,)): S.add(sq[g])
            if w and len(S.b) >= rank - n//2: break
        inside = [f for f in sq if S.reduce(sq[f] ^ (sq[tw[f]] if w else 0))[0] == 0]
        if w:       # keep whole orbits under F_4, and only those that are independent over F_4
            O = Span()
            inside = [g for f in inside if O.add(sq[f] ^ sq[tw[f]]) and O.add(sq[f] ^ sq[f ^ tw[f]])
                      for g in (f, tw[f], f ^ tw[f])]
        B = Span(); out = [f for f in inside if B.add(sq[f])]
        if len(out) <= rank and all(B.reduce(t)[0] == 0 for t in T): break
    cache[str(p)] = out; json.dump(cache, open(path, "w"))
    return out

def places():
    "(modulus, at infinity?, products). The degrees add up to 127 and the products to 312."
    out = [(power(2, 5), False, 11), (power(3, 5), False, 11), (power(2, 5), True, 11), (7, False, 3)]
    for n, mu in ((3, 6), (4, 9), (5, 13), (6, 15)): out += [(p, False, mu) for p in irreducibles(n)]
    return out + [(irreducibles(8)[-1], False, 24)]

def gadget(depths):
    """For deg u < 128 and deg D < b:  u*D in K = apply(Wt, residues of u*D mod the tree moduli)
    + sum_e dot(f[e], u) dot(g[e], D) W[e].  lift maps b residue bits to the polynomial."""
    b, pool = sum(depths), {n: _irreducibles(n) for n in set(depths)}
    mods = [next(pool[n]) for n in depths]
    def res(i, length, p, inf): return mod(1 << (length-1-i if inf else i), p)
    def residues(i, length, ps):
        r = s = 0
        for p, inf in ps: r |= res(i, length, p, inf) << s; s += p.bit_length()-1
        return r
    tree, L = [(p, False) for p in mods], 127+b
    S = Span(residues(i, b, tree) for i in range(b)); lift = [S.solve(1 << i) for i in range(b)]
    allp = tree + [(p, inf) for p, inf, _ in places()]
    S = Span(residues(i, L, allp) for i in range(L)); out = [mod(S.solve(1 << i), KP) for i in range(L)]
    f, g, W, at = [], [], [], b
    for p, inf, mu in places():
        n = p.bit_length()-1; fs = forms(p, mu); B = Span(_square(x, n) for x in fs)
        use = [B.solve(t) for t in _targets(p, n)]
        for e, x in enumerate(fs):
            f.append(sum(dot(x, res(i, 128, p, inf)) << i for i in range(128)))
            g.append(sum(dot(x, res(i, b, p, inf)) << i for i in range(b)))
            W.append(apply(out[at:at+n], sum((use[t] >> e & 1) << t for t in range(n))))
        at += n
    M = 1
    for p in mods: M = clmul(M, p)
    return dict(mods=mods, M=M, lift=lift, Wt=out[:b], f=f, g=g, W=W)

if __name__ == "__main__":
    for depths in ([11]*11, [8]*8 + [7]*8):
        G, b = gadget(depths), sum(depths)
        for i in range(128):            # a bilinear identity, so checking all pairs of monomials proves it
            for j in range(b):
                r = s = 0
                for p in G["mods"]: r |= mod(1 << i+j, p) << s; s += p.bit_length()-1
                v = apply(G["Wt"], r)
                for f, g, W in zip(G["f"], G["g"], G["W"]):
                    if f >> i & g >> j & 1: v ^= W
                assert v == mod(1 << i+j, KP)
        print("depths", depths, "products", len(G["f"]), "identity holds on every basis pair")
