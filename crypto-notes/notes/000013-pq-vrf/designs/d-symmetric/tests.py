#!/usr/bin/env python3
"Checks of single steps of the proofs, and of lean.c and lean.py on altered proofs."
import math, struct, subprocess, sys
sys.dont_write_bytecode = True
import numpy as np, bench, lean
from lean import R, H, cut

print("1. Lemmas 1 and 2 by exhaustion: 10-bit seeds, 32 leaves, every pair of top seeds.")
rng, S = np.random.default_rng(1), np.arange(1024)
for spare in (0, 2, 4):
    forks = twigs = worst = clean = 0
    for _ in range(100):
        def grow(h):
            "For each seed: the class of its commitments, its openings, the sum of its leaves' fibres, and whether a twig is ambiguous."
            global forks, twigs
            if h == 0: c = rng.integers(1 << 10+spare, size=1024); return c, S*0+1, np.bincount(c)[c], S < 0
            a = rng.integers(1024, size=1024); l, r = grow(h-1), grow(h-1); fits = lambda t: np.bincount(t[0])[t[0]]
            c = np.unique(l[0][a] << 20 | r[0][a ^ S], return_inverse=True)[1]; bad = l[3][a] | r[3][a ^ S]
            if h == 1: bad = np.bincount(c)[c] > 1; forks += bad.sum(); twigs += 1024
            assert (bad | (np.bincount(c)[c] == 1)).all()           # ambiguity higher up needs an ambiguous twig
            return c, l[1][a]*fits(r)[a ^ S]+r[1][a ^ S]*fits(l)[a], l[2][a]+r[2][a ^ S], bad
        halves = grow(4), grow(4)
        for _, count, fibres, bad in halves: assert (count == fibres)[~bad].all(); clean += (~bad).sum()
        worst = max(worst, sum(count[~bad].max() for _, count, _, bad in halves))
    mean = 16/2**spare; x = next(x for x in range(int(mean)+1, 999) if x*math.log(x/mean)-x+mean > math.log(200*1024))
    print(f"   {spare} spare bits: ambiguous twigs {forks/twigs*1024:.2f}/2^10 (bound {3/2**spare+1/4**spare:.2f}); most openings {worst} (bound {2*(16+x)});"
          f" the count equalled the sum of fibres in all {clean} unambiguous cases")

print("2. One input proved under two parameter sets.")
def fields(P, proof):
    x, out = int.from_bytes(proof, "little"), []
    for n, k in P.layout: out.append(cut(x, n, k)); x >>= n*k
    return out
F = R.Ascon(); k = H(128, "key"); pk = F.key(7, k); y, w = F.run(k, pk, "x"); stmt, circuit = (pk, "x", y), F.circuit(pk, "x", y)
for bound in (False, True):
    P = R.Proof(*F.params), R.Proof(832, 9, [8]*7+[7]*10, 4, 110); Q = lean.Lean("", 832, 9, 14, 120), lean.Lean("", 832, 9, 13, 120)
    if not bound: P[0].bind = P[1].bind = lambda s: s; Q[0].id = Q[1].id = 0
    f = [fields(p, p.prove(stmt, circuit, w)) for p in P]; tree = {n: s for p, x in zip(P, f) for n, s in zip(p.copath(x[6][0]), x[4])}
    sums = P[0].expand(H(128, "salt", P[0].bind(stmt)), tree, 0, [0]*11)[1]; a, b = (fields(p, p.prove(stmt, circuit, w))[4] for p in Q)
    print(f"   parameters in the salt: {bound}; key recovered from ref.py's proofs: {k in [(s ^ c) % 2**128 for s, c in zip(sums, f[0][0])]},"
          f" from lean.py's: {any(s ^ k in b for s in a)}", flush=True)

print("3. Every one-bit change to a proof from lean.c.")
t = bench.run("ascon", 832, 9, lean.split(15, 118), 17, 5, -1); print(f"   ascon: {t['flips_accepted']} of {t['flips']} accepted"); assert not t["flips_accepted"]
table = open(bench.TMP+"/gadget-15-118-17", "rb").read()       # lean.c refuses a table with a field out of range
for at, x, why in ((4, 21, b"G.com"), (8, 64, b"G.com"), (8, 128, b"G.com"), (12, 15, b"G.com"), (12, 33, b"G.com"), (16, 5, b"G.depth"), (16, 23, b"G.depth"), (16, 9, b"depths==")):
    open(bench.TMP+"/bad", "wb").write(table[:at]+struct.pack("I", x)+table[at+4:])
    assert why in subprocess.run([f"{bench.TMP}/ascon-832-9-{bench.CC}", bench.TMP+"/bad", "1", "0"], capture_output=True).stderr
print("   With the 136-bit key, at three speeds (bytes, altered proofs accepted):",
      [(t["bytes"], t["flips_accepted"]) for tau, b, com in ((9, 112, 17), (14, 117, 19), (7, 109, 17)) for t in [bench.run("ascon", 840, 9, lean.split(tau, b), com, 5, 1)]])

P = lean.Lean("", 832, 9, 14, 120); proof = P.prove(stmt, circuit, w); assert proof[-1] == 0
got = [P.verify(stmt, circuit, p) for p in (proof, proof+bytes(1), proof[:-1])]
print("4. A proof from lean.py accepted as it is, with a zero byte added, with one removed:", got); assert got == [True, False, False]
