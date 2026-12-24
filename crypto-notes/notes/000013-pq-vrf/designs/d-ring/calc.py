#!/usr/bin/env python3
"""Prints every computed size and estimated time in README.md. ref.py takes its parameters from here."""
import math, os, sys
from functools import lru_cache
from math import ceil
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path += [HERE+"/../../model", HERE+"/../d-symmetric"]
import numpy as np, voleith as V, crtmask as C

# ---- times, as (prove, verify) in ms. The scan of the ring is a measured loop. ----
NS = {l.split()[1][:-1]: float(l.split()[0]) for l in open(HERE+"/bench.out")}
def ms(prove, verify): return np.array([prove, verify])/1e6

# ---- the proof system ----
@lru_cache(None)
def tuned(bits, d, preset, stock, mults):
    if stock: return V.voleith(bits, d, 2, preset, mults=mults)
    return C.price(bits, d, preset, mults=mults) if isinstance(preset, str) else C.price(bits, d, budget=preset, mults=mults)
def proof(witness, d, value=40, time=0, mults=12000, preset="small", stock=False):
    "witness: committed bits. d: degree. preset: a name, or ms for the seed tree."
    p = tuned(witness, d, preset, stock, mults)
    parts = dict(p.parts, witness=p.params["tau"]*witness/8, value=value)
    t = time+np.array([p.prove_ms, p.verify_ms])
    return dict(bytes=ceil(sum(parts.values())), prove=t[0], verify=t[1], d=d, witness=witness, params=p.params, parts=parts)
def least(ps): return min(ps, key=lambda p: (p["bytes"], p["verify"]))

# ---- membership ----
def selector(N, t):
    "Lengths of at most t one-hot vectors with product at least N. A vector of length b takes b - 1 bits."
    b = [1]*t
    while math.prod(b) < N: b[b.index(min(b))] += 1
    return [x for x in b if x > 1]
def selbits(N, t): return sum(selector(N, t))-len(selector(N, t))
def table(D, **kw):
    "A ring of 2^D that the verifier reads. The two Ascon calls take 1,184 bits at degree 9, and a key is three field elements."
    return proof(1184+selbits(2**D, 9), 9, time=2**D*3*NS["scan"]*ms(2, 1), **kw)
def ascon_tree(D, **kw):
    "160-bit nodes, two committed states a call at degree 16, and 2^c nodes in the clear."
    return least(proof(1184+640*(D-c+1)+D, 16, value=72+(20 << c), mults=6000*(D-c+3), **kw) for c in range(min(D, 7)+1))

def show(p):
    return f"{p['bytes']} B, {p['prove']:.1f} / {p['verify']:.1f} ms (degree {p['d']}, tau {p['params']['tau']})"

def lean(p, ms=3):
    "The same statement in d-symmetric's slim proof, with a salt, and with the 32-byte commitments that extraction needs."
    import lean as L
    return 16+p["parts"]["value"]+min(
        c["bytes"]+(32-c["com"])*c["tau"] for c in L.candidates(p["witness"], p["d"]) if c["prove"]+c["leaves"]*8e-6 <= ms)

if __name__ == "__main__":
    for name, f, sizes, D in (("ascon", table, (5, 10, 20), 10), ("ascon_tree", ascon_tree, (10, 20, 30), 20)):
        print(name)
        for n in sizes: print(f"  2^{n}:", show(f(n)), flush=True)
        print(f"  at 2^{D}: stock", f(D, stock=True)["bytes"], "|", f(D)["parts"], f(D)["params"])
        print("  fast:", show(f(D, preset="fast"))+"\n  20 ms in the seed tree:", show(f(D, preset=20))+"\n")
    print("slim proof at 2^10:", lean(table(10)), "B")
    print("by name:", show(proof(864, 9)))
    p = C.price(1195, 9, mults=12000, leaf="shake"); print(f"with SHAKE leaves: {p.bytes+40} B, {p.prove_ms:.1f} / {p.verify_ms:.1f} ms")
    print("a larger seed tree, at 2^5, 2^10 and 2^20:", *(show(table(D, preset=13)) for D in (5, 10, 20)), sep="\n  ")
    print("ascon_tree at 2^20 with a larger seed tree:", show(ascon_tree(20, preset=110)))
    print(f"scan of 2^20: {3*NS['scan']*2**20/1e6:.1f} ms; hashing {84*2**20/1e6:.0f} ms")
    for D in (10, 20): print(f"2^{D}: a device sends {16*selbits(2**D, 9)} B and gets {9*48} B")
    print("floor: a bare key", proof(128, 2, value=0)["bytes"])
