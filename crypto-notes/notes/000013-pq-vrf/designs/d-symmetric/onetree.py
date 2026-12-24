#!/usr/bin/env python3
"""Prices on FAEST's single tree at the cost model's presets, with stock (FAEST v2) or residue (v3) masks. calc.py prints them."""
import json, math, os, sys
from functools import lru_cache
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE+"/../../model"]
import voleith as V, crtmask as C
lg = math.log2

# ---- witness bits for one AES call with a public key schedule, by constraint degree ----
@lru_cache(None)
def arms(d):
    "S-box layers evaluated away from a committed state, with a hint of 0, 2 or 4 bits per S-box."
    out = {(0, 1): (0, "")}
    for r in range(12):
        for (rr, g), (c, s) in list(out.items()):
            for name, cost, new, check in (("0", 0, 7*g, 0), ("2", 32, 3*g+1, 4*g), ("4", 64, g+1, 2*g+1)):
                if rr == r and max(new, check) <= d and (c+cost, s+name) < out.get((r+1, new), (1e9,)):
                    out[r+1, new] = (c+cost, s+name)
    return out
@lru_cache(None)
def aes(d, R=10):
    "'|' is a committed state, '=' an equality, '*' a layer checked by x^2 y = x and x y^2 = y."
    best = (1e9, "")
    for (r1, g1), (c1, s1) in arms(d).items():
        for (r2, g2), (c2, s2) in arms(d).items():
            for mid, sym in ((0, "="), (1, "*")):
                r = r1+r2+mid
                if 0 < r <= R and (not mid or g1+g2 <= d):
                    c, s = c1+c2, s1+sym+s2[::-1]
                    if r < R: c += 128+aes(d, R-r)[0]; s += "|"+aes(d, R-r)[1]
                    best = min(best, (c, s))
    return best
def aes_opts(base, calls, ds=range(2, 17)):     # (witness bits, degree, verifier's products beyond the model's)
    return [((base(d) if callable(base) else base) + calls*aes(d)[0], d,
             calls*(0 if d <= 3 else 8000 if d <= 8 else 24000)) for d in ds]

def D(id, opts, y=16): return dict(locals())
DESIGNS = [
 D("aes-sum", aes_opts(128+448, 4)),
 D("aes-mode", aes_opts(lambda d: 128+aes(d, 12)[0], 2)),
 D("ascon", [(832, 9, 12000)], y=40),
 D("floor", [(128, 2, 0)]),             # a 128-bit key and nothing else
]
def point(d, residue, preset="small"):
    out = []
    for bits, deg, mults in d["opts"]:
        p = C.price(bits, deg, preset, mults=mults) if residue else V.best(bits, deg, preset=preset, mults=mults)
        if p: out.append(dict(bytes=p.bytes+d["y"]-16, prove=round(p.prove_ms, 2), verify=round(p.verify_ms, 2),
                              bits=bits, degree=deg, params=p.params, parts=p.parts))
    return min(out, key=lambda p: p["bytes"], default=None)
