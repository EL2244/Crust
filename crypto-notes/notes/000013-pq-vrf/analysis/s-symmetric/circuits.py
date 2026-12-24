"""Do the AES constraints fix the value? A fault enters one committed byte or hint and everything later is recomputed,
the outputs included, so only a local constraint can catch it. The S-box gadgets are checked by exhaustion."""
import os; ROOT = os.path.dirname(os.path.abspath(__file__))+"/../.."
import sys, random; sys.dont_write_bytecode = True; sys.path.insert(0, ROOT+"/designs/d-symmetric")
from functools import lru_cache
import lean; from lean import R, cut, join, H
for name in ("bmul", "binv", "frob"):
    def wrap(f):
        g = lru_cache(None)(lambda *a: f(*a)); return lambda *a: list(g(*(tuple(x) if type(x) is list else x for x in a)))
    setattr(R, name, wrap(getattr(R, name)))
def accepted(how, x, bits):
    out = set()
    for w in range(1 << bits):
        C = lean.Circuit(cut(w, 1, bits), 0); v = getattr(C, how)(cut(x, 1, 8))
        if not any(C.out): out.add(join(v, 1))
    return out
print("both gadgets accept exactly x^254, zero included:", all(accepted("inverse", x, 8) == accepted("hinted", x, 4) == {R.INV[x]} for x in range(256)), flush=True)
class Faulty(lean.Circuit):
    def take(s, n, make):
        new = make(); s.spots += [(s.at+i, min(n, 8)) for i in range(0, n, 8)]; new = lean.add(new, s.fault >> s.at); s.w += new; s.at += n; return new
    def encrypt(s, keys, block, end, plan): s.ends.append(super().encrypt(keys, block, None, plan)); return s.ends[-1]
random.seed(1); k, pk = H(128, "key"), (5, 0, 0)
for name, build in {"aes-sum": lambda C: lean.AesSum().build(C, pk, "x", 0), "aes-mode": lambda C: lean.AesMode().build(C, pk, "x", 0)}.items():
    def run(fault): C = Faulty(cut(k, 1, 128), 128); C.fault, C.spots, C.ends = fault, [], []; build(C); return C
    good = run(0); assert not any(good.out)
    missed = [C for at, n in good.spots for C in [run(random.randrange(1, 1 << n) << at)] if not any(C.out)]
    print(f"{name}: {len(good.spots)} faults, {len(missed)} accepted, {sum(C.ends != good.ends for C in missed)} of them with another output", flush=True); assert all(C.ends == good.ends for C in missed)
