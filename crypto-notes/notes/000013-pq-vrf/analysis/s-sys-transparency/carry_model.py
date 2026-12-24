#!/usr/bin/env python3
"""Lemma 4 in z3, from the README alone. The server chooses every label, pointer, name and digest, even colliding ones.
Can the audit pass while some old anchor's chain is not continued? Each check is then dropped in turn."""
from z3 import *
from functools import reduce
def run(A, U, B, drop=None):
    v = lambda n, k: [BitVec(f"{n}{i}", 4) for i in range(k)]; N = A+U
    y, p, u, d, out = (v(n, N) for n in ("y", "p", "u", "d", "out")); cl, nu, nd = (v(n, B) for n in ("cl", "nu", "nd"))
    link = lambda l, u, d: Concat(l, 0*u if drop == "name" else u, 0*d if drop == "digest" else d)
    L = [link(p[i], u[i], out[i]) for i in range(N)] + [link(y[i], u[i], d[i]) for i in range(A, N)] + [link(*t) for t in zip(cl, nu, nd)]
    s = Solver(); s.add(*[y[i] == i for i in range(N)], Distinct(u[:A]), Distinct(nu))
    s.add([Not(reduce(Xor, [a == b for b in L])) for a in L])                     # the sum: every link occurs an even number of times
    if drop != "distinct": s.add(Distinct(cl))
    if drop != "vacant": s.add([UGE(c, N) for c in cl])
    good = [BoolVal(False)]*N
    for _ in range(U+1):
        good = [Or([And(UGE(p[i], N), u[i] == nu[j], out[i] == nd[j]) for j in range(B)] +
                   [And(p[i] == j, u[i] == u[j], out[i] == d[j], good[j]) for j in range(A, N)]) for i in range(N)]
    s.add(Not(And(good[:A] + [Or([n == x for x in u[:A]]) for n in nu]))); return s.check() == sat
for A, U in ((1, 3), (2, 2), (2, 4), (3, 3)): print(f"{A} names, {U} updates, all checks: a cheat exists:", cheat := run(A, U, A), flush=True); assert not cheat
for drop in ("vacant", "name", "digest", "distinct"): print(f"without '{drop}':", run(2, 3, 2, drop), flush=True)
print("without the count:", run(3, 2, 1))
