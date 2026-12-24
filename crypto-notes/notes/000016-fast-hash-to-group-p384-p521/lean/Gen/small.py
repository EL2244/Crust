#!/usr/bin/env python3
"""Prints Gen/Small.lean: values of ../code/reference on small curves as Lean lists."""
import collections, itertools, pathlib, sys, types

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "code/reference"))
import baselines, derive, fourth_root
from curves import Curve


def points(p, b):
    return [(x, y) for x in range(p) for y in range(p) if (y * y - x**3 + 3 * x - b) % p == 0]


class Some(tuple):
    __repr__ = lambda pair: f"some {tuple(pair)}"


def option(pair):
    return pair and Some(pair)


def table(name, kind, rows, width):
    text = [str(r).replace("None", "none").replace("True", "true").replace("False", "false") for r in rows]
    lines = (", ".join(text[i:i + width]) for i in range(0, len(text), width))
    print(f"\ndef {name} : List ({kind}) := [\n  " + ",\n  ".join(lines) + "]")


print("/-! Printed by Gen/small.py from code/reference. The name ends with p and b. -/")
print("namespace HashToGroup.Small")
for p, b in (7, 1), (7, 6), (23, 15), (23, 8):
    E = Curve("", p, b, len(points(p, b)) + 1)
    count = collections.Counter(derive.form_b(E, s, t) for s, t in itertools.product(range(p), repeat=2))
    table(f"counts{p}_{b}", "Nat", [count[P] for P in points(p, b)], 30)
for p, b in (31, 6), (47, 12):
    E = Curve("", p, b, len(points(p, b)) + 1)
    some = [(s, t) for s in range(p) for t in range(p) if s * t == 0 and s + t < 8 or (7 * s + t) % p == p - 5]
    P = points(p, b)
    coins = [(P[i % len(P)], i % 2 == 1, 5 * i % p) for i in range(48)]
    pair, maybe = "(Nat × Nat)", "Option (Nat × Nat)"
    table(f"derive{p}_{b}", f"{pair} × {pair}", [(st, derive.form_b(E, *st)) for st in some], 5)
    table(f"try{p}_{b}", f"{pair} × (Bool × Nat) × {maybe}",
          [(Q, (c, z), option(derive.attempt(E, Q, c, z))) for Q, c, z in coins], 3)
    table(f"fourthRoot{p}_{b}", f"{pair} × {maybe}", [(uv, option(fourth_root.written(E, *uv))) for uv in some], 5)
    table(f"unmap{p}_{b}", f"{pair} × (Nat × Bool) × {maybe}",
          [(Q, (s, c), option(fourth_root.attempt(E, Q, s, c)) if s else None) for Q, c, s in coins], 3)

# The maps for comparison. SwiftEC runs on arbitrary constants, so that its result is not tested to lie on a curve.
E = Curve("", 47, 15, 41)
some = [(s, t) for s in range(47) for t in range(47) if s * t == 0 and s + t < 3 or (5 * s + t) % 47 == 9 or 0 < s == t < 9]
special = [(u, v) for u in range(1, 24) for v in range(24) if v == 0 or E.g(E.X0 + E.ETA * u * u) * v * v % 47 in (1, 46)]
maps = dict(sswuTwice=baselines.sswu_twice, sswuTwiceAlmost=baselines.sswu_twice_almost, totalTwice=baselines.total_twice,
            twoSymbols=baselines.two_symbols, sixthRoot=baselines.sixth_root_sum, sixthRootAlmost=baselines.sixth_root_almost,
            fourthRootAlmost=fourth_root.almost, icart=lambda E, u, _: baselines.icart(E, u))
print(f"\ndef sswuZ47_15 : Int := {baselines.sswu_z(E)}")
for name, f in maps.items():
    table(f"{name}47_15", f"{pair} × {maybe}", [(st, option(f(E, *st))) for st in some + special * (name == "fourthRootAlmost")], 5)
baselines.swiftec_constants = lambda E: types.SimpleNamespace(a=2, b=3, X=[5, 7, 11], Y=[13, 17], K=[19, 23, 1], M=[29, 31], N=[37, 41])
E.affine = lambda X, Y, Z: (E.div(X, Z), E.div(Y, Z)) if Z % E.p else None
table("swiftec47", f"{pair} × {maybe}", [((u, t), option(baselines.swiftec(E, u, t, t & 1))) for u, t in some], 5)
print("\nend HashToGroup.Small")
