#!/usr/bin/env python3
"""Prints Gen/Others.lean: values of the maps that DERIVE is compared with, from ../vectors and from ../code/reference."""
import json, pathlib, sys

note = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(note / "code/reference"))
import baselines, cases, fourth_root
from curves import Curve, P384, P521
from isogeny import swiftec_constants

others = json.loads((note / "vectors/baselines.json").read_text())
octets = lambda h: f"({len(h) // 2}, 0x{h})"


def rows(name, pairs):
    print(f"\ndef {name} : List ((Nat × Nat) × (Nat × Nat)) := [\n  " +
          ",\n  ".join(f"({octets(a)},\n   {octets(b)})" for a, b in pairs) + "]")


def swift(name, E):
    c = swiftec_constants(E)
    print(f"\ndef {name} : List Nat := {[c.a, c.b, *c.X, *c.Y, *c.K[:2], *c.M, *c.N]}".replace(", ", ",\n  " if E.L > 1 else ", "))


def grid(name, E, f):
    number = lambda P: E.p * P[0] + P[1] if P else 0
    print(f"\ndef {name}{E.p}_{E.b} : List (List Nat) := [\n  " +
          ",\n  ".join(str([number(f(E, s, t)) for t in range(E.p)]) for s in range(E.p)) + "]")


print("/-! Printed by Gen/others.py. A byte string is its length and its big-endian value. A grid has p x + y for the point")
print("(x, y) and 0 for the identity, in a row for each first argument; its name ends with p and b. -/")
print("namespace HashToGroup.Others")
for E in P384, P521:
    n = E.name[2:]
    for name, key in (("sswuAlmost", "sswu_hash_inverse_in_power"), ("twoSymbols", "two_symbols"), ("swiftec", "swiftec"),
                      ("sixthAlmost", "sixth_root_inverse_in_power")):
        if pairs := [(v["input"], v["output"]) for v in others[E.name]["vectors"] if v["map"] == key]:
            rows(name + n, pairs)
    wide, H = baselines.SUITES[E.name]
    rows("rfc9380_" + n, [(baselines.expand_message_xmd(H, message, dst, 2 * wide).hex(), (E.bytes(x) + E.bytes(y)).hex())
                          for kind, dst, message, (x, y) in cases.rfc9380_vectors(E) if kind == "RO"])
swift("swift521", P521)
E = Curve("", 23, 15, 17)
for name, f in (("sswuTwice", baselines.sswu_twice), ("sswuAlmost", baselines.sswu_twice_almost), ("totalTwice", baselines.total_twice),
                ("twoSymbols", baselines.two_symbols), ("sixthAlmost", baselines.sixth_root_almost)):
    grid(name, E, f)
grid("fourthAlmost", Curve("", 47, 15, 41), fourth_root.almost)
swift("swift31_16", Curve("", 31, 16, 35))
E = Curve("", 31, 15, 29)
swift("swift31_15", E)
grid("swiftec", E, lambda E, u, t: baselines.swiftec(E, u, t, (u + t) % 2))
print("\nend HashToGroup.Others")
