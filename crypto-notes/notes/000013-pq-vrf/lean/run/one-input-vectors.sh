#!/bin/bash
# one-input-vectors.sh: runs the one-input VRF of designs/d-hash/ref.py, and replays it with the definitions of
# Vrf/Hash/OneInput/Statement. ref.py has no form for ten-bit inputs, so this script writes it from the functions of ref.py.
# It prints pass and exits with 0 if all 22 checks agree. one-input-vectors.out holds what it prints.
# With --built it takes lean and LEAN_PATH as they are set, and calls no lake.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
if [ "${1:-}" != --built ]; then
  lake build +Vrf.Hash.OneInput.Statement.Scheme >&2 || exit 2
  exec lake env bash run/one-input-vectors.sh --built
fi
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
python3 -B - "$work/vectors.json" <<'END' || exit 2
import hashlib, json, random, sys
sys.path.insert(0, "../designs/d-hash"); import ref
from ref import H, U, V, TOP, Tree, climb, cut, least, run, values
table = {}
def logged(x): table[x] = hashlib.sha256(x).digest(); return hashlib.sha256(x)
ref.sha256 = logged
draw = random.Random(1).randbytes
def entry(what, slot, m, proof, y): return {"what": what, "slot": slot, "msg": m.hex(), "proof": proof.hex(), "out": y.hex() if y else "null"}
def flip(b, i): return b[:i] + bytes([b[i] ^ 1]) + b[i+1:]
def leaf(rho, slot, k): return H(b"o", rho, U(slot), H(b"r", k)[:16], values(rho, slot, k, 32, TOP))

# a whole key of four slots, where slot c has the seed H(seed, c)
rho, seed = draw(16), draw(32); ks = [H(b"s", seed, U(c)) for c in range(4)]
tree = Tree([leaf(rho, c, k) for c, k in enumerate(ks)]); pk = rho + tree.root; runs = []
for c, m in (0, b""), (3, b"abc"):
    p = ref.one_input_prove(pk, c, ks[c], m, tree.path(c))
    runs.append(entry(f"slot {c}", c, m, p, H(b"Y", pk, U(c), U(least(pk, c, p[:16], m, 1 << 17)[0]), p[:16], p[16:528], V(m))))
cases = [{"name": "four slots", "h": 2, "pk": pk.hex(), "seed": seed.hex(), "requests": runs, "checks": runs}]

# 2^20 slots with filler, against the verifier of ref.py
rho, k, filler, slot, m = draw(16), draw(32), draw(640), 777777, b"m"*70
pk = rho + climb(leaf(rho, slot, k), ref.N + slot, filler); p = ref.one_input_prove(pk, slot, k, m, filler)
tests = [("honest", slot, m, p), ("another slot", slot ^ 1, m, p), ("another message", slot, m + b"0", p), ("a short path", slot, m, p[:-32])]
tests += [(f"byte {i} changed", slot, m, flip(p, i)) for i in (0, 100, 1167)]
checks = [entry(*t, ref.one_input_verify(pk, *t[1:])) for t in tests]; assert len(p) == 1168 and checks[0]["out"] != "null"
cases.append({"name": "2^20 slots", "h": 20, "pk": pk.hex(), "checks": checks})

# ten-bit inputs i, with the digits (i, 1023 - i)
def at(rho, c, k, d): H(b"r", k); return b"".join(run(rho, c, i, H(b"k", k, U(i)), 0, d[i]) for i in range(2))
def ten_verify(pk, h, c, i, p):
    ends = b"".join(run(pk[:16], c, n, x, (i, 1023 - i)[n], 1023) for n, x in enumerate(cut(p[:64], 32)))
    if climb(H(b"o", pk[:16], U(c), ends), 2**h + c, p[64:]) == pk[16:]: return H(b"Y", pk, U(c), U(0), p[:64], V(U(i, 2)))
rho, seed = draw(16), draw(32); ks = [H(b"s", seed, U(c)) for c in range(2)]
tree = Tree([H(b"o", rho, U(c), at(rho, c, k, (1023, 1023))) for c, k in enumerate(ks)]); pk = rho + tree.root
p = at(rho, 1, ks[1], (5, 1018)) + tree.path(1); runs = [entry("slot 1", 1, U(5, 2), p, ten_verify(pk, 1, 1, 5, p))]
cases.append({"name": "ten bits, two slots", "form": "ten", "h": 1, "pk": pk.hex(), "seed": seed.hex(), "requests": runs, "checks": runs})
k, filler, slot = draw(32), draw(320), 1000
pk = rho + climb(H(b"o", rho, U(slot), at(rho, slot, k, (1023, 1023))), 1024 + slot, filler); p = at(rho, slot, k, (1023, 0)) + filler
tests = [("honest", 1023, p), ("another input", 1022, p), ("byte 0 changed", 1023, flip(p, 0)), ("byte 383 changed", 1023, flip(p, 383))]
checks = [entry(w, slot, U(i, 2), x, ten_verify(pk, 10, slot, i, x)) for w, i, x in tests]
assert (len(p), len(pk)) == (384, 48) and [c["out"] != "null" for c in checks] == [True, False, False, False]
cases.append({"name": "ten bits, 2^10 slots", "form": "ten", "h": 10, "pk": pk.hex(), "checks": checks})
json.dump({"cases": cases, "table": [{"x": x.hex(), "y": y.hex()} for x, y in table.items()]}, open(sys.argv[1], "w"))
END
lean --run run/OneInputVectors.lean "$work/vectors.json" 2>&1 | tee "$work/out"
agree=$(grep -c '^agrees ' "$work/out") other=$(grep -vc '^agrees ' "$work/out")
echo "$agree checks agree, $other do not"
if [ "$agree $other" = '22 0' ]; then echo pass; else echo fail; exit 1; fi
