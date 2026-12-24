#!/bin/bash
# salt-vectors.sh: runs the self-salting chain of designs/d-hash/ref.py, whole at 40 slots and at the end of 2^20, and replays it with the
# definitions of Vrf/Hash/SelfSalt/Statement. It prints pass and exits with 0 if all 53 checks agree. salt-vectors.out holds what it prints.
# With --built it takes lean and LEAN_PATH as they are set, and calls no lake.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
if [ "${1:-}" != --built ]; then
  lake build +Vrf.Hash.SelfSalt.Statement.Witness >&2 || exit 2
  exec lake env bash run/salt-vectors.sh --built
fi
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
python3 -B - "$work/vectors.json" <<'END' || exit 2
import hashlib, json, os, random, sys
sys.path.insert(0, "../designs/d-hash"); import ref
table = {}
def logged(x): table[x] = hashlib.sha256(x).digest(); return hashlib.sha256(x)
ref.sha256 = logged; os.urandom = random.Random(1).randbytes
flip = lambda b, i: b[:i] + bytes([b[i] ^ 1]) + b[i+1:]
def case(N, whole, seen):
    """The follower has seen the first slot of the list, and gets proofs for the others. Lean makes the key itself if whole."""
    ref.N = N; s = ref.SelfSalting(); x, pk = s.x, s.pk; two = lambda j: x[j-1] + x[j]
    if not whole: table.clear()
    c = {"name": f"{N} slots", "N": N, "pk": pk.hex(), "last": two(N + 1).hex(), "checks": []}
    if whole: c["chain"] = b"".join(x[j] for j in range(-1, N + 2)).hex()
    def check(what, i, j, m, p):
        y = ref.follow17(pk, two(i), j, m, p) if j == i + 1 else ref.jump17(pk, two(i), i, j, m, p)
        c["checks"].append({"what": what, "seen": i, "slot": j, "state": two(i).hex(), "msg": m.hex(), "proof": p.hex(), "out": y.hex() if y else "null"}); return y
    for i, j in zip(seen, seen[1:]):
        p = x[j] if j == i + 1 else two(j); m = b"m"*(j % 70); assert check(f"slot {j} after {i}", i, j, m, p)
        for b in {0, len(p) - 1}: assert not check(f"slot {j}, byte {b} changed", i, j, m, flip(p, b))
    c["run"] = b"".join(x[j] for j in range(seen[0] + 1, seen[-1] + 1)).hex()
    c["close"] = [{"state": two(N).hex(), "x": z.hex(), "ok": str(ref.close17(pk, two(N), z)).lower()} for z in (x[N+1], flip(x[N+1], 3))]
    return c
cases = [case(1 << 20, False, [(1 << 20) - k for k in (300, 299, 40, 1, 0)]), case(40, True, [0, 1, 2, 4, 5, 17, 38, 39, 40]), case(40, True, [0, 40])]
run = lambda n, a: bytes(range(a, a + n)); before = set(table)
ref.F(run(16, 0), 0x01020304, run(17, 20), run(17, 40)); ref.out(run(16, 0) + run(17, 20) + run(17, 40), 0x100001, run(17, 60), bytes([7, 8, 9]))
json.dump({"cases": cases, "strings": " ".join(x.hex() for x in table if x not in before), "table": [{"x": x.hex(), "y": y.hex()} for x, y in table.items()]}, open(sys.argv[1], "w"))
END
lean --run run/SaltVectors.lean "$work/vectors.json" 2>&1 | tee "$work/out"
agree=$(grep -c '^agrees ' "$work/out") other=$(grep -vc '^agrees ' "$work/out")
echo "$agree checks agree, $other do not"
if [ "$agree $other" = '53 0' ]; then echo pass; else echo fail; exit 1; fi
