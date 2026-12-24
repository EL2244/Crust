#!/bin/bash
# audit-vectors.sh: runs the audited table (64 slots) and the audited chain tree (8 chains of 5) of designs/d-hash/ref.py, and replays them
# with the definitions of Vrf/Hash/Audit/Statement. It prints pass and exits with 0 if all 44 checks agree. audit-vectors.out holds what
# it prints. With --built it takes lean and LEAN_PATH as they are set, and calls no lake.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
if [ "${1:-}" != --built ]; then
  lake build +Vrf.Hash.Audit.Statement.Bytes >&2 || exit 2
  exec lake env bash run/audit-vectors.sh --built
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
def case(name, C, L, where):
    s = ref.Table(C, L); heads = s.tree.rows[0]; s.audit()
    c = {"name": name, "seed": s.seed.hex(), "heads": heads.hex(), "pk": s.pk.hex(), "checks": []}
    def check(what, pos, m, p, honest="no"):
        y = ref.verify(s.pk, C, L, pos, m, p, True)
        c["checks"].append({"what": what, "pos": pos, "msg": m.hex(), "proof": p.hex(), "honest": honest, "out": y.hex() if y else "null"})
        return y
    for pos in where:
        p = s.prove(pos); m = b"m"*pos; assert check(f"output at {pos}", pos, m, p, "yes") == s.eval(pos, m)
        for b in (0, len(p) - 1): assert not check(f"position {pos}, byte {b} changed", pos, m, flip(p, b))
        assert not check(f"proof for {pos} at {pos ^ 1}", pos ^ 1, m, p)
    return c
cases = {"table6": case("table", 64, 1, [0, 1, 42, 63]), "chains": case("chains", 8, 5, [0, 4, 17, 39])}
json.dump({**cases, "table": [{"x": x.hex(), "y": y.hex()} for x, y in table.items()]}, open(sys.argv[1], "w"))
END
lean --run run/AuditVectors.lean "$work/vectors.json" 2>&1 | tee "$work/out"
agree=$(grep -c '^agrees ' "$work/out") other=$(grep -vc '^agrees ' "$work/out")
echo "$agree checks agree, $other do not"
if [ "$agree $other" = '44 0' ]; then echo pass; else echo fail; exit 1; fi
