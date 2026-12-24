#!/bin/bash
# lms-vectors.sh: runs the definitions of Vrf/Hash/Lms/Statement on SHA-256, against the signatures and outputs of designs/d-hash/stock.py.
# It prints pass and exits with 0 if all 10 checks agree. lms-vectors.out holds what it prints.
# With --built it takes lean and LEAN_PATH as they are set, and calls no lake.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
if [ "${1:-}" != --built ]; then
  lake build +Vrf.Hash.Lms.Statement.Scheme >&2 || exit 2
  exec lake env bash run/lms-vectors.sh --built
fi
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
python3 -B - "$work/vectors.json" <<'END' || exit 2
import json, random, sys
sys.path.insert(0, "../designs/d-hash")
exec(open("../designs/d-hash/stock.py").read().split("JAVA =")[0])      # the algorithms, without the calls of Java
random.seed(1); k = LMS(); cases = []
for q in (0, 3):
    sig = k.sign(q, b"message"); out = output(k.pk, *extract(k.pk, b"message", sig), b"input")
    cases.append({"name": f"stock.py, leaf {q}", "pk": k.pk.hex(), "msg": b"message".hex(), "sig": sig.hex(), "seed": k.seed.hex(), "output": out.hex()})
json.dump(cases, open(sys.argv[1], "w"))
END
lean --run run/LmsVectors.lean "$work/vectors.json" 2>&1 | tee "$work/out"
agree=$(grep -c '^agrees ' "$work/out") other=$(grep -vc '^agrees ' "$work/out")
echo "$agree checks agree, $other do not"
if [ "$agree $other" = '10 0' ]; then echo pass; else echo fail; exit 1; fi
