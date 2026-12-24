#!/bin/bash
# lattice-vectors.sh: runs the definitions of Vrf/Lattice/Exec on vectors.json, tight_vectors.json and cleanroom/more_vectors.json of designs/d-lattice,
# and on one proof with a changed byte. It prints pass and exits with 0 if all 269 checks agree and the change is seen. lattice-vectors.out holds
# what it prints. The runs take about 11 core-hours, an hour at JOBS=12, and about 1 GB each beside the libraries. JOBS sets the number of
# runs at once. With --built it takes lean and LEAN_PATH as they are set, and calls no lake.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
if [ "${1:-}" != --built ]; then
  lake build +Vrf.Lattice.Exec.Tables +Vrf.Lattice.Exec.Hash +Standards.Fips180.Fast >&2 || exit 2
  exec lake env bash run/lattice-vectors.sh --built
fi
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
cp ../designs/d-lattice/{vectors.json,tight_vectors.json,cleanroom/more_vectors.json} "$work"
python3 - "$work" <<'END' || exit 2
import json, sys
v = json.load(open(sys.argv[1] + '/vectors.json'))['1']; e = v['proofs'][0]
e['proof'] = '%02x' % (int(e['proof'][:2], 16) ^ 1) + e['proof'][2:]
json.dump({'1': {'seed': v['seed'], 'proofs': [e]}}, open(sys.argv[1] + '/changed.json', 'w'))
END
# A line names the file, the set and the proofs to make. The long runs come first.
printf '%s\n' 'vectors 5 '{0,1,2} 'vectors 5' 'vectors 3 '{0,1,2} 'vectors 3' 'tight_vectors tight '{0,1,2} 'tight_vectors tight' 'vectors 1' 'more_vectors 1' \
  'vectors 1 '{'0 1','2 3','4 5','6 7','8 9','10 11'} 'more_vectors 1 '{'0 1','2 3','4 5','6 7',8} 'changed 1' > "$work/runs"
ulimit -s unlimited
xargs -P "${JOBS:-8}" -L 1 bash -c 'lean --tstack=900000 --run run/LatticeVectors.lean "$0/$1.json" "${@:2}" > "$0/$*.out" 2>&1' "$work" < "$work/runs"
LC_ALL=C sort -V "$work/runs" | while read -r run; do echo "== $run"; cat "$work/$run.out"; done
agree=$(cat "$work"/*vectors*.out | grep -c '^agrees ') other=$(cat "$work"/*vectors*.out | grep -vc '^agrees ')
seen=$(grep -c '^DIFFERS  Verify' "$work/changed 1.out")
echo "$agree checks agree, $other do not, changes seen: $seen of 1"
if [ "$agree $other $seen" = '269 0 1' ]; then echo pass; else echo fail; exit 1; fi
