#!/bin/bash
# primitives-run.sh: plays tests/vectors.txt of the crate vrf-primitives on its translation. As controls, a changed input
# and a changed text of the translation must each give another result. Exit 0 is a pass.
set -euo pipefail
. "$(dirname "$0")/common.sh"
vectors=$note/code/primitives/tests/vectors.txt
program PrimitivesRun plain
"$work/plain/run" "$vectors" | grep '^agree 9 differ 0 '
for name in "shake128 message" "shake256 message" "eight message" "aes key" "aes block" left right "ascon state"; do
  { "$work/plain/run" "$vectors" "$name" || true; } | grep -E '^agree . differ [12] '
done
program PrimitivesRun gate VrfRust.Primitives.Funs.Aes 'd4 ← lift (d2 ^^^ d3)' 'd4 ← lift (d2 ||| d3)'
{ "$work/gate/run" "$vectors" || true; } | grep '^agree 7 differ 2 '
program PrimitivesRun check VrfRust.Primitives.Funs.Ascon 'massert (round < ascon.ROUNDS)' 'massert True'
{ "$work/check/run" "$vectors" || true; } | grep '^stopped: no panic'
echo pass
