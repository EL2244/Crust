#!/bin/bash
# rotatable-run.sh [rotation]: plays tests/vectors of the crate rotatable-vrf on its translations: keys, labels, both direct
# proofs and, if asked, the rotation of 2^18 rows (about an hour). As controls, the verifiers must refuse each changed input, and a changed
# text of the translation must give another result. Exit 0 is a pass.
set -euo pipefail
. "$(dirname "$0")/common.sh"
vectors=$note/designs/d-sys-transparency/rust/tests/vectors
jobs=()
expect() { # expect PROGRAM PATTERN ARGUMENTS: runs in the background
  { { "$work/$1/run" "${@:3}" || true; } | grep -E "$2"; } & jobs+=($!)
}
program RotatableRun plain
for size in 128 136; do
  for side in odd even; do expect plain '^agree 8 differ 0 ' $side "$vectors/key$size.txt"; done
  [ "${1:-}" != rotation ] || expect plain '^agree 4 differ 0 ' rotation "$vectors/key$size.txt"
done
expect plain '^agree 0 differ 2 ' verify "$vectors/key128.txt" odd.public_key
expect plain '^agree 1 differ 1 .verify_knowledge' verify "$vectors/key128.txt" odd.key_proof
for name in labels direct_proof; do expect plain '^agree 1 differ 1 .verify\]' verify "$vectors/key136.txt" odd.$name; done
program RotatableRun table VrfRust.Rotatable.Funs.VoleGadgetTables 58493283319565637283424727700866173018 58493283319565637283424727700866173019
expect table '^agree 0 differ 2 ' verify "$vectors/key128.txt"
for j in "${jobs[@]}"; do wait "$j"; done
echo pass
