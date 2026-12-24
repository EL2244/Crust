#!/bin/bash
# lattice-vrf-run.sh: plays category 1 of the vectors of the crate lattice-vrf on its translation: tables, matrices, secrets, keys, 21
# outputs, 21 proofs made with their dropped steps, the same verified, and nine edge cases. The intermediate values of the first
# proof are left out. As controls, a changed proof, key, input and randomness, and three changed texts of the translation, must
# each give another result. JOBS sets the count of jobs. Exit 0 is a pass.
set -euo pipefail
. "$(dirname "$0")/common.sh"
mkdir "$work/v"
python3 "$here/lattice-vrf-vectors.py" "$note/designs/d-lattice/rust/vectors" "$work/v"
program LatticeVrfRun plain
LEAN_PATH=$work/plain/lib:$LEAN_PATH # so that the controls build the changed module alone
program LatticeVrfRun parity VrfRust.LatticeVrf.Funs.ExpandMessage 'params.TESTS } self c true' '127#usize } self c true' & parity=$!
program LatticeVrfRun ending VrfRust.LatticeVrf.Funs.Verify 'if exhausted' 'if true' & ending=$!
program LatticeVrfRun guard VrfRust.LatticeVrf.Funs.Prove 'declassify fm1.guard_passed' 'declassify c1' & guard=$!
wait $parity; wait $ending; wait $guard
printf '%s\n' "$work"/v/*.txt | xargs -P "${JOBS:-$(nproc)}" -n 1 "$work/plain/run" | tee "$work/out"
[ "$(awk '/^agree [0-9]+ differ 0 / { n++; a += $2 } END { print n, a }' "$work/out")" = "52 149" ]
differs() { # differs PROGRAM FILE NAME RESULT
  { "$work/$1/run" "$work/v/$2.txt" $3 || true; } | grep -F "$4"
}
differs plain vectors-verify-1 proof 'differ 1 [verdict]'
differs plain vectors-verify-1 'key mask' 'differ 2 [key digest, verdict]'
differs plain vectors-verify-1 'verify input' 'differ 1 [verdict]'
differs plain vectors-verify-1 'evaluate input' 'differ 1 [output]'
differs plain vectors-prove-7 randomness 'proved]'
differs parity more_vectors-edge-1 '' 'differ 1 [verdict]'
differs ending vectors-edge-3 '' 'differ 1 [verdict]'
differs guard more_vectors-prove-3 '' 'differ 2 [dropped, proved]'
echo pass
