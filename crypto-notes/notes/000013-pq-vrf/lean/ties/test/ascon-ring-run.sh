#!/bin/bash
# ascon-ring-run.sh: plays tests/vectors.txt of the crate ascon-ring-vrf on its translation: eight records in two suites, with
# five results each. As controls, a changed input must give other results, and a verifier that skips its last comparison
# must accept altered proofs. Exit 0 is a pass. It takes about an hour.
set -euo pipefail
. "$(dirname "$0")/common.sh"
sed '37,39d; 76,$d; s/=/ = /' "$note/designs/d-ring/rust/tests/vectors.txt" > "$work/all"
sed -n '10,17p; 46,53p' "$work/all" > "$work/two" # the second record of each suite
program AsconRingRun plain
"$work/plain/run" "$work/all" | grep '^agree 40 differ 0 '
{ "$work/plain/run" "$work/two" input || true; } | grep '^agree 4 differ 6 '
{ "$work/plain/run" "$work/two" message || true; } | grep '^agree 6 differ 4 '
{ "$work/plain/run" "$work/two" coins || true; } | grep '^agree 8 differ 2 '
program AsconRingRun gate VrfRust.AsconRing.Funs.VoleithChallenge 'ok (i4 = self)' 'ok true'
{ "$work/gate/run" "$work/two" || true; } | grep '^agree 8 differ 2 .altered, altered'
echo pass
