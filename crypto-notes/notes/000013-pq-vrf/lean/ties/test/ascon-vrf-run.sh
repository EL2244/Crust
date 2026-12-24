#!/bin/bash
# ascon-vrf-run.sh [all]: plays tests/vectors/lean-c.txt of the crate ascon-vrf on its translation: keys, outputs and
# verification for all ten vectors, and the prover for the three fast and two recommended ones (with all, for the ten). As
# controls, changed inputs, a changed bit in each field of a proof and a changed text of the translation must each give another
# result. Exit 0 is a pass.
set -euo pipefail
. "$(dirname "$0")/common.sh"
vectors=$note/designs/d-symmetric/rust/tests/vectors/lean-c.txt
program AsconVrfRun masks VrfRust.AsconVrf.Funs.LeanMasks 'i5 ← lift (i4 ^^^ i3)' 'i5 ← lift (i4 ||| i3)' &
program AsconVrfRun plain
wait $!
cd "$work"
awk -v RS= '{ print > ("v" NR) }' "$vectors" # 1 to 6 are recommended, 7 to 9 fast, 10 slow
plain/run keys "$vectors" | grep '^agree 20 differ 0 '
proved="1 2 7 8 9"
[ "${1:-}" != all ] || proved="10 $proved 3 4 5 6"
{ printf 'prove v%s\n' $proved; printf 'verify v%s\n' 10 {1..9}; } | xargs -P "${JOBS:-$(nproc)}" -L 1 plain/run
fails() { # fails PATTERN COMMAND...
  { "${@:2}" || true; } | grep -E "^$1"
}
fails 'agree 0 differ 2 ' plain/run keys v7 secret_key
fails 'agree 1 differ 1 ' plain/run keys v7 input
fails 'agree 0 differ 2 ' plain/run prove v7 input
fails 'agree 0 differ 1 ' plain/run verify v7 public_key
fails 'agree 0 differ 1 ' plain/run verify v7 input
alter() { # alter BYTE MASK: the vector v7 with one byte of the proof changed
  python3 -c 'import sys; a, b = open("v7").read().split("proof = "); p = bytearray.fromhex(b); p[int(sys.argv[1])] ^= int(sys.argv[2])
print(a + "proof = " + p.hex())' "$@" > altered
}
for byte in 0 40 1286 1754 1818 1946 3818 3836 4084 4099; do # the fields of a fast proof, and the end of a commitment
  alter $byte 1
  fails 'agree 0 differ 1 ' plain/run verify altered
done
alter 4098 128
fails 'stopped: proof refused' plain/run verify altered
fails 'agree 0 differ 1 ' masks/run verify v7
echo pass
