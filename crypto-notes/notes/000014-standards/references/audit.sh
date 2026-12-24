#!/bin/bash
# audit.sh FOLDER [LAKE OPTION…]: builds FOLDER/Agree and runs the repository's tools/lean/check.py on its theorems,
# with the outside files counted as ours, except the modules in FOLDER/library.txt. WRITE=1 writes FOLDER/claims.lock.
set -e -o pipefail; cd "$(dirname "$0")/${1:?usage: audit.sh FOLDER}"; shift; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
lake "$@" -q build --log-level=error
find Agree -name '*.lean' | sed 's/.lean$//; s|/|.|g; s/.*/claim & */' > "$t/claims.txt"; cat library.txt >> "$t/claims.txt" 2> /dev/null || :
{ cat basis.txt ../../lean/Standards/*/basis.txt; echo "count Standards.* -- classed by the library's own check"; } > "$t/basis.txt"
ln -s "$PWD/claims.lock" "$t/claims.lock"
for checks in "audit basis lock replay" kernels; do
  lake "$@" env python3 ../../../../tools/lean/check.py -C "$t" --part '' ${WRITE:+--write} $checks
done
