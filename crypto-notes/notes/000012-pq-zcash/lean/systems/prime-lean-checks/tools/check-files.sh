#!/bin/sh
# usage: check-files.sh WORK DIR [relation | tables T | signature F]   Compiles the check to native code in WORK, a new or empty folder or one from an earlier run, which is erased, and runs it on the circuit files in DIR. MAIN names another module to compile and run. Needs lean and leanc, and no Mathlib.
set -e
src=$(cd "$(dirname "$0")/.." && pwd); work=${1:?usage: check-files.sh WORK DIR}; shift
[ ! -e "$work" ] || [ -e "$work/.check-files" ] || [ -z "$(ls -A "$work")" ] || { echo "$work holds other files" >&2; exit 1; }
rm -rf "$work"; mkdir -p "$work"; work=$(cd "$work" && pwd); : > "$work/.check-files"
export LEAN_PATH="$work" ELAN_TOOLCHAIN="$(cat "$src/../../lean-toolchain")"
build() { # a module after its imports
  [ -f "$work/$1.o" ] && return
  for m in $(sed -n 's/^import \([LE][eix][dne].*\)/\1/p' "$src/$1.lean" | tr . /); do (build "$m"); done
  mkdir -p "$(dirname "$work/$1")"; (cd "$src" && lean -o "$work/$1.olean" -c "$work/$1.c" "$1.lean"); leanc -O2 -c -o "$work/$1.o" "$work/$1.c"
}
build ${MAIN:-tools/CheckFiles}
(cd "$work" && leanc -o check $(find . -name '*.o'))
ulimit -s 1000000
"$work/check" "$@"
