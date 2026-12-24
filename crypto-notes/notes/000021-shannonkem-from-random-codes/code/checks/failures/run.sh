#!/bin/sh
# usage: run.sh work-folder [first|second]        writes bound.out and keys.out (first) and second.out (second); both take some minutes
# Each set is evaluated for the three classes of keys at the end of its file; class 3 has the bounds of the overlap test.
set -e
[ -d "$1" ] && { [ $# = 1 ] || [ "$2" = first ] || [ "$2" = second ]; } || { echo "usage: run.sh work-folder [first|second]" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); cd "$1"; cuts="980 940 860 700"; names=$(grep -v '^#' "$here/../sets/family.txt" | cut -d' ' -f1)
for name in $names; do f="$here/../sets/$name.set"; for i in 1 2 3; do { head -n -4 "$f"; echo 1; tail -n 3 "$f" | sed -n ${i}p; } > $name-$i; done; done
if [ "$2" != second ]; then
  g++ -std=c++17 -O2 -ftree-vectorize -frounding-math -ffp-contract=off -o bound "$here/bound.cpp"
  gcc -O2 -frounding-math -o keys "$here/keys.c" -lm
  : > bound.out; (cd "$here/../sets"; md5sum *.set) > keys.out
  for name in $names; do read k ta t l rest < $name-1; python3 "$here/taylor.py" $k $ta $t $l $name.bin > /dev/null
    for i in 1 2 3; do
      { printf '%s: ' $name-$i; ./bound $name-$i $name.bin $cuts; } >> bound.out
      tail -n 1 $name-$i | { read Q u o c; ./keys $k $ta $l $Q $o $c; } >> keys.out
    done
  done
  cp bound.out keys.out "$here"
fi
if [ "$2" != first ]; then
  g++ -std=c++17 -O2 -fopenmp -o second "$here/second.cc"; : > second.out
  for name in $names; do for i in 1 2 3; do ./second $name-$i 0 $cuts >> second.out; done; done
  cp second.out "$here"
fi
