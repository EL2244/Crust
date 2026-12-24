#!/bin/bash
# build.sh NAME.c...: builds each benchmark into ../build with both gcc and clang; the table takes the faster for each row.
set -e; cd "$(dirname "$0")"; S=../build; mkdir -p $S
for n in "${@%.c}"; do for cc in gcc clang; do
  f="-O3 -march=cascadelake -fno-strict-aliasing -w"
  [ $cc = gcc ] && f="$f -fno-tree-vectorize -Wa,-mbranches-within-32B-boundaries" || f="$f -fno-vectorize -fno-slp-vectorize -mbranches-within-32B-boundaries"
  [ $n = avx2 ] && f="$(echo $f | sed s/cascadelake/haswell/) -maes"
  $cc $f $n.c -o $S/$n-$cc -lcrypto
done; done
