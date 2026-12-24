#!/bin/sh
# run.sh BUILD OUT CPUS [PROCESSES [ROUNDS]]: runs each program of BUILD that this processor can run, one process at a
# time, and writes lines program,process,item,form,samples,lower quartile,median to OUT/raw.csv.
build=$1 out=$2 cpus=$3; mkdir -p "$out"; : > "$out/raw.csv"
has() { grep -qw $1 /proc/cpuinfo; }
for seed in $(seq ${4:-5}); do
  for p in portable-384 portable-521 adx-384 adx-521 ifma-384 ifma-521 a64-384 a64-521; do
    [ -x "$build/$p" ] || continue
    case $p in adx*) has adx || continue;; ifma*) has avx512ifma || continue;; esac
    "$build/$p" $cpus ${5:-4} $seed $(cat "$build/digest-${p#*-}") > "$out/one" || { echo "$p failed"; exit 1; }
    sed "s/^/$p,$seed,/" "$out/one" >> "$out/raw.csv"
  done
done
rm "$out/one"
