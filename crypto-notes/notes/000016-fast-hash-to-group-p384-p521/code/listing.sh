#!/bin/bash
# listing.sh FOLDER...: in builds of code/c, the maps hold no conditional jump, the linker finds the marks for landing pads
# on the assembly, and on x86-64 a fence follows the write of MXCSR on entry and precedes the write on exit, and builds
# with assembly clear all vector registers.
(($#)) || exit 1
marks=$([ $(uname -m) = x86_64 ] && echo cet-report=error || echo force-bti)
for d; do
  ls $d/maps.c.{384,521}.o > /dev/null || exit 1
  ! objdump -d --no-show-raw-insn $d/maps.c.*.o | grep -E '\s(j[a-ln-z]+|b\.[a-z]+|[ct]bn?z)\s' || exit 1
  [ ! -f $d/*.S.o ] || ld -shared -z $marks --fatal-warnings -o /dev/null $d/*.S.o || exit 1
  [ $(uname -m) != x86_64 ] || objdump -d --no-show-raw-insn $d/guard.c.o | awk '{ printf "%s ", $2 }' |
    grep -qE 'ldmxcsr lfence .* lfence v?ldmxcsr' || { echo "no fence in $d"; exit 1; }
  [ ! -f $d/x86_64.S.o ] || objdump -d $d/guard.c.o | grep -w vzeroall > /dev/null || { echo "no vzeroall in $d"; exit 1; }
done
echo "$# builds"
