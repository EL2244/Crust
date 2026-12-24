#!/bin/bash
# all.sh test|programs|fuzz CC [FLAGS]: for every backend that this processor runs, the tests, their programs, or the fuzz
# targets in $OUT.  BUILDS names checked, plain or both (the default); only the plain build tests the guard.
# BACKENDS narrows the choice; ifma:icx is ifma with the other order of instructions.
set -e; cd "$(dirname "$0")/.."; what=$1; cc=$2; shift 2
has() { for f; do grep -qw -m1 $f /proc/cpuinfo || return 1; done; }
# Every routine in assembly ends in a return or a jump: running past the end can go unnoticed.
ends() { objdump -d --no-show-raw-insn "$@" | awk 'function end() { if (f && last !~ /^(ret|jmp|b$)/) { print "wrong: end of " f; bad = 1 }; f = "" }
  /^Dis/ { end() } /<[^L].*>:$/ { end(); f = $2 } /^ / && !/nop|xchg +%ax,%ax/ { last = $2 } END { end(); exit bad }'; }
# The field test on the plain C forms of field/helpers.h, some of which gcc and clang do not choose on these machines.
forms() {
  local out=build/$cc-forms flags=$(make -s CHECK=1 CFLAGS="$*" flags)
  mkdir -p $out
  $cc $flags -ffreestanding -U__x86_64__ -U__aarch64__ -U__clang__ -U__SSE2__ -c -o $out/portable.o field/portable.c || return
  for c in 384 521; do
    $cc $flags -DCURVE=$c -o $out/field$c test/field.c $out/portable.o build/$cc-portable-checked/libderive.a || return
    [ $what = programs ] || $out/field$c || return
  done
}
backends=portable
if [ $(uname -m) = aarch64 ]; then backends+=" a64"; else
  if has adx bmi2 avx2; then backends+=" adx"; else echo "skip adx"; fi
  if has avx512ifma avx512_vbmi2 gfni; then backends+=" ifma ifma:icx"; else echo "skip ifma"; fi
fi
for b in ${BACKENDS:-$backends}; do
  if [ $what = fuzz ]; then
    [ $b != ifma:icx ] || continue
    make -s -j${JOBS:-4} BACKEND=$b CC="$cc" CFLAGS="$*" CHECK=1 OUT=build/fuzz-$b build/fuzz-$b/fuzz384 build/fuzz-$b/fuzz521
    for c in 384 521; do
      cp build/fuzz-$b/fuzz$c $OUT/$b-$c; mkdir -p $SEEDS/$b-$c
      python3 ../reference/cases.py $c 1 | awk 'NR % 40 == 0 {print $2}' | sort -u |
        while read -r h; do printf "$(sed 's/../\\x&/g' <<< $h)" > $SEEDS/$b-$c/$((++n)); done
    done
  else
    for build in ${BUILDS:-checked plain}; do
      make -s -j${JOBS:-4} BACKEND=${b%:*} $(sed -n 's/.*:/SCHEDULE=/p' <<< $b) CC="$cc" CFLAGS="$*" CHECK=${build#plain} OUT=build/$cc-${b/:/-}-$build $what | sed "s/^/COUNT $b, $build: /"
      [ ${PIPESTATUS[0]} = 0 ]
      [ $what = programs -o $b = portable ] || ends build/$cc-${b/:/-}-$build/*.S.o
      [ $b-$build != portable-checked ] || forms "$@" | sed "s/^/COUNT plain forms: /"
      [ ${PIPESTATUS[0]} = 0 ]
    done
  fi
done
