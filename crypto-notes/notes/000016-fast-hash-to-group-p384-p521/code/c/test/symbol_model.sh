#!/bin/sh
# symbol_model.sh CC…   symbol.c against its model in Lean. The lines printed on the test inputs are the same for
# the forms of the step that this machine runs, and each step in the object code is the sequence of the theorem.
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
(cd ../../../lean && lake build symbol-runner >/dev/null)
RUN=../../../lean/.lake/build/bin/symbol-runner
case $(uname -m) in x86_64) arch=x86 ;; *) arch=a64 ;; esac
lanes=; ! grep -qw avx512vl /proc/cpuinfo || lanes=-DSYMBOL_LANES
list() { objdump -d --no-show-raw-insn "$T/symbol.o" | sed -n 's|[[:space:]]*//.*||; s|^ *[0-9a-f]*:[[:space:]]*||p'; }
for cc in "$@"; do
  for level in -O1 -O2 -O3 -Os; do
    $cc $level -std=c99 -c -o "$T/symbol.o" ../symbol.c
    printf '%s %s: ' $cc $level
    list | $RUN $arch
    [ $arch = x86 ] || continue
    $cc $level -std=c99 -mavx2 -DSYMBOL_LANES -c -o "$T/symbol.o" ../symbol.c
    list | $RUN x86
    list | $RUN lanes
  done
done
for cc in "$@"; do  # and as the Makefile builds it
  for b in $([ $arch = x86 ] && echo adx ifma || echo a64); do
    make -s -C .. BACKEND=$b CC=$cc OUT="$T/$b-$cc" "$T/$b-$cc/symbol.c.o"
    cp "$T/$b-$cc/symbol.c.o" "$T/symbol.o"
    printf '%s %s: ' $cc $b
    list | $RUN $arch
    [ $b != ifma ] || list | $RUN lanes
  done
done
python3 symbol.py cases > "$T/cases"
$RUN < "$T/cases" > "$T/model"
for cc in "$@"; do
  for form in -USYMBOL_PORTABLE -DSYMBOL_PORTABLE $lanes; do
    $cc -O2 -std=c99 $form -o "$T/run" symbol.c
    "$T/run" < "$T/cases" | cmp - "$T/model"
  done
done
echo "$(wc -l < "$T/cases") cases, $(wc -l < "$T/model") lines"
