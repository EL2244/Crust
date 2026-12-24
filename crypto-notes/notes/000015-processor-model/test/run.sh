#!/bin/bash
# run.sh x86|a64 PART..: tests of the model; it fails if one does.  The parts are the cases at the end.
# BIN: the programs of lean/tools (default: built by lake).  JOBS: processes.  N: states for each form (default 24).
# CC and RUN: compiler and emulator for AArch64 on another machine; VL: the length of SVE vectors, by default the processor's.
# USED: another list of forms in the place of used.txt.
set -o pipefail; here=$(cd "$(dirname "$0")" && pwd); A=$1; shift; T=$here/$A; t=$(mktemp -d) || exit 1; trap 'rm -rf "$t"' EXIT; e=0
[ "$BIN" ] || { (cd "$here/../lean" && lake build difftest difftest64 crosscheck xcheck64 agree > /dev/null) || exit 1; BIN=$here/../lean/.lake/build/bin; }
N=${N:-24}; JOBS=${JOBS:-$(nproc)}; sve=' [{]\?[zp][0-9]'
if [ $A = x86 ]; then
  judge=$BIN/difftest; CC="cc -no-pie"; grep -qw avx512bw /proc/cpuinfo || narrow=avx2
  cp ${USED:-$T/used.txt} $t/used; { python3 $T/scalar_forms.py; python3 $T/vector_forms.py; } > $t/more
else
  judge=$BIN/difftest64; export CC=${CC:-$([ $(uname -m) = aarch64 ] || echo aarch64-linux-gnu-)gcc}
  [ "$VL" ] || ! grep -qw sve /proc/cpuinfo || VL=$((8 * $(cat /proc/sys/abi/sve_default_vector_length)))
  [ "${VL:-128}" -le 256 ] || { echo "skip: SVE at $VL bits"; VL=; }
  grep -v "$sve" ${USED:-$T/used.txt} > $t/used; { cat $T/hand.txt; python3 $T/lattice.py; } > $t/more
  { grep "$sve" ${USED:-$T/used.txt}; cat $T/any.txt; } > $t/any; { cat $T/sve.txt; grep -E ' [vqd][0-9]' $T/hand.txt; } > $t/sve
fi
# records FORMS N [VL]: what the processor does on N states for each form
records() { python3 $T/gen.py $1 $1.s $narrow $3 && $CC -O1 -static -fno-builtin -o $1.run $T/run.c $1.s && $RUN $1.run $2; rm -f "$1.s" "$1.run"; }
export -f records; export T t CC RUN narrow judge
# against NAME FORMS N [MODEL [VL [any]]]: the model reads the lines of MODEL in the place of FORMS; details in $t/out
against() { rm -f "$t"/[fm].*; split -l 100 -a 4 -d $2 $t/f.; split -l 100 -a 4 -d ${4:-$2} $t/m.
  ls $t/f.* | sed 's/.*\.//' | xargs -P $JOBS -I@ bash -c 'records $t/f.@ $0 $1 | $judge $t/m.@ $1 $2 > $t/f.@.out' $3 $5 $6; cat $t/f.*.out > $t/out
  grep ^forms $t/out | tr -d , | awk -v l="$1" -v n=$3 -v all=$(wc -l < $2) '{f += $2; r += $4; a += $6; m += $9; s += $11; x += $15; y += $18; d += $NF}
    END {print l ":", f, "forms,", r, "run,", a, "absent,", m, "without a meaning,", s, "states (" x, "faults in both,", y, "in the model only),", d, "differ"; exit f != all || s != n * r || f != r + a}' || { echo '  not all forms ran'; e=1; }; }
count() { grep -E "^$1 " $t/out | sed -E "s/^$1 (\{\w+\} )*//; s/[ :].*//" | sort | uniq -c | awk -v w="$2" '{l = l " " $2 " " $1} END {if (l) print "  " w ":" l}'; }
agree() { against "$@"; count ABSENT absent; count 'ONLY FAULTS' 'no state compared'; count DIFF differ; grep ^DIFF $t/out | head -n 8 | cut -c1-200 | sed 's/^/  /'; [ $(grep ^DIFF $t/out | grep -cvE "^DIFF (${KNOWN:-$^})") = 0 ] || e=1; }
# control NAME FORMS: each form is changed for the model alone; at most one change in twenty may go unseen
control() { python3 $T/mutate.py $2 > $t/mutated; against "$1" $2 $N $t/mutated; paste $2 $t/mutated | awk -F'\t' '$1 != $2' > $t/changed
  sed -nE 's/^(DIFF|NOT MODELLED|ABSENT|ONLY FAULTS) ([^:]*).*/\2/p' $t/out > $t/seen
  awk -F'\t' 'FILENAME ~ /seen$/ {s[$0]++; next} s[$2]-- < 1 {print "  not seen:", $1, "->", $2}' $t/seen $t/changed > $t/left; cat $t/left
  [ $((20 * $(wc -l < $t/left))) -le $(grep -c ^DIFF $t/out) ] || { echo '  control missed'; e=1; }; }
# file FORMS: the forms as a file of assembly with the macros of include/
file() { echo "#include \"fastp_asm$([ $A = a64 ] && echo _a64).h\""; [ $A = x86 ] || printf '.arch_extension %s\n' sha3 aes sve2; printf 'FASTP_TEXT t_x\nFASTP_FUNC f_x\nLt_x:\n'
  grep -vE '\*|^b?l?r |adrp|\b(x18|w18)\b|dot ' $1 | sed -E 's/\bT\b/Lt_x/; s/\bD\b/Ld_x/; s/^/  /; s/^  (ret|jmp|b |leave).*/&\n  nop/'
  printf '  ret\nFASTP_END f_x\nFASTP_RODATA d_x\n.p2align 6, 0\nLd_x:\n.quad 1, -2\n.byte 3\n'; }
cross() { if [ $A = x86 ]; then $BIN/crosscheck --format=elf --cc=gcc -I$here/include $1; else $BIN/xcheck64 --each --cc=$CC -I$here/include -march=armv8.4-a+sha3+sb $1; fi; }
bytes() { cat $t/used $t/more $([ $A = x86 ] && echo $T/decoder.txt || echo $t/sve $t/any) > $t/u; python3 $here/assemble.py $A $t/u; }
[ "$RUN" ] && echo "$RUN" || grep -m1 -E 'model name|CPU part' /proc/cpuinfo
for part; do case $part in
used) agree 'forms that the notes use' $t/used $((2 * N)); ! grep -E '^NOT' $t/out || e=1;;
more) agree 'listed and generated forms' $t/more $N;;
sve) [ $A = a64 ] && [ "$VL" ] || { echo 'sve: no SVE here'; continue; }; agree "SVE at $VL bits" $t/sve $((4 * N)) '' $VL; agree "SVE read for any length, at $VL bits" $t/any $((4 * N)) '' $VL any;;
control) control 'control, forms changed for the model' $t/used;;
assembler) file $t/used > $t/a.S; [ $A = x86 ] || sed -i '1a #@ vl any' $t/a.S; cross $t/a.S | tail -n 5 || e=1;;
decoder)
  read_() { $BIN/agree $A > $t/out || e=1; echo "$1: $(tail -n 1 $t/out)"; grep -E "^(DIFF|$2)" $t/out | head -n 20 | sed 's/^/  /'; }
  unread() { [ $(grep ^UNREAD $t/out | grep -cvE "^UNREAD ($1)") = 0 ] || e=1; }
  read_ 'encodings in the notes' UNREAD < $T/encodings.txt; unread 'cc$|....20d4$|....0000$'
  python3 $here/assemble.py $A ${USED:-$T/used.txt} > $t/b; read_ 'decoder and parser, forms that the notes use' UNREAD < $t/b; unread '$^'
  bytes > $t/b; read_ 'decoder and parser, all lists' ROW < $t/b; echo "  rows that no form reaches: $(grep -c ^ROW $t/out)";;
reached) [ $A = x86 ] || continue; cat $t/used $t/more > $t/x; { cat $here/a64/{used,hand,sve,any}.txt; python3 $here/a64/lattice.py; } > $t/a
  (cd "$here/../lean" || exit 1; lake build Isa.Text Isa.Sem > /dev/null; X86=$t/x A64=$t/a lake env lean tools/Reached.lean) && echo 'each mnemonic of both architectures is in a list' || e=1;;
record) { cat $t/used; shuf --random-source=<(yes) $t/more | awk -v a=$A 'a != "x86" || ($2 ~ /^[$]/ ? n[$1 $2]++ < 3 : n[$1]++ < 24)'; } | awk '!s[$0]++' > $t/r
  [ $A != x86 ] || { grep -E '^[a-u].*[(].*%xmm' $t/r > $t/again; cat $t/again{,,} >> $t/r; }      # more states where the address has to be aligned
  cp $t/r $OUT/$A.forms; records $t/r $N | zstd -q > $OUT/$A.zst
  bytes > $OUT/$A.bytes; file $t/used > $OUT/$A.S; [ $A = x86 ] || sed -i '1a #@ vl any' $OUT/$A.S
  [ $A = x86 ] || [ -z "$VL" ] || for l in sve any; do cp $t/$l $OUT/$l.forms; records $t/$l $N $VL | zstd -q > $OUT/$l.zst; echo $VL > $OUT/vl; done;;
*) echo "no part $part"; e=2;;
esac; done; exit $e
