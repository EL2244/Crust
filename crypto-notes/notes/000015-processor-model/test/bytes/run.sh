#!/bin/bash
# run.sh WORK [PART ..]: the model on bytes, one step at a time, against processors and other models. It fails if a case differs or a control is missed.
#   cases         the encodings in x64.txt and a64.txt, the sweeps, states for both, and the results of the model
#   cpu           the cases on this processor
#   other ARCH NAME ABSENT COMMAND   the cases on another model (README.md); ABSENT is its answer to an instruction that it lacks
#   hol ARCH DIR  a part of the cases on the models of s2n-bignum
#   pack ARCH     WORK/pack-ARCH.tar.xz, in which cpu, other and hol run without Lean
# BIN: the program lean/tools/Bytes.lean (default: built by lake). JOBS: processes. ARCHS: x64, a64 or both. EACH, DRAW: states for each listed encoding (32), cases of a sweep (400000).
set -eo pipefail; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; W=$(cd "$1" && pwd); shift
[[ $H$W != *[[:space:]*?[]* ]] || { echo 'needs paths without blanks and patterns'; exit 2; }
J=${JOBS:-$(nproc)}; J=$((J < 99 ? J : 99)); export PYTHONDONTWRITEBYTECODE=1; [ "$(uname -m)" = aarch64 ] && HERE=a64 || HERE=x64
steps() { # IN OUT COMMAND: the command on parts of IN at once
  local d; d=$(mktemp -d -p $W); split -n l/$J -d $1 $d/; ls $d/?? | xargs -P $J -I@ sh -c "$3 < @ > @.out; rm @"; cat $d/*.out > $2; rm -r "$d"
}
states() { read -r e d < $W/sizes; python3 $H/cases.py make $1 $W/$1-used.list 1 each $e > $W/$1-used.cases & python3 $H/cases.py make $1 $W/$1-sweep.list 2 draw $d > $W/$1-sweep.cases; wait $!; }
cases() {
  [ "$BIN" ] || { (cd "$H/../../lean" && lake build bytes > /dev/null); BIN=$H/../../lean/.lake/build/bin/bytes; }
  echo ${EACH:-32} ${DRAW:-400000} > $W/sizes
  for a in ${ARCHS:-x64 a64}; do
    $BIN describe $a < $H/$a.txt > $W/$a-used.list 2> $W/refused
    seq 0 $((J - 1)) | xargs -P $J -I@ sh -c "$BIN sweep $a @ $J > $W/part@ 2> $W/tried@"; cat $W/part* | LC_ALL=C sort -u > $W/$a-sweep.list
    echo "$a: $(wc -l < $H/$a.txt) listed, $(wc -l < $W/refused) refused; sweep: $(($(cat $W/tried* | paste -sd+))) strings tried, $(wc -l < $W/$a-sweep.list) accepted"; rm "${W:?}"/part* "${W:?}"/tried*
    [ ! -s $W/refused ] || { head $W/refused; bad=1; }
    states $a
    for s in used sweep; do steps $W/$a-$s.cases $W/$a-$s.model "$BIN step $a"; python3 $H/cases.py short $a $W/$a-$s.{cases,model} > $W/$a-$s.short; done
    steps $W/$a-used.cases $W/control "$BIN step $a flip"; python3 $H/cases.py short $a $W/$a-used.cases $W/control > $W/$a-flip.short; rm "$W/control"
  done
}
against() { # KEY ARCH SET RESULTS ABSENT
  local m=$W/$2-$3.model; [ -e $m ] || m=/dev/null
  echo -n "$1: "; python3 $H/cases.py compare $W/$2-${3%-part}.list $W/$2-$3.{cases,short} $4 "$5" $m || bad=1
}
control() { # KEY ARCH KIND RESULTS ABSENT PERCENT: this share of the compared encodings has to differ
  local l=$(python3 $H/cases.py compare $W/$2-used.list $W/$2-used.cases $W/$2-$3.short $4 "$5" 2> /dev/null || true)
  set -- "$1" $6 $(echo $l | tr -d ,); echo "$1: $9 of $7 encodings differ"; [ $((100 * $9)) -ge $(($2 * $7)) ] && [ $7 != 0 ] || { echo '  control missed'; bad=1; }
}
other() { # ARCH NAME ABSENT COMMAND
  [ -e $W/$1-sweep.cases ] || states $1
  steps $W/$1-sweep.cases $W/other "$4"; against "$1 sweep, $2" $1 sweep $W/other "$3"
  steps $W/$1-used.cases $W/other "$4"; against "$1 used, $2" $1 used $W/other "$3"
  control "$1 control, one bit changed for the model, $2" $1 flip $W/other "$3" 95; rm "$W/other"
}
cpu() { local vl=/proc/sys/abi/sve_default_vector_length; [ ! -e $vl ] || [ $(cat $vl) = 16 ] || export SKIP=Insrdvl  # the decoder reads rdvl for 128 bits
  [ -e $W/cpu-static ] || cc -O1 -static-pie -o $W/cpu-static $H/step/cpu-$HERE.c; other $HERE "${CPU:-$(grep -m1 -E 'model name|CPU part' /proc/cpuinfo | sed 's/.*: //')}" 'fault 4' $W/cpu-static; }
hol() { # a quarter of the states for each listed encoding, and 10,000 cases of the sweep
  [ -e $W/$1-sweep.cases ] || states $1
  for x in cases short; do awk 'NR % 4 == 0' $W/$1-used.$x > $W/$1-used-part.$x; head -10000 $W/$1-sweep.$x > $W/$1-sweep-part.$x; done
  cat $W/$1-{used,sweep}-part.cases | $H/step/hol.sh $2 $1 $J > $W/hol
  head -n -10000 $W/hol > $W/other; against "$1 used, s2n-bignum" $1 used-part $W/other lacks
  tail -n 10000 $W/hol > $W/other; against "$1 sweep, s2n-bignum" $1 sweep-part $W/other lacks; rm "$W/hol" "$W/other"
}
pack() {
  local d=$W/pack-$1; rm -rf "$d"; mkdir -p $d/work; cp -r $H/{run.sh,cases.py,step} $d; cp $W/sizes $W/$1-*.{list,short} $d/work
  [ $1 != $HERE ] || cc -O1 -static-pie -o $d/work/cpu-static $H/step/cpu-$1.c
  tar -C $W -cJf $d.tar.xz pack-$1; rm -r "$d"
}
[ $# != 0 ] || set -- cases cpu
bad=0
while [ $# != 0 ]; do
  case $1 in other) n=4;; hol) n=2;; pack) n=1;; *) n=0;; esac
  "${@:1:n+1}"; shift $((n + 1))
done; exit $bad
