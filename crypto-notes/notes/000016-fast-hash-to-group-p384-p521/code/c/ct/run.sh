#!/usr/bin/env bash
# run.sh build | taint | scan | float | landing | levels | time [OPTION...] | join cells.csv...
# The tests of tools/ct on the backends that this processor runs (BACKENDS), built by gcc and by clang (CCS).
# With RECORD=1 the result is stored in results/.  OPTIONs of time go to run.py; join stores its runs on several processors.
set -euo pipefail
cd "$(dirname "$0")"
unset SCHEDULE CHECK PLAIN_LOADS
T=$(realpath ../../../../../tools/ct) OUT=$(realpath -m "${OUT:-../build/ct}") CCS=${CCS:-gcc clang} arch=$(uname -m)
mkdir -p $OUT
has() { for f; do grep -qw -m1 $f /proc/cpuinfo || return 1; done; }
if [[ $arch == x86_64 ]]; then
    pads=-fcf-protection marks='IBT SHSTK' objects='*.o' all='portable adx ifma' here=portable outside=
    ! has adx avx2 bmi2 || here+=' adx'
    ! has adx avx512ifma avx512vl avx512_vbmi2 gfni || here+=' ifma'
else
    pads=-mbranch-protection=standard marks=BTI objects='*.S*.o' all='portable a64' here=$all outside=getauxval
fi
BACKENDS=${BACKENDS:-$here} verdict=PASS
[[ "$BACKENDS $CCS" == "$all gcc clang" ]] || { verdict=INCOMPLETE && echo "skip all but $BACKENDS," $CCS; }
timed='entry|derive_[ab]_projective|derive_b_affine|derive_a?c_|derive_d|forward_projective|shared_affine|square$'
given='--inputs classes.py'

# build SUFFIX FLAGS: OUT/0/BACKEND-CC.so to OUT/7/BACKEND-CC.so
build() {
    for b in $BACKENDS; do for c in $CCS; do
        rm -rf "${OUT:?}/lib/$b-$c$1" "$OUT"/?/"$b-$c$1.so"
        make -s -C .. -j "${JOBS:-4}" BACKEND=$b CC=$c CFLAGS="-g $2" OUT=$OUT/lib/$b-$c$1
        CC=$c bash $T/link.sh $OUT $b-$c$1 adapter.c -I.. -DBACKEND=\"$b-$c\" $2 $OUT/lib/$b-$c$1/libderive.a
    done; done
}
each() { for b in ${3:-$BACKENDS}; do for c in $CCS; do echo $OUT/$1$b-$c$2; done; done; }
# refused REPORT COMMAND...: a control, in which every operation has to fail, with reports of this kind
refused() {
    "${@:2}" --only "${on:-} derive_a_affine" > $OUT/control || true
    [[ $(tail -n 1 $OUT/control) =~ ^([1-9][0-9]*)\ operations.*\ ([0-9]+)\ with && ${BASH_REMATCH[1]} == "${BASH_REMATCH[2]}" ]]
    (($(grep -cE "^ +$1" $OUT/control) >= BASH_REMATCH[1]))
    echo "control: $1, in all ${BASH_REMATCH[1]} operations"
}
# brief TITLE COMMAND...: the reports and the count
brief() { echo "$1" && shift && "$@" | grep -vE '^ok' | awk '!seen[$0]++'; }

# loads BUILDS: from OUT/steps, the plain loads of secrets and the loaded words that reach an address, a jump or a saved
# register, but for the adapter's, those of the AVX2 kernel for two powers on P-521 and SwiftEC's sign bit
loads() {
    awk -v which="$1" '/^ok/ { on = $2 ~ which }
        on && /(loaded word|plain load):/ && !/: [a-z_0-9]+ at adapter.c|plain.*(p521_avx2_|top_bit)/' $OUT/steps
}
taint() {
    [[ $(bash $T/valgrind/selftest.sh | tail -n 1) == PASS ]]
    brief Valgrind python3 $T/valgrind/taint.py $(each 0/ .so "${BACKENDS/ifma/}") $given
    refused branch python3 $T/valgrind/taint.py $(each 0/ .so:branch "${BACKENDS/ifma/}")
    if [[ $arch == x86_64 ]]; then
        echo steptaint
        STEPTAINT_LOADS=1 python3 $T/steptaint/steptaint.py $(each 0/ .so) $given --cleared > $OUT/steps || { grep -vE '^ok|load' $OUT/steps; false; }
        sed -nE '/ (derive|fourth|[a-z_]*square)/s/^ok +(.*) instructions at .*(plain loads [0-9]+).*(loaded words [0-9]+).*/\1 instructions, \2, \3/p' $OUT/steps | sort
        grep operations $OUT/steps
        loads 'adx|ifma' | sed 's/^/FAIL/' | { ! grep .; }
        echo "control: $(loads portable | grep -c .) loads of these kinds in portable"
        refused branch python3 $T/steptaint/steptaint.py $(each 0/ .so:branch) --once
        refused 'left on the stack' python3 $T/steptaint/steptaint.py $(each 0/ .so:bare) --once --cleared
        on='(ifma.*|p521)' refused MXCSR python3 $T/steptaint/steptaint.py $(each 0/ .so:bare "${BACKENDS/portable/}") --once # adx has no vector products for P-384
        [[ $(bash $T/cmov/selftest.sh | tail -n 1) == PASS ]]
        brief cmov python3 $T/cmov/cmov.py $(each 0/ .so)
    fi
}
scan() {
    calls=$(nm -u $(each lib/ /libderive.a) | awk '$1 == "U" && $2 !~ /^(fastp|h2g|p384|p521|guarded|_GLOBAL)/ { print $2 }' | sort -u | xargs)
    echo "calls out of the library: ${calls:-none}"
    [[ $calls == "$outside" ]]
    brief scan python3 $T/scan/scan.py $(each 0/ .so) $given
    for left in registers vectors stack; do refused $left python3 $T/scan/scan.py $(each 0/ .so:bare); done
}
float() { python3 $T/float/float.py $(each 0/ .so); }
landing() {
    brief read python3 $T/landing/landing.py read $(shopt -s nullglob && each lib/ "-pads/$objects") --marks "$marks"
    brief step python3 $T/landing/landing.py step $(each 0/ -pads.so) --first
    [[ $arch == x86_64 ]] || brief real python3 $T/landing/landing.py real $(each 0/ -pads.so) --run "$T/build/qemu/bin/qemu-aarch64 -cpu max"
}
# Other levels of optimisation, on the operations that are timed.
levels() {
    [[ $arch == x86_64 || $(bash $T/valgrind/selftest.sh | tail -n 1) == PASS ]]
    for level in -O1 -O3 -Os; do
        build $level $level
        if [[ $arch == x86_64 ]]; then brief "$level steptaint" python3 $T/steptaint/steptaint.py $(each 0/ $level.so) $given --cleared --only "$timed"
        else brief "$level Valgrind" python3 $T/valgrind/taint.py $(each 0/ $level.so) $given --only "$timed"; fi
        brief "$level scan" python3 $T/scan/scan.py $(each 0/ $level.so) $given --only "$timed"
    done
}

what=${1:-} && shift || true
case $what in
build) build '' -O2 ;;
time)
    build '' -O2
    python3 $T/run.py $OUT/time $(each @/ .so) --inputs classes.py --only "$timed" "$@" ;;
join) python3 join.py "$@" > ../../../results/timing.new && cd ../../.. &&
    python3 $T/../check/record.py write timing results/timing.txt PASS $(grep -v '!code/c/ct' code/c/ct/files.txt) results/timing.csv < results/timing.new && rm results/timing.new ;;
taint | scan | float | landing | levels)
    case $what in landing) build -pads "-O2 $pads" ;; levels) ;; *) build '' -O2 ;; esac
    before=$(cd ../../.. && python3 $T/../check/record.py hash $(< code/c/ct/files.txt))
    { for c in $CCS; do echo "$($c --version | head -n 1):" $BACKENDS; done && $what; } | sed "s|$OUT/||" | tee $OUT/$what.txt
    [[ -z ${RECORD:-} ]] || (cd ../../.. && BEFORE=$before python3 $T/../check/record.py write $what results/$what-$arch.txt $verdict $(< code/c/ct/files.txt) < $OUT/$what.txt) ;;
*) sed -n '2,4p' run.sh && exit 2 ;;
esac
