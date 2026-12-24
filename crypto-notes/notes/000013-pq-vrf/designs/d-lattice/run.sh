#!/bin/bash
# Builds vrf.c and tests it. usage: run.sh build | test | time | taint | delay | builds | objects | memcheck, and time, taint, delay or builds with a second word, avx2 or ifma
# The build for Cascade Lake has AVX-512 without IFMA, and so the plain arithmetic, as the build for AVX2 has.
set -e -o pipefail; cd "$(dirname "$0")"; O=build; mkdir -p $O; export PYTHONDONTWRITEBYTECODE=1
F="clang -w -O3 -g -mprefer-vector-width=512 -fno-strict-aliasing -I$O"; CC="$F driver.c -lcrypto -lgmp -lm"
case $2 in avx2) M=-march=haswell;; ifma) M=-march=icelake-server;; *) M=-march=cascadelake;; esac
plant() { # plant NAME OLD NEW [FLAGS]: builds $O/NAME/driver from a copy of vrf.c in which NEW stands for OLD
    mkdir -p $O/$1; cp driver.c $O/$1; grep -qF "$2" vrf.c; old="$2" new="$3" perl -pe 's/\Q$ENV{old}\E/$ENV{new}/' vrf.c > $O/$1/vrf.c; ${CC/driver.c/$O/$1/driver.c} $4 -o $O/$1/driver; }
fails() { code=0; "$@" || code=$?; [ $code = 1 ]; }
line() { grep -nF "$1" vrf.c | cut -d: -f1; }
case $1 in
build) python3 tables.py > $O/tables.h; $CC -march=native -o $O/driver;;
time) $CC $M -o $O/time$2; $O/time$2 time $([ "$2" = avx2 ] && echo 300 || echo 2000);;
delay) $CC $M -o $O/delay$2; $O/delay$2 delay 40000;;
test) $O/driver flips; $O/driver leak 20000; python3 tests.py $O; python3 literal.py;;
builds) $CC $M -o $O/one$2; $O/one$2 ring; $CC -march=x86-64 -o $O/base; $O/base vectors > $O/base.txt; $O/one$2 vectors | cmp - $O/base.txt; echo "the same 12 proofs as the build for baseline x86-64"
    plant short$2 'size*(n + 100)' 'size*(n - 1)' $M; $O/short$2/driver vectors | cmp - $O/base.txt; echo "the same 12 proofs when every matrix runs out of its first draws"
    n=0; while IFS='|' read old new; do plant wrong$2 "$old" "$new" $M; fails $O/wrong$2/driver ring > /dev/null; n=$((n + 1)); done <<< '(IFMA ? 8 : 4096)*Q|(IFMA ? 7 : 128)*Q
8*SPAN*Q : 0|Q : 0
i < 8 : !first|i < 4 : 0
cols < 15 ? y : fold(y)|cols < 15 || IFMA ? y : y - 4*Q
+ PRIME/2) - PRIME/2|+ PRIME/4) - PRIME/4
a[i][d] >> 29|a[i][d] << 5 >> 34'
    echo "control: $n wrong bounds in the arithmetic are found";;
objects) # No instruction of vrf.c computes in floating point or divides. Those that only move or mask bits in vector registers are left aside.
    scan() { # scan CPU FILE: what it finds goes to $O/code (machine code), $O/calls (library calls) and $O/wide (LLVM's code, for divisions that become loops)
        $F -march=$1 -c $2 -o $O/vrf.o; $F -g0 -march=$1 -S -emit-llvm $2 -o $O/vrf.ll; objdump -d --no-show-raw-insn $O/vrf.o > $O/vrf.s; nm -u $O/vrf.o > $O/vrf.nm
        awk -F'\t' 'NF > 1 { sub(/^\{[a-z]*\} */, "", $2); split($2, a, " "); print a[1] }' $O/vrf.s | sort -u | grep -E '^(i?div|f|v?cvt|v?[a-oq-uw-z][a-z0-9]*[sp][sdh][xyz]?$)' |
            grep -vE '^v?(mov|broadcast|and|or|xor|shuf|unpck|blend|insert|extract|test)' > $O/code || true
        awk '{ print $2 }' $O/vrf.nm | grep -vE '^(EVP_|__gmpn_(add_1|divrem_1|lshift|mul_1|rshift)$|(malloc|free|memcpy|memset)$)' > $O/calls || true
        grep -E '= [us](div|rem) i([0-9]{3}|[7-9][0-9])' $O/vrf.ll > $O/wide || true; }
    plant double 'return x >> 25;' 'return __builtin_convertvector(__builtin_convertvector(x, double __attribute__((ext_vector_type(8))))*0x1p-25, V);'
    plant divide '3*(y >> 9)' '*seed*(*p / *seed)'; plant call 'return p >> 128;' 'return a/b;'; plant loop 'return p >> 128;' 'return p/(((big)1 << 128) + (attempts < 0));'
    for m in icelake-server cascadelake haswell x86-64; do
        scan $m vrf.c; [ ! -s $O/code -a ! -s $O/calls -a ! -s $O/wide ]
        for c in double:code divide:code call:calls loop:wide; do scan $m $O/${c%:*}/vrf.c; [ -s $O/${c#*:} ]; done
        echo "$m: no floating point, no division, and calls only to OpenSSL, libc and the coder's GMP; four planted uses are found"
    done;;
taint) # MemorySanitizer reserves terabytes of address space, so it fails under a limit on data. Its real memory is capped here.
    T="$M -fsanitize=memory -fno-sanitize-memory-param-retval"; export MSAN_OPTIONS=hard_rss_limit_mb=500:poison_in_malloc=0:symbolize=0:exitcode=1; C=control$2
    $CC $T -o $O/taint$2; setarch -R $O/taint$2 vectors > $O/taint$2.txt; $O/driver vectors | cmp - $O/taint$2.txt; echo "no secret branch or address in key generation, evaluation and $(wc -l < $O/taint$2.txt) proofs"
    stops() { plant $C "$1" "$2" "$T"; fails setarch -R $O/$C/driver vectors > $O/$C/log 2>&1; addr2line -i -e $O/$C/driver $(grep -om1 '+0x[0-9a-f]*' $O/$C/log) | grep -o 'vrf\.c:[0-9]*' | cut -d: -f2 > $O/$C/at; }
    stops 'PUBLIC(s, sizeof s);' ''; at=$(head -1 $O/$C/at); [ $at -gt $(line 'The coder sees') -a $at -lt $(line 'Fan-out and the tests') ]; echo "control: with the end state left secret, the checker stops in the coder"
    stops 'return x >> 25;' 'if (x[0] >> 47) __asm__ volatile(""); return x >> 25;'; grep -qx $(line 'return x >> 25;') $O/$C/at; echo "control: a branch on the top bit of a ring product is found"
    stops 'w[j][i] = y & WIDE;' 'w[j][i] = y & WIDE; if (y >> 199 & 1) __asm__ volatile("");'; grep -qx $(line 'w[j][i] = y & WIDE;') $O/$C/at; echo "control: a branch on the top bit of the value is found"
    stops 'H(y, 32, key, x, xn, 2' 'if (d >> 135) __asm__ volatile(""); H(y, 32, key, x, xn, 2'; grep -qx $(line 'H(y, 32, key, x, xn, 2') $O/$C/at; echo "control: a branch on the rounded value is found"
    stops 'if (guard) wide |=' 'if (guard && low - U/2 >> 255) __asm__ volatile(""); if (guard) wide |='; grep -qx $(line 'if (guard) wide |=') $O/$C/at; echo "control: a branch in the guard of the claim is found"
    for verdict in '*p == 255' 'walk(' 'over' 'tests('; do stops "shown($verdict" "($verdict"; grep -qx $(line "shown($verdict") $O/$C/at; echo "control: with the verdict of $verdict left secret, the checker stops there"; done
    $CC $M -o $O/path$2; plant $C '| 1)); FOR(l, STATE)' '| 1)); if (step) FOR(l, STATE)' $M
    for seed in 1 2; do setarch -R $O/path$2 path $seed > $O/path$2$seed.txt & setarch -R $O/$C/driver path $seed > $O/$C/path$seed.txt & done; for job in $(jobs -p); do wait $job; done
    cut -d, -f1,2 $O/path$2[12].txt; grep -q 'verdict 0' $O/path${2}1.txt; grep -q 'verdict 1' $O/path${2}2.txt; [ "$(cut -d: -f2 $O/path${2}1.txt)" = "$(cut -d: -f2 $O/path${2}2.txt)" ]; echo "both keys take the same path"
    [ "$(cut -d: -f2 $O/$C/path1.txt)" != "$(cut -d: -f2 $O/$C/path2.txt)" ]; echo "control: when the walk skips steps of zero, the paths differ";;
memcheck) # Valgrind, as tools/ct/valgrind builds it, reads the machine code and follows carries unaided, but lacks AVX-512, so it runs the AVX2 build.
    T=${TOOLS:-../../../../tools}/ct; make -s -C $T/valgrind OUT=$PWD/$O/ct
    check() { $F -march=haswell -gdwarf-4 -shared -fPIC -Wl,-z,now -I$T $1/memcheck.c -lcrypto -lgmp -o $2.so && python3 $T/valgrind/taint.py $2.so --build $O/ct --classes '^$' --only $3 > $2.txt; }
    check . $O/memcheck . &
    unshown() { C=$O/unshown$(line "shown($1"); mkdir -p $C; cp memcheck.c $C; new="($1" perl -pe 's/\Qshown$ENV{new}\E/$ENV{new}/' vrf.c > $C/vrf.c; fails check $C $C/memcheck vector; }
    verdicts=('*p == 255' 'walk(' 'over' 'tests('); for verdict in "${verdicts[@]}"; do unshown "$verdict" & done; for job in $(jobs -p); do wait $job; done
    for verdict in "${verdicts[@]}"; do # each control leaves one verdict secret
        at=$(line "shown($verdict"); sed -n 2p $O/unshown$at/memcheck.txt | grep -q "branch: [a-z]* vrf.c:$at "; echo "control: with the verdict of $verdict left secret, the checker reports it first"
    done
    echo "no secret branch, address or division in key generation, evaluation, a proof of five attempts and two proofs under other keys";;
*) exit 2;;
esac
