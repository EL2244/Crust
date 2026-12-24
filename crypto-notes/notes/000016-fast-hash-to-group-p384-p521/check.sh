#!/usr/bin/env bash
# ./check.sh quick      pages, tests, generated files, vectors and stored records
# ./check.sh one        the smallest claim, from source
# ./check.sh full       sanitizers, fuzzing, quick, taint tracking, the explorations and all proofs
# ./check.sh mutants    changes of the code against the tests
# ./check.sh timing     timing tests on this processor
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh

# What the C is built from: its folder, and the reference with the vectors.
mapfile -t sources < <(python3 -c 'import tomllib; print(*tomllib.load(open("mutants.toml", "rb"))["guard"]["files"], sep="\n")')

counts() { make -s -C code/c CHECK=1 OUT=build/count build/count/count && code/c/build/count/count; }
symbol() {  # the step in C, and in this processor's assembly
    make -s -C code/c BACKEND=portable test-symbol
    for b in $([ $(uname -m) = x86_64 ] && echo adx:bmi2 ifma:avx512vl || echo a64:asimd); do
        if grep -qw ${b#*:} /proc/cpuinfo; then make -s -C code/c BACKEND=${b%:*} test-symbol; else echo "skip ${b%:*}"; fi
    done
}
lto() {  # -flto in CFLAGS changes no object
    for f in '' -flto; do make -s -C code/c OUT=build/lto$f CFLAGS="-O2 $f"; done
    for o in code/c/build/lto/*.o; do cmp $o code/c/build/lto-flto/${o##*/}; done
}
generated() {
    same code/c/constants.h python3 code/reference/constants.py
    same results/counts.txt counts
    python3 writeup/check-constants.py
    python3 bench/table.py --check
    figures/draw.sh --check
    same lean/Gen/Vectors.lean python3 lean/Gen/vectors.py
    same lean/Gen/Small.lean python3 lean/Gen/small.py
    same lean/Gen/Others.lean python3 lean/Gen/others.py
    lean/Gen/linked.sh texts
    lean/Gen/linked.sh refusals
    for f in $(sed -nE 's/^[A-Z]+\((\w+),.*/\1/p' code/c/maps.inc); do  # every map has a claim on its result
        sed '/^theorem lengths/,$d' lean/Challenge.lean | grep -E "((run|Map) F |f ∈ .*|^ +)\"$f(_projective|_affine|_x_only)?\"" > /dev/null
    done
    same lean/Gen/Keys.lean python3 lean/Gen/keys.py
    same lean/Gen/SymbolText.lean sh lean/Gen/symbol.sh
    same lean/Gen/Counts.lean python3 lean/Gen/counts.py
}
mathlib() { [[ -d lean/.lake/packages/mathlib/.lake/build/lib ]] || env -C lean lake exe cache get; }
build() {
    mathlib
    env -C lean lake build
}
programs() {  # the files that Lean reads the C through, written anew
    local old=$(sha256sum lean/Gen/P*.lean lean/Gen/Field.lean)
    sh lean/Gen/regen.sh
    sha256sum -c --quiet <<< "$old"
}
smallest() {
    mathlib
    cd lean
    lake build Proof.Claims.Derive
    printf 'import Proof.Claims.Derive\n#print axioms HashToGroup.Claim.total_onPairs\n' | lake env lean --stdin |
        grep -F '[propext, Classical.choice, Quot.sound]'
}
# A changed definition has to alter a value that Lean computes. For samples of the statements and of the models and
# contracts of the C programs, a broken witness or proof counts.
change() { proofs mutate "${@:2}" ${MUTANTS:+--resume "$MUTANTS/$1.tsv"} ${RECORD:+--record results/mutants-$1.txt}; }
definitions=(Spec.{Derive,Inverse,FourthRoot,Points,Distance,Game,Composition,Separation,Tries,Sums,Baselines,InPower,Cost}
    HashToGroup.Code.{words,mask,num,IsNum,Stands,Fit,Build.{at,at2,Is,left,Leaves,Triple,Projective,Affine,Map,bound,fits}})
statements=(Proof.Claims.{Bytes,Count,Derive,'F*',Games,Lines,'S*'} 'Proof.Symbol*')
models=('Spec.Symbol*' Spec.Program Spec.Portable Proof.Claims.Code)

# Sets with code for both architectures are judged on the outcomes of both, gathered in one folder MUTANTS.
both() {
    export MUTANTS=${MUTANTS:-$logs/mutants}
    python3 "$TOOLS/mutate/mutate.py" run $1
    for a in x86_64 aarch64; do grep -qs "^run.$a" $MUTANTS/$1/*.tsv || { echo "skip the verdict: no outcomes from $a in MUTANTS"; return; }; done
    mutate $1
}

spec() { (cd lean && lake -q build runner) && python3 code/reference/against_lean.py; }

quick() {
    stage text python3 text
    stage text/names python3 python3 writeup/check-names.py
    stage tests/reference python3 python3 code/reference/check.py
    stage tests/gcc 'gcc make python3' code/c/test/all.sh test gcc -O2
    stage tests/clang 'clang make python3' code/c/test/all.sh test clang -O2
    stage tests/listing 'objdump gcc make python3' code/listing.sh code/c/build/*-plain
    stage tests/lto 'cc make' lto
    stage tests/symbol 'cc make python3' symbol
    stage tests/flattened 'cc make python3' lean/Gen/linked.sh runs
    stage tests/bench 'cc make python3' make -s -C bench OUT=build/test test
    stage generated 'cc make python3' generated
    stage vectors python3 python3 code/reference/make_vectors.py --check
    stage records python3 records mutants-{reference,maps,binding,field,guard,symbol,flatten,definitions,statements,models} sanitize-{x86_64,aarch64} fuzz-code \
        {taint,scan,float,landing,levels}-{x86_64,aarch64} timing
}
one() {
    stage build lake smallest
}
full() {
    stage sanitize 'gcc make python3' dynamic sanitize "$(uname -m)" "${sources[@]}" -- bash -c 'BUILDS=checked code/c/test/all.sh test gcc -O1 $SANITIZE'
    stage fuzz 'clang make python3' dynamic fuzz code "${sources[@]}" --seconds 1200 -- bash -c 'code/c/test/all.sh fuzz "$FUZZ_CC"'
    quick
    stage tests/reference-full python3 same results/reference.txt python3 code/reference/check.py full
    stage tests/spec 'lake python3' spec
    stage tests/symbol-model 'gcc clang objdump lake python3' code/c/test/symbol_model.sh gcc clang
    stage tests/landing 'gcc clang' code/c/ct/run.sh landing
    for name in taint scan float levels; do stage taint/$name 'gcc clang valgrind' code/c/ct/run.sh $name; done
    stage tests/explore python3 python3 code/explore/run.py
    stage build lake build
    stage generated/programs =build programs
    stage audit =build proofs audit built used spec
    for name in basis lock replay controls; do stage $name =build proofs $name; done
    stage kernels/compare '=build $LEAN435' proofs compare
    SLICE=${SLICE:-30e6} stage kernels '=build $LEAN435' proofs kernels --slices
}
mutants() {
    stage mutants/reference python3 mutate reference
    stage mutants/maps 'cc make python3 +adx' mutate maps
    stage mutants/binding 'cc make python3' both binding
    stage mutants/field 'cc make python3' both field
    stage mutants/guard 'cc make python3' both guard
    stage mutants/symbol 'cc python3' both symbol
    stage mutants/flatten 'cc make python3' mutate flatten
    stage build lake build
    stage mutants/planted =build python3 lean/Gen/planted.py
    stage mutants/definitions =build change definitions --strict "${definitions[@]/#/--only=}"
    stage mutants/statements =build change statements --time 2 --sample 1500 "${statements[@]/#/--only=}"
    stage mutants/models =build change models --sample 200 --memory 16 "${models[@]/#/--only=}"
    stage records python3 records
}
timing() {
    stage timing 'gcc clang python3' code/c/ct/run.sh time
}

covers=(. ../000014-standards/lean ../000014-standards/theorems ../000015-processor-model/lean ../000002-fast-p521-p384/proofs)
check "$@"
