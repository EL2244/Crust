#!/usr/bin/env bash
# ./check.sh quick [DOC…]      pages, the build of lean/, its audit, the clause tables and the short vectors
# ./check.sh one [DOC…]        also the theorems, their basis and lock, all vectors, the second texts and a replay
# ./check.sh full [DOC…]       the same from a clean build, then Lean 4.33.1, two other kernels and references/
# ./check.sh mutants [DOC…]    changes of each definition against the vectors and the proofs
# The default is every document, and Fips202 for one. With --record after the level, the results are stored in results/.
# VECTORS names a folder with the complete files of vectors, and LEAN435 an unpacked Lean 4.35 release. JOBS bounds the
# files built at once (4, about 1.5 GB each), and HEAVY those that evaluate in the kernel (1, up to 8 GB).
cd "$(dirname "$0")" && JOBS=${JOBS:-4} && . ../../tools/check/lib.sh
export LEAN_NUM_THREADS=$JOBS HEAVY=${HEAVY:-1}
level=${1:-quick} store=() named=("${@:2}")
[[ ${2:-} != --record ]] || store=(--record) named=("${@:3}")
docs=${named[*]:-$([[ $level == one ]] && echo Fips202 || basename -s .lean lean/Standards/*.lean)}
# A second text is one more document, in a copy of the note with second/ laid over it.
at=$PWD strict=--log-level=error project=theorems
for doc in $docs; do
    [[ $level =~ quick|mutants || ! -e second/lean/Standards/${doc}Second.lean ]] || docs+=" ${doc}Second"
done
[[ $docs != *Second* ]] || at=$PWD/.lake/notes/second
docs=$(printf '%s\n' $docs | awk '!seen[$0]++' | xargs)

modules() { # modules FOLDER LIBRARY DOC…
    local top doc
    for top in $1 second/$1; do for doc in "${@:3}"; do
        (cd "$top" && find $2/$doc.lean $2/$doc -name '*.lean') 2> /dev/null || :
    done; done | sed 's/.lean$//; s|/|.|g'
}
# Forms, the shapes in which other notes use the definitions, belongs to no one document.
forms=$([[ $level == full && -z ${named[*]} ]] && basename -s .lean lean/Forms/*.lean | sed s/^/Forms./ || :)
light=$(modules lean Standards $docs | grep -v Kernel) heavy=$(modules lean Standards $docs | grep Kernel || :)

words() {
    local start='^(.* in|\s*(@\[.*\]|private|protected|public|meta|scoped|local|noncomputable|nonrec))*\s*(partial|opaque|unsafe|axiom|elab|elab_rules|run_(cmd|elab|meta|tac)|#eval!?)\s'
    ! { grep -rnsE "$start|\b(sorry|native_decide|bv_decide|implemented_by|extern|skipKernelTC|addDecl)\b" --include='*.lean' \
        --exclude-dir=.lake lean/Standards lean/Forms theorems second/lean/Standards second/theorems references || :; } | grep .
}
mathlib() { [[ -e theorems/.lake/packages/mathlib/.lake/build ]] || env -C theorems lake exe cache get; }
definitions() {
    [[ $level != full ]] || rm -rf lean/.lake theorems/.lake/build .lake
    [[ "$at" == "$PWD" ]] || tools/overlay.sh "$at"
    env -C "$at/lean" lake -q build $strict $light $(modules lean Run $docs) Run.Lines
}
kernel() { [[ -z $heavy$forms ]] || LEAN_NUM_THREADS=$HEAVY env -C "$at/lean" lake -q build $strict $heavy $forms; }
theorems() { env -C "$at/theorems" lake -q build $strict Theorems.Basic $(modules theorems Theorems $docs); }
declarations() {
    env -C "$at/$project" lake env lean --run "$at/tools/Audit.lean" "$@" > "$logs/declarations"
    echo "$(wc -l < "$logs/declarations") declarations"
}
clauses() { python3 "$at/tools/clauses.py" check $1 < "$logs/declarations"; }
shared() { env -C "$at/theorems" lake env "$at/tools/shared.sh" "$1" "$logs/declarations" "${@:2}"; }
lock() {
    shared $1 lock
    [[ -z ${WRITE:-} || "$at" == "$PWD" ]] || cp "$at/lean/Standards/$1/claims.lock" $([[ $1 != *Second ]] || echo second/)lean/Standards/$1/
}
replay() { LEAN_NUM_THREADS=$HEAVY env -C "$at/theorems" lake env leanchecker "$@"; echo "$# modules"; }
vectors() { # vectors DOC plain|fast SET…
    local d=$logs/$1-$2
    mkdir -p "$d/v"
    python3 "$at/tools/runner.py" $1 "$d" $2
    "$at/tools/vectors.sh" $1 "$d/v" "${@:3}"
    "$d/run" "$d"/v/* > "$d/log" || { grep -vE ' ([0-9]+) of \1 pass$' "$d/log"; return 1; }
    awk '{n += $(NF - 1)} END {print n, "lines"}' "$d/log"
    rm -rf "$d"
}
older() {
    tools/overlay.sh "$logs/notes/older"
    cd "$logs/notes/older/lean"
    lake +leanprover/lean4:v4.33.1 -q build $light
    [[ -z $heavy ]] || LEAN_NUM_THREADS=$HEAVY lake +leanprover/lean4:v4.33.1 -q build $heavy
}
change() {
    mkdir -p "$logs/$1"
    SEED=1 VECTORS= "$at/tools/vectors.sh" $1 "$logs/$1" short
    THEOREMS=1 env -C "$at/theorems" lake env python3 "$at/tools/mutate.py" $1 "$logs"/$1/*
}

begin() {
    stage tests/needs python3 python3 -c 'import sys, importlib.util as u
if not (u.find_spec("cryptography") and u.find_spec("Crypto")): sys.exit(print("skip: pip install -r tools/requirements.txt") or 77)'
    if [[ -z ${named[*]} ]]; then
        stage text python3 text
        stage generated =tests/needs python3 tools/table.py check
    fi
    stage audit/words grep words
    stage build/definitions lake definitions
}
quick() {
    project=lean
    begin
    stage audit/declarations =build/definitions declarations $light
    for doc in $docs; do
        # The parts that documents share (Basic, Field, …) have no number in their names and no clauses.
        [[ ! $doc =~ [0-9] ]] || stage tests/clauses-$doc =audit/declarations clauses $doc
        stage vectors/$doc '=build/definitions =tests/needs' vectors $doc plain short
    done
}
one() {
    begin
    stage build/mathlib lake mathlib
    stage build/kernel =build/definitions kernel
    stage build/theorems '=build/kernel =build/mathlib' theorems
    stage audit/declarations =build/theorems declarations $light $heavy $forms $(modules theorems Theorems $docs)
    stage controls '=build/definitions =tests/needs' "$at/tools/controls.sh"
    for doc in $docs; do
        [[ ! $doc =~ [0-9] ]] || stage tests/clauses-$doc =audit/declarations clauses $doc
        stage audit/$doc =audit/declarations shared $doc audit
        stage basis/$doc =audit/declarations shared $doc basis
        stage lock/$doc =audit/declarations lock $doc
        stage replay/$doc =build/theorems replay $(modules lean Standards $doc) $(modules theorems Theorems $doc)
        stage vectors/$doc '=build/definitions =tests/needs' vectors $doc plain short long
        twins=$(modules lean Standards $doc | grep -x "Standards.$doc.Fast" || :)
        stage vectors/$doc-fast '=build/definitions =tests/needs' vectors $doc fast ${twins:+short long} fast
    done
}
full() {
    strict=--wfail
    one
    stage vectors/complete '$VECTORS' echo the complete files
    stage build/4.33.1 lake older
    stage kernels '=audit/declarations $LEAN435' shared "$docs" kernels --slices --split-numerals ${PASSED:+--passed "$PASSED"}
    [[ -z ${named[*]} ]] || return 0
    ALL=1 stage basis/spec =audit/declarations shared "$docs" audit basis spec
    stage replay/Forms =build/theorems replay $forms
    # These prove definitions equal to those of an outside library, which they fetch and build.
    for name in symcrypt verified-garbage wychelean; do stage build/$name 'lake $LEAN435' references/$name/check.sh; done
}
mutants() {
    begin
    stage build/mathlib lake mathlib
    stage build/theorems '=build/definitions =build/mathlib' theorems
    for doc in $docs; do
        stage mutants/$doc '=build/theorems =tests/needs' change $doc
        [[ ! -e lean/Standards/$doc/Requirements.lean ]] ||
            PART=Requirements stage mutants/$doc-requirements '=build/theorems =tests/needs' change $doc
    done
}

covers=(. '!*/survivors.tsv' '!tools/documents.tsv' '!tools/table.py' '!figures/*')
check $level "${store[@]}"
