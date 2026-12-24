#!/usr/bin/env bash
# ./check.sh quick      pages, short programs of the designs, the models and the figure, one crate, the S-box, generated lists and stored records
# ./check.sh one        the lattice VRF's programs and crate, and one folder of lean/ (Vrf/Core), from source
# ./check.sh full       all programs, all crates with each backend, taint runs, all of lean/ with the ties
# ./check.sh mutants    changes of the crates against tests and ties, and of the definitions and statements against proofs and witnesses
# ./check.sh timing     the timing test of the lattice VRF's prover in C, with its planted delays
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
# WORK names a folder outside the note for scans and marks of what has passed. REQUIREMENTS.md lists the tools.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
export WORK=${WORK:-$logs/work}
export SCANS=$WORK/scans SLICE=30e6 HEAVY=3
tainted=(d-{lattice,hash,symmetric,ring,sys-transparency})

programs() {
    local code=0
    python3 run.py --jobs "$JOBS" "$@" || code=$?
    if ((code == 3)); then echo "skip: a program could not run on this machine"; else return $code; fi
}
crate() { cd "$1" && cargo test --locked --quiet "${@:2}"; }
crates() {
    local c
    for c in code/primitives/ designs/*/rust/; do
        (crate "$c" --release -- --include-ignored)
    done
    bash lean/ties/test/release.sh
}
reading() { sh lean/check.sh --jobs "$JOBS" "$@"; }
both() {
    reading "$@"
    reading --ties "$@"
}
lists() {
    python3 code/primitives/sbox.py
    python3 lean/check/claims.py --check
    same lean/ties/test/cfg-lean.txt python3 lean/ties/test/cfg-lean.py
}
covered() {
    same lean/ties/test/public.txt python3 lean/ties/test/public.py
    same lean/ties/test/premises.txt bash lean/ties/test/premises.sh
    echo "COUNT $(grep -vc '^#' lean/ties/test/public.txt) public items, $(grep -c '^PREMISE' lean/ties/test/premises.txt) premises on calls"
}
# The files that the crates' builds read, and those that their tests add.
built=(rust-toolchain.toml code/primitives/{Cargo.toml,src} designs/*/rust/{Cargo.toml,src,benches})
tested=("${built[@]}" code/{dropped,flags}.rs code/primitives/{Cargo.lock,tests} designs/*/rust/{Cargo.lock,.cargo,tests,vectors})
sanitized() {
    dynamic sanitize crates "${tested[@]}" code/test.sh -- bash -ec 'for c in code/primitives designs/*/rust; do
        code/test.sh $c default; ! grep -q "^portable = " $c/Cargo.toml || code/test.sh $c portable; done'
}
fuzzed() {
    dynamic fuzz crates "${built[@]}" code/fuzz -C code/primitives -- \
        env RUSTFLAGS=-Ctarget-cpu=native cargo fuzz build --fuzz-dir ../fuzz --no-trace-compares
}
stored() {
    python3 lean/ties/test/mutants.py --check
    records mutants-{written,drawn,ties} {sanitize,miri,fuzz}-crates "${tainted[@]/#/taint-}"
}
# kit SUFFIX OPTION...: the checks of tools/lean on lean/, after the stage build/SUFFIX
kit() {
    local name part=$1
    shift
    for name in audit basis lock; do stage $name/$part =build/$part proofs "$@" $name; done
    stage audit/$part-built =build/$part proofs "$@" built
    stage replay/$part =build/$part proofs "$@" replay --passed "$WORK/replayed"
    stage kernels/$part "=build/$part \$LEAN435" proofs "$@" kernels --slices --split-numerals --passed "$WORK/kernels"
}
# changed NAME OPTION...: mutate on several parts at a time, then on all, where it takes the verdicts kept.
changed() {
    local kept=$WORK/mutants-$1 name=$1
    shift
    mkdir -p "$WORK"
    awk '$1 == "part" { print $2 }' lean/claims.txt |
        JOBS=4 xargs -P $(((JOBS + 3) / 4)) -I% python3 "$TOOLS/lean/check.py" -C lean --part % mutate "$@" --resume "$kept" --keep-limits > /dev/null || true
    proofs mutate "$@" --resume "$kept" --keep-limits ${RECORD:+--record results/mutants-$name.txt}
}

quick() {
    stage text python3 text
    stage generated/short python3 programs --upto 30 model figures designs/d-{lattice,symmetric,hash,ring,sys-transparency,hybrid}
    stage tests/table-vrf cargo crate designs/d-hash/rust
    stage generated/lists python3 lists
    stage records python3 stored
}
one() {
    stage generated/lattice python3 programs --without avx512ifma designs/d-lattice
    stage tests/lattice cargo crate designs/d-lattice/rust
    stage build/core lake reading --build Vrf/Core
    stage audit/core-reading =build/core reading Vrf/Core
    kit core --part Vrf/Core
}
full() {
    stage text python3 text
    for part in 1 2 3 4 5; do stage generated/programs-$part python3 programs --without avx512ifma --part $part/5; done
    stage generated/ifma 'python3 +avx512ifma' programs --with avx512ifma
    stage tests/crates cargo crates
    stage sanitize/address cargo sanitized
    stage sanitize/miri cargo dynamic miri crates "${tested[@]}" code/miri.sh -- code/miri.sh
    stage fuzz cargo-fuzz fuzzed
    stage generated/lists python3 lists
    stage generated/translation 'charon aeneas' python3 lean/ties/translate.py --check
    stage controls/valgrind valgrind env OUT="$WORK/ct" bash "$TOOLS/ct/valgrind/selftest.sh"
    for name in "${tainted[@]}"; do
        stage taint/$name 'cargo valgrind @x86_64 +avx512_vnni' python3 code/taint/run.py $name
    done
    stage build/lean lake both --build
    stage audit/lean-reading =build/lean both
    kit lean
    stage generated/ties '=build/lean cargo' covered
    stage vectors/lean =build/lean reading --vectors
    stage vectors/ties '=build/lean cargo' reading --ties --vectors
    stage controls/kit lake proofs controls
    stage controls/reading lake reading --controls
    stage records python3 stored
}
mutants() {
    stage build/lean lake both --build
    stage mutants/written =build/lean changed written --sample 0 --strict
    stage mutants/drawn =build/lean changed drawn --own --sample 4 --only 'Vrf.*' --only 'VrfRefine.*'
    for set in primitives lattice table ascon ring rotation; do
        stage mutants/$set 'cargo-mutants +aes +pclmulqdq +avx512f' mutate $set
    done
    stage mutants/ties '=build/lean cargo-mutants charon aeneas' python3 lean/ties/test/mutants.py
    stage records python3 records
}
timing() {
    stage timing/lattice clang programs --without avx512ifma designs/d-lattice:delay
    stage timing/lattice-ifma 'clang +avx512ifma' programs --with avx512ifma designs/d-lattice:delay
}

check "$@"
