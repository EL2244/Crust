#!/usr/bin/env bash
# ./check.sh quick      the stored records hold for the present files
# ./check.sh one        the layer of standard games against VCVio, from source
# ./check.sh full       all proofs
# ./check.sh mutants    changes of the games and of the translations against the proofs
# With --record after the level, the results are stored in results/. LEAN435 names an unpacked Lean 4.35 release.
# PASSED names a folder in which the stage kernels keeps what has passed.
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
covers=(. "!survivors.txt")

libraries() {
    lake exe cache get
    lake build VCVio VCVio/LatticeCrypto.HardnessAssumptions.ShortIntegerSolution VCVio/LatticeCrypto.MLDSA.SecurityNMA \
      VCVio/LatticeCrypto.MLDSA.Concrete.NTT VCVio/LatticeCrypto.MLDSA.Concrete.Rounding
}
build() {
    libraries
    for world in $(sed -n 's/^\[\(.*\)\]$/\1/p' worlds.toml); do ./build.py "$world"; done
}
checks() { python3 "$TOOLS/lean/check.py" "$@"; }
# Recursions in the definitions of a note are classed in the list of that note, and those of this folder here.
basis() {
    local said
    said=$(checks basis || true)
    grep -E '^(PASS|FAIL) basis' <<< "$said"
    if grep -vE '^(PASS|FAIL) basis' <<< "$said" | grep -vE '^statement: number ([^G]|G[^a])'; then return 1; fi
    echo "no unclassed recursion under Games"
}
# changes NAME N PART…: N changes in each part, in the files of this folder that it names
changes() { checks $(printf -- '--part %s ' "${@:3}") mutate --own --only 'Games.*' --sample "$2" ${RECORD:+--record results/mutants-$1.txt}; }

quick() {
    stage records python3 records check-full mutants-{main,rest}
}
one() {
    stage build/libraries lake libraries
    stage build =build/libraries ./build.py main Games.VCVio.{Cpa,Kem,Keyed,Lattice}
}
full() {
    stage build lake build
    stage basis =build basis
    for name in audit lock replay; do stage $name =build checks $name; done
    stage kernels '=build $LEAN435' checks kernels ${PASSED:+--passed "$PASSED"}
    stage records python3 records mutants-{main,rest}
}
mutants() {
    stage build lake build
    stage mutants/main =build changes main 500 main
    stage mutants/rest =build changes rest 100 n7-65 m1-quorum-65 n12-{floors,multipliers,ledger,sponge,kit,walks,signers,signers-wide,privacy,lattice,collapsing} n16
}

check "$@"
