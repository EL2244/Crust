#!/usr/bin/env bash
# ./check.sh quick      pages, and the model against this processor on the forms that the notes use
# ./check.sh one        the theorems on observers, from source
# ./check.sh full       pages, stored records, tests on this processor and QEMU, and all proofs
# ./check.sh mutants    mutants of the definitions against the tests
# LEAN435 names an unpacked Lean 4.35 release. With SAIL_PROOFS set, Sail's models are built (hours).
cd "$(dirname "$0")" && . ../../tools/check/lib.sh
ulimit -s unlimited
arch=$([[ $(uname -m) == aarch64 ]] && echo a64 || echo x86)
qemu='qemu-aarch64 -cpu max,sve256=on'
# QEMU 8.2 keeps the upper bits of SVE registers after some Neon instructions
qemu10=$(qemu-aarch64 --version 2> /dev/null | grep -E 'version [1-9][0-9]+[.]')

quick() {
    stage text python3 text
    stage tests/forms 'lake cc' env N=4 bash test/run.sh $arch used
    stage records python3 records processors emulators bytes mutants
}
one() {
    stage build lake env -C lean lake build Isa.Seen
}
full() {
    stage text python3 text
    stage records python3 records processors emulators bytes mutants
    stage build lake env -C lean lake build
    for name in audit basis lock replay controls; do stage $name =build proofs $name; done
    stage kernels '=build $LEAN435' proofs kernels
    stage tests/processor '=build cc' bash test/run.sh $arch used more sve control assembler decoder reached
    stage tests/bytes '=build cc' env ARCHS=${arch/x86/x64} bash test/bytes/run.sh "$logs/bytes"
    stage tests/qemu '=build $qemu10 aarch64-linux-gnu-gcc' env KNOWN='ld1 .v1.d..1.' RUN="$qemu" VL=256 bash test/run.sh a64 used more sve control assembler decoder
    stage build/sail '=build $SAIL_PROOFS' bash lean/sail/check.sh models build report doubles replay
}
mutants() {
    export OUT=$logs/records && mkdir "$OUT"
    stage tests/records '@x86_64 lake cc' env N=15 bash test/run.sh x86 record      # run.c draws states in 15 ways
    stage tests/records-qemu 'lake qemu-aarch64 aarch64-linux-gnu-gcc' env RUN="$qemu" VL=256 bash test/run.sh a64 record
    stage mutants/x86 '=tests/records +avx512ifma +avx512_vbmi2 +avx512_vnni +gfni +vaes' python3 test/seeded.py "$OUT" x86
    stage mutants/a64 =tests/records-qemu python3 test/seeded.py "$OUT" a64 sve
    stage mutants/text '=tests/records =tests/records-qemu' python3 test/seeded.py "$OUT" text decoder
    stage mutants/observer lake python3 test/seeded.py "$OUT" observer
    stage mutants/sail '$SAIL_PROOFS' bash lean/sail/check.sh mutants
}

check "$@"
