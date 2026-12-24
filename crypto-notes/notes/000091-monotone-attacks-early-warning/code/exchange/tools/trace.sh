#!/bin/bash
# Compares traces of branches, memory addresses and memory masks for different secrets and one public seed. Needs gcc.
# In the crate's folder: "bash tools/trace.sh build" once, then "bash tools/trace.sh SET PART NUMBER...".
# PART is attempt or control. Use numbers of equal length, so that the program's arguments do not move its stack.
target=${CARGO_TARGET_DIR:-target}
if [ "$1" = build ]; then
    cargo rustc --release --offline --bin exchange -- --emit asm,link &&
        python3 tools/trace.py "$(ls -t $(find $target/release -name "exchange*.s") | head -1)" > $target/traced.s &&
        gcc -O2 -msse4.2 -o $target/traced $target/traced.s tools/marks.c -lm -lgcc_s
else
    for n in "${@:3}"; do echo "$1 $2 $n: $(env -i /usr/bin/setarch -R $target/traced trace $1 $n $2)"; done
fi
