#!/bin/sh
# Checks that the compiled code makes the same jumps and uses the same addresses for different
# secrets. Usage: sh trace/run.sh
set -e
cd "$(dirname "$0")"
out=${CARGO_TARGET_DIR:-../target}/trace
mkdir -p "$out"

rustc --edition 2021 -C opt-level=3 -C codegen-units=1 -C target-cpu=native \
    -C llvm-args=-x86-cmov-converter=false --cfg trace \
    --crate-type staticlib --crate-name kem --emit asm,link --out-dir "$out" ../src/lib.rs
python3 hook.py < "$out/kem.s" > "$out/hooked.s"
cc -O1 -fno-builtin main.c "$out/hooked.s" "$out/libkem.a" -lpthread -ldl -lm -o "$out/trace"

# setarch -R turns off address randomization.
for case in 0 1 2 3 4 5 6 7; do setarch -R "$out/trace" $case; done > "$out/traces"

expect() {
    found=$(grep "^$1 " "$out/traces" | sort -u | wc -l)
    echo "$1: $found distinct among 8 traces"
    [ "$found" = "$2" ]
}
expect Gen 1
expect Encaps 1
expect Decaps 1
expect leaky-address 8
expect leaky-branch 8
echo passed
