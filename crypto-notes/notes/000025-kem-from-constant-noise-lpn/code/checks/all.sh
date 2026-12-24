#!/bin/sh
# Runs every program, and compares its output with the stored one.
set -e
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT

check() {
    expected=$1
    shift
    "$@" > "$tmp/output"
    cmp "$tmp/output" "$expected"
    echo "$expected agrees"
}

for name in simulation_constants lpn_constants sd_constants failure_mean; do
    check out/$name.out python3 $name.py
done
for name in compress_tree compress_bound reference_encaps; do
    cc -O2 $name.c -lm -o "$tmp/$name"
done
check compress.tree "$tmp/compress_tree"
check ../implementation/src/compress/compress.tree cat compress.tree
check compress.tree python3 -c 'import re, sys
text = open("../../lean/ConstantNoise/Definitions/TreeFile.lean").read()
sys.stdout.buffer.write(int(re.search("0x[0-9a-f]+", text)[0], 16).to_bytes(4 * 5785, "little"))'
check out/compress_tree.sha256 python3 -c \
    'import hashlib; print(hashlib.sha256(open("compress.tree", "rb").read()).hexdigest())'
check out/compress_bound.out "$tmp/compress_bound" compress.tree
check out/reference_encaps.out "$tmp/reference_encaps" compress.tree
