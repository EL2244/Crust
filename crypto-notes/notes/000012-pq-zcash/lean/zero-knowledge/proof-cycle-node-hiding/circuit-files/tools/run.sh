#!/bin/sh
# run.sh DIR: lays out the circuits in the new folder DIR, writes plans and steps, and writes the three outputs.
# It needs what the prototype and Lean need, about 2 GB of disk and 10 GB of memory.
set -e
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
here=$(cd "$(dirname "$0")" && pwd); lean=$here/../../../..; code=$lean/../code; test=$code/zero-knowledge/proof-cycle-node-hiding/prototype
tools=zero-knowledge/proof-cycle-node-hiding/circuit-files/tools
sh "$code/shared/recursive-proof/circuits.sh" seeded "$1" > /dev/null; dir=$(cd "$1" && pwd)
python3 "$here/plan.py" "$dir" > /dev/null
cargo build -q --release --manifest-path "$test/Cargo.toml"
"${CARGO_TARGET_DIR:-$test/target}/release/hiding-tests" steps "$dir" "$dir/planted"
run() { python3 "$lean/build.py" --exe $tools/$1.lean "$2" | grep -E '^(registry|id |  )' > "$here/$3.out"; }
run RunCheck "$dir" RunCheck
run RunInputs "$dir" RunInputs
run RunInputs "$dir/planted" RunInputs-planted
