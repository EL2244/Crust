#!/bin/bash
# release.sh: runs the tests of each crate in a release build. A crate with the feature portable is also tested in that form,
# which is the one translated, and vrf-primitives also with all instructions of this processor.
set -euo pipefail
cd "$(dirname "$0")/../../.."
tests() { (cd "$1" && cargo test --locked --release --quiet "${@:2}"); }
for crate in code/primitives/ designs/*/rust/; do
  tests "$crate"
  if grep -q '^portable = ' "$crate/Cargo.toml"; then RUSTFLAGS= tests "$crate" --features portable; fi
done
RUSTFLAGS="-C target-cpu=native" tests code/primitives
