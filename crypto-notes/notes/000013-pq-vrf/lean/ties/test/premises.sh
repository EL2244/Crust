#!/bin/bash
# premises.sh: prints the premises on calls under all listed theorems, by test/Premises.lean of note 000001, which here reads
# VrfRust as it reads Rust. premises.txt holds the output.
set -euo pipefail
. "$(dirname "$0")/common.sh"
sed -E 's/([a-z]+|\(moduleOf env [a-z]+\))\.getRoot == `Rust/[`Rust, `VrfRust].contains \1.getRoot/' "$first/test/Premises.lean" > "$work/Premises.lean"
cd "$here/.."
export LC_ALL=C
for tie in VrfRefine/*/; do
  find "$tie" -name TOPS.txt -exec cat {} + | grep -v '^#' | grep . > "$work/tops" || continue
  echo "# $(basename "$tie")"
  lean --run "$work/Premises.lean" "$(cut -d' ' -f2 "$work/tops" | sort -u | paste -sd,)" $(cut -d' ' -f1 "$work/tops" | sort) | grep -v '^ASSUMED ' | sort
done
