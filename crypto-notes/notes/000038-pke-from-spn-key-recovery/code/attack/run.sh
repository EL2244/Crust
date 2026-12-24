#!/bin/sh
# Builds both programs and repeats the experiments of Section 6. Compare the result with output.txt.
set -e
cd "$(dirname "$0")"
for program in recover bias; do rustc --edition 2021 -C opt-level=3 -C target-cpu=native $program.rs; done
for seed in 1 2 3; do ./recover 729 12 $seed; done
./bias 243 6 10000 1
