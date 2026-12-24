#!/bin/sh
# Runs the test on one S-box from each affine equivalence class of optimal 4-bit S-boxes, with the
# first matrix of Example 16.3. The representatives are those of Leander and Poschmann (WAIFI 2007).
# A pair that does not pass may still be admissible. Compare the result with optimal-sboxes.txt.
set -e
[ -x check ] || rustc --edition 2021 -C opt-level=3 check.rs
for sbox in \
  012d47f68bc93ea5 012d47f68be359ac 012d47f68be3ac59 012d47f68c53aeb9 \
  012d47f68c9bae53 012d47f68cb9ae35 012d47f68cb9ae53 012d47f68ceba935 \
  012d47f68e95ab3c 012d47f68eb359ac 012d47f68eb5a93c 012d47f68eba59c3 \
  012d47f68eba93c5 012d47f68ec95ba3 012d47f68ecb395a 012d47f68ecb93a5
do
  echo $sbox $(./check pair 13 $(echo $sbox | sed 's/./&,/g; s/,$//') 4,8,9,5,7,4,4,7,f)
done
