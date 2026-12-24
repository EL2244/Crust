#!/bin/sh
# Builds the program, checks the two pairs of Example 16.3 and reproduces Table 1 (about five minutes).
# Needs Rust 1.84 or later. Compare the result with output.txt.
set -e
cd "$(dirname "$0")"
rustc --edition 2021 -C opt-level=3 check.rs
./check pair 13 1,8,6,5,f,7,a,3,4,c,2,d,b,e,9,0 4,8,9,5,7,4,4,7,f
./check pair 13 0,1,9,e,d,b,7,6,f,2,c,5,a,4,3,8 1,2,a,a,1,2,2,a,1
for a in 3 4; do
  for modulus in 13 25; do ./check sample $modulus $a 1000 $a; done
  for modulus in 43 83 11d; do ./check sample $modulus $a 100 $a; done
done
