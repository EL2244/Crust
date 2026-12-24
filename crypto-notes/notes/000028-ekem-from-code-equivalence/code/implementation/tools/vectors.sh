#!/bin/sh
# usage: tools/vectors.sh SECOND > src/tests/vectors.txt, where SECOND is tools/second.rs compiled.
#
# A line "set" starts with p, n, w, kappa, the seed, the set byte and SLACK. Then comes "stop" if a call aborts. Otherwise there are the
# lengths, eight bytes each of the identifier and of SHAKE256 of the secret key and of the ciphertext, eight bytes of the encapsulated
# ("key") and the decapsulated key ("read"), and for each of the 15 systems whether it gives the message (K), another candidate (o) or
# none (-). A line "xor" flips one bit of the preceding ciphertext. Aborts and failures are expected at these sizes.
for a in "37 64 9 6 1 252 12" "37 36 7 3 1 252 24" "37 628 100 99 1 252 6" "29 50 8 6 1 252 6" "13 50 8 6 1 252 6" "17 52 8 6 1 252 6" "5 700 100 60 1 252 6" "5 716 100 60 2 252 6" "5 1300 170 30 3 252 2"; do $1 $a; done
for s in $(seq 1 40); do $1 5 36 5 3 $s 252 3; $1 5 50 7 3 $s 252 3; done
for s in $(seq 1 30); do $1 5 22 3 3 $s 252 2; SLACK=0 $1 37 36 7 3 $s 252; done
for s in $(seq 1 12); do $1 37 400 54 27 $s 252 1; done
$1 13 2400 310 60 1 252 2
# Ciphertexts for which only one of the 15 systems gives K: the first seed for each such system.
for s in $(seq 41 2400); do $1 5 36 5 3 $s 252; done | awk '{x = $NF; if (gsub(/K/, "", x) == 1 && !seen[index($NF, "K")]++) print}'
