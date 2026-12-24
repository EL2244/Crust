#!/bin/bash
# table-vrf-run.sh: plays the vectors of the crate table-vrf (designs/d-hash/rust/tests/data) on its translation and on the model.
# The program is TableVrfRun.lean, made by test/recompile/build.sh of note 000001, whose README.md names the trusted parts. Those
# that the program uses must be the ones in table-vrf-trusted.txt. The translation makes all 7 keys, outputs, proofs and tickets,
# verifies all of them and finds all gaps. The model makes all 7 keys, verifies all openings and a fifth of the tickets, evaluates
# all openings, finds all gaps, proves one slot of each tree and claims the early wins of two lotteries. Then come the controls,
# which change an input or a line of the translation, and each must end as named. JOBS sets the count of jobs.
# It takes two hours of processor time, and half an hour on ten jobs. Exit 0 is a pass.
set -uo pipefail
. "$(dirname "$0")/common.sh"
data=$note/designs/d-hash/rust/tests/data
play() { # play PROGRAM END WHO FILE KEY STRIDE [CONTROL]: the line that the run prints must begin with END
  local out
  out=$("$work/$1/run" "$3" "$data/$4.txt" "${@:5}" 2> /dev/null < /dev/null)
  [[ $out =~ ^$2\  ]] && echo -n "as named, " || echo -n "WRONG, "
  echo "$1 ${*:3}: $out"
}
plant() { # plant NAME MODULE OLD NEW END WHO FILE KEY STRIDE [CONTROL]
  JOBS=2 program TableVrfRun "$1" "VrfRust.$2" "$3" "$4" || { echo "WRONG, $1: not built"; return; }
  play "$1" "${@:5}"
}
later() { # later COMMAND: runs it when a job is free
  while [ "$(jobs -r | grep -c '')" -ge "${JOBS:-$(nproc)}" ]; do wait -n; done
  count=$((count + 1))
  "$@" > "$work/out-$(printf %03d $count)" &
}
count=0
program TableVrfRun plain || { echo fail; exit 1; }
(cd "$work/plain" && grep '' trusted.txt opaque.txt twins.txt stubs.txt) | diff - "$here/table-vrf-trusted.txt" || { echo fail; exit 1; }

# Each line has the counts of values that agree, are refused and differ, and then the arguments.
while read -r agree refused differ run; do later play plain "agree $agree refused $refused differ $differ" $run; done <<END
2 0 0 model-owner trees 0 37
75 0 0 owner trees 0 1
2 0 0 model-owner trees 1 37
2 0 0 model-owner trees 2 37
306 0 0 owner lotteries 2 1
310 0 0 owner lotteries 3 1
152 0 0 verifier lotteries 2 1
154 0 0 verifier lotteries 3 1
75 0 0 owner trees 1 1
73 0 0 owner trees 2 1
304 0 0 owner lotteries 0 1
282 0 0 owner lotteries 1 1
151 0 0 verifier lotteries 0 1
140 0 0 verifier lotteries 1 1
37 0 0 verifier trees 0 1
37 0 0 verifier trees 1 1
36 0 0 verifier trees 2 1
286 0 0 owner gaps 0 1
286 0 0 verifier gaps 0 1
74 0 0 model trees 0 1
74 0 0 model trees 1 1
72 0 0 model trees 2 1
33 0 0 model lotteries 0 5
30 0 0 model lotteries 1 5
32 0 0 model lotteries 2 5
32 0 0 model lotteries 3 5
572 0 0 model gaps 0 1
0 0 286 owner gaps 0 1 gap
0 0 286 verifier gaps 0 1 gap
0 0 572 model gaps 0 1 gap
0 0 9 owner trees 1 10 seed
1 0 8 owner trees 2 10 slot
0 62 [12] owner lotteries 0 5 seed
$(for key in 0 1 2; do
  n=$((37 - key / 2))
  for c in key slot proof short; do echo "0 $n 0 verifier trees $key 1 $c"; done
  for c in message output; do echo "0 0 $n verifier trees $key 1 $c"; done
  echo "4 4 0 model trees $key 10 proof"
  echo "0 4 4 model trees $key 10 slot"
done
for key in 0 1 2 3; do
  n=$((key == 1 ? 14 : 16)) m=$((key < 2))
  # At half of the cap, the outputs below 2^255 win.
  low() { awk -v key=$key -v stride=$1 '$1 == "lottery" { k++ } $1 == "win" && k == key + 1 && i++ % stride == 0 && $3 ~ /^x[0-7]/' "$data/lotteries.txt" | grep -c ''; }
  for c in key account slot proof short beacon missing; do echo "0 $n 0 verifier lotteries $key 10 $c"; done
  echo "0 0 $n verifier lotteries $key 10 output"
  echo "$(low 10) $((n - $(low 10))) 0 verifier lotteries $key 10 half"
  for c in account slot beacon; do echo "1 $((4 + m)) 0 model lotteries $key 40 $c"; done
  w=$(($(low 40) + m * $(low 999)))
  echo "$((1 + w)) $((4 + m - w)) 0 model lotteries $key 40 half"
done)
END

later plant sigma TableVrfHash.Funs 'rotate_right x 7#u32' 'rotate_right x 8#u32' "agree 0 refused 37 differ 0" verifier trees 0 1
later plant climb TableVrf.Funs.Merkle 'index % 2#u32' 'index % 3#u32' "agree 0 refused 37 differ 0" verifier trees 0 1
later plant root TableVrf.Funs.Table 'PartialEqU32) n self.root' 'PartialEqU32) n n' "agree [1-9][0-9]* refused 0" verifier trees 0 1 proof
later plant sibling TableVrf.Funs.Merkle '«at» ^^^ 1#usize' '«at» ^^^ 0#usize' "agree 5 refused 0 differ 4" owner trees 2 10
later plant cache TableVrf.Funs.Chains 'self.cached.chain != position.chain' 'self.cached.chain != self.cached.chain' \
  "agree 3 refused 0 differ 6" owner trees 1 10
later plant borrow TableVrf.Funs.LotteryFraction 'first || second' 'first' "agree [0-9]+ refused 0 differ [1-9][0-9]*" owner gaps 0 1
later plant shortfall TableVrf.Funs.LotteryGap ':= 64#u64' ':= 0#u64' "agree [0-9]+ refused 0 differ [1-9][0-9]*" verifier gaps 0 1
later plant epoch TableVrf.Funs.LotterySchedule 'landing < epoch_end' 'landing ≤ epoch_end' "agree [0-9] refused [1-9][0-9]*" verifier lotteries 3 10
later plant admits TableVrf.Funs.LotteryTerms 'i < self.numerator' 'i < self.denominator' "agree 16 refused 0 differ 0" verifier lotteries 0 10 half
wait
cat "$work"/out-*
if [ "$(cat "$work"/out-* | grep -c '^as named, ')" = $count ] && [ $count = 118 ]; then echo pass; else echo fail; exit 1; fi
