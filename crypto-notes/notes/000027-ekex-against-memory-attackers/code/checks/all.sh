#!/bin/sh
# Runs every check and compares its output with the one stored in out/.
cd "$(dirname "$0")" || exit; B=$(mktemp -d) || exit; status=0
rustc --edition 2021 -O -o "$B/recursions" recursions.rs || exit
python3 strategy.py > "$B/strategy.out" || status=1
python3 check.py sets/eKEX-402.txt "$B/recursions" > "$B/check.out" || status=1
sh controls.sh "$B" > "$B/controls.out" || status=1
for x in strategy check controls; do diff out/$x.out "$B/$x.out" && echo "$x: same" || status=1; done
rm -r "$B"; exit $status
