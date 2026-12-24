#!/bin/sh
# Runs every check and compares its output with the one stored in out/.
cd "$(dirname "$0")" || exit; B=$(mktemp -d) || exit; status=0
for x in recursions field; do rustc --edition 2021 -O -o "$B/$x" $x.rs || exit; done
python3 check.py sets/eKEX-321.txt "$B/recursions" > "$B/check.out" || status=1
"$B/field" > "$B/field.out" || status=1
sh controls.sh "$B" > "$B/controls.out" || status=1
for x in check field controls; do diff out/$x.out "$B/$x.out" && echo "$x: same" || status=1; done
rm -r "$B"; exit $status
