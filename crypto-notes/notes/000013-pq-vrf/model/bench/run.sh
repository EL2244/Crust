#!/bin/bash
# run.sh DIR NAME...: one pass, appended to DIR/NAME-COMPILER.jsonl. With DIR = raw, report.py then rewrites the table.
set -e; cd "$(dirname "$0")"; D=$1; shift; mkdir -p "$D"
for n in "$@"; do
  if [ "$n" = pq ]; then python3 pq.py >> "$D/pq-lib.jsonl"; continue; fi
  for cc in gcc clang; do "../build/$n-$cc" >> "$D/$n-$cc.jsonl"; done
done
