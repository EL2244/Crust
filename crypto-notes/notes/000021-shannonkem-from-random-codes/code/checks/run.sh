#!/bin/sh
# Runs every check. It stops at the first one that fails.
set -e
cd "$(dirname "$0")"
for name in reduction specification implementation failures circuits circuits/second search classical \
  classical/second planting chain chain/second lookup forward longer rewind many; do
  output=$(python3 -B $name.py) || { echo "$output"; echo "FAILED $name.py"; exit 1; }
  echo "ok $name.py"
done
