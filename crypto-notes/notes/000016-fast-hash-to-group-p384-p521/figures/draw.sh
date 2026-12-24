#!/bin/sh
# Draws every figure; with --check, fails if a stored figure differs from what its script draws.
set -e
cd "$(dirname "$0")/src"
for f in *.py; do [ $f = draw.py ] || python3 -B $f "$@"; done
