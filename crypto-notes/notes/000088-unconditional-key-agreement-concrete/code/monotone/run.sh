#!/bin/sh
# Runs both checks. The output should be expected-kernels.txt followed by expected-rules.txt.
set -e
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
${CC:-cc} ${CFLAGS:--O3 -march=native} -o "$build/recursion" recursion.c
python3 -B check_kernels.py
python3 -B check_rules.py "$build/recursion" "$@"
