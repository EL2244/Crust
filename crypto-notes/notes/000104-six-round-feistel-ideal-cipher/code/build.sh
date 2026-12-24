#!/bin/sh
# Builds bin/long (words of 512 bits) and bin/short (words of at most 64 bits).
cd "$(dirname "$0")" && mkdir -p bin || exit 1
for s in long short; do
  rustc --edition 2021 -C opt-level=2 --cfg "size=\"$s\"" -o bin/$s src/main.rs || exit 1
done
