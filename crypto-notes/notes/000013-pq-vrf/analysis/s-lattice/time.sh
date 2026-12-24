#!/bin/bash
# Times the design's C program with AVX-512 and with AVX2 only.
set -e -o pipefail
run() { clang -O3 $1 -fno-strict-aliasing -Ibuild ../../designs/d-lattice/driver.c -o build/driver -lcrypto -lgmp -lm; build/driver time $2; }
echo "The design's C program, with AVX-512"; run "-march=cascadelake -mprefer-vector-width=512" 500
echo "The same source, with AVX2 only"; run -march=haswell 300
