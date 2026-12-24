#!/bin/sh
# miri.sh: runs under Miri the tests that call unsafe code directly. These are the vector backends of four crates; Miri does not run the assembly of mxcsr.rs.
# Miri refuses a call of instructions that the processor lacks, so the last runs test the choice of a backend at run time.
set -e
all=+aes,+pclmulqdq,+avx2,+bmi2,+avx512f,+avx512vnni
while read -r features design tests; do
    export RUSTFLAGS=-Ctarget-feature=$features
    (cd "designs/$design/rust" && cargo miri test --locked --lib --target x86_64-unknown-linux-gnu -- --skip a_drop_ $tests)
done << END
$all d-hash sha256::x86:: each_lane
$all d-ring backend:: primitives::
$all d-symmetric primitives:: ciphers
$all d-sys-transparency arch:: field::gf128::
+avx512f d-ring backend::
+sse2 d-hash sha256::x86::
+sse2 d-ring backend::
END
