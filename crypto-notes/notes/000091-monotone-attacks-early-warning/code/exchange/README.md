# The key exchange in Rust

This is the key exchange of [the paper](../../monotone-attacks-early-warning.pdf), with SHAKE128 for the matrix and SHAKE256 for everything else. [SPEC.md](SPEC.md) fixes the bytes. The paper's parameters are called `fixed-128`, and `fixed-toy` is a small, insecure set for tests.

The two sides are `receive` and `send` in [src/protocol.rs](src/protocol.rs). The caller supplies an authenticated channel and a source of randomness. The exchange resists eavesdroppers only, and a key pair must never be used twice.

An attempt sends 1.97 MB. It takes about 3.5 seconds of processor time for both parties together, on a busy 2.8 GHz Xeon with AVX-512. About one attempt in nine fails, and the parties then start again.

    cargo run --release -- exchange fixed-128 5       # five exchanges over a socket pair
    cargo run --release -- time fixed-128 9           # the time of each step, over nine attempts
    cargo run --release -- failures fixed-128 3000    # counts failed attempts, without the matrix
    cargo run --release -- answer fixed-128 0         # recomputes a line of KAT.txt
    cargo test --release
    python3 reference.py fixed-toy                    # checks KAT.txt with a second implementation

The crate has no dependencies, and the Python program needs NumPy. Our outputs are in [logs](logs). The count of failures uses fresh randomness, so it varies from run to run. By default the crate installs an allocator that zeroes freed memory throughout the program; `--no-default-features` turns that off.

## Timing

The security proof assumes that the eavesdropper learns nothing from running times, so the code avoids branches and memory addresses that depend on secrets. The sender's rejection sampling is padded to a fixed length, which an attempt exceeds with probability below 2<sup>−128</sup>.

A compiler can undo this. [tools/trace.sh](tools/trace.sh) instruments the compiled code and records its branches and addresses. It needs x86-64 Linux and gcc, and its first lines say how to run it. With one compiler (rustc 1.99 nightly, AVX-512), three full-size attempts with the same matrix and different secrets gave identical traces, although one of them failed to agree on a key. The hashes in [logs/traces.txt](logs/traces.txt) belong to that compiler, which rustup calls `nightly-2026-08-15`, and another compiler gives others.
