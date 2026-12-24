# A test program for eKEX-402

A Rust crate with no dependencies that plays one party of eKEX-402 over a pair of byte streams that buffer at least a kilobyte. It uses SHAKE256 as the random oracle, and AVX-512 where the processor has it. It is made for measuring and testing the protocol, and its timing depends on secrets. The last section of Part II of the [paper](../../ekex-against-memory-attackers.pdf) lists how it differs from the implementation in the theorem.

## Running it

It needs Linux and Rust 1.89 or later. This plays a whole session on toy codes, which offer no security, and compares the two keys:

    cargo build --release
    mkfifo pipe
    E=target/release/ekex-402; P=params/toy.txt
    $E alice $P --key a.key < pipe | $E bob $P --key b.key > pipe
    test -s a.key && cmp a.key b.key && rm a.key b.key

With `P=../checks/sets/eKEX-402.txt` it is the real thing: 401 GB through the pipe, about 5 GB of memory for each party, and two to four hours on two or three cores with AVX-512 VNNI, or about a day without it. Each party writes a 512-bit key, or prints "no key" and exits with status 1. The library call is `exchange`. Authenticating the channel is left to the caller.

[session.out](session.out) has the reports of a full session played with these commands. `cargo test` checks the program against the test vectors in `src/tests/KAT.txt`.

## Testing it

    cargo test --release                  # short codes, a few minutes of processor time
    cargo test --release -- --ignored     # two runs at full length and 50 decodings, about ten minutes

Equal keys do not show that the bits were hidden. So `src/tests/openings.rs` follows the opening of each run through all its messages and checks the dialogues against it, `mod.rs` lets an eavesdropper try simple statistics on the dialogues, and `frames.rs` checks that Bob's messages do not change when the secret part of his frame does.

    cargo test --release --lib -q -- --nocapture --test-threads=1 dialogues faults | grep -v finished

This prints the number of misfits that each injected fault causes and the eavesdropper's scores. [tests.out](tests.out) has the output.

| Test parameters | What they cover |
|-|-|
| `toy` | Twelve rounds on short codes, with repeated batches |
| `short-codes` | All 79 rounds on short codes |
| `all-runs` | All 400 runs, with the rounds of `toy` |
| `two-runs` | Two whole runs of eKEX-402 |

## Where things are

The encoding of codes and the samplers are those of [the program for eKEX](../../../000026-ekex-from-code-equivalence/code/implementation/README.md), whose SPEC.md describes them and explains the letters in the source.

| Path | Content |
|-|-|
| `src/session.rs` | Batches, key derivation, the channel |
| `src/scheme/dialogue.rs` | The dialogues, following the strategy in `../checks/sets/strategy.txt` |
| `src/scheme/run.rs`, `decode.rs` | The values of one run, Bob's samples and Alice's decoding |
| `src/scheme/pack.rs` | Alice's commitments, Bob's answers and the two cosets |
| `src/scheme/chart.rs`, `code.rs` | Encoding of self-orthogonal codes, elimination, frames |
| `src/scheme/coins.rs` | Samplers |
| `src/sys` | All unsafe code: matrix kernels and system randomness |
