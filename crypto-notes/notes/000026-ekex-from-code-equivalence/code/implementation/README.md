# An implementation of eKEX

A Rust crate with no dependencies that plays one party of eKEX over any pair of byte streams. It uses SHAKE256 as the random oracle, and AVX-512 where the processor has it. [SPEC.md](SPEC.md) fixes every byte that it sends.

## Running it

It needs Linux and Rust 1.89 or later. This plays a whole session on toy codes, which offer no security, and compares the two keys:

    cargo build --release
    mkfifo pipe
    E=target/release/ekex; P="params/test/toy5.txt --test-parameters"
    $E I $P --keys i.key < pipe | $E R $P --keys r.key > pipe
    cmp i.key r.key && rm i.key r.key

With `P=params/eKEX-321.txt` it is the real thing: 320 GB through the pipe, an hour or two of one core with AVX-512 VNNI and about 1 GB of memory for each party. Each party writes two 256-bit keys, one for each direction, or prints "no key" and exits with status 1. The key file must not exist yet, and the program finds that out only at the end of the session. A party gives up if the other is silent for ten minutes plus an allowance for computation, which grows with the size of the codes (`Timing` in `src/session.rs`). Messages are delayed to scheduled times unless `--unpaced` is given. The library call is `exchange`. Authenticating the channel is left to the caller.

[session.out](session.out) has the reports of a full session played with these commands.

## Testing it

    cargo test --release                  # about a minute of processor time
    cargo test --release -- --ignored     # four runs at full size, a few minutes

Equal keys are a weak test of this protocol: many mistakes that would give the bit away leave the keys equal. So the tests also check that the values in a run have the same distribution for both bits (`src/tests/values.rs`), and that Bob's messages do not change when the part of his frame that must stay secret does (`src/tests/frames.rs`).

[tools/second.c](tools/second.c) is a second, slower implementation, written from the specification and independently of the crate. It checks every commitment against its opening, and reproduces every test vector except that of the four full-size runs, on which it has not been run:

    gcc -O3 -march=native -o second tools/second.c
    ./second params/test/short-codes.txt 0     # prints a line of src/tests/KAT.txt

`sh tools/compare.sh` runs it on all of these vectors and compares each line with `KAT.txt`. That takes about a minute and 500 MB of memory, and its output is [tools/compare.out](tools/compare.out).

Except for `toy5` and `toy6`, the test parameters allow a key to be made from fewer than 80 runs, and the binary accepts them only when built with `--features testing`.

| Test parameters | What they cover |
|-|-|
| `toy1` to `toy7` | A few rounds on short codes, with up to 632 runs, and repeated batches |
| `short-codes` | All 121 rounds on short codes |
| `middle-rounds` | The four rounds around rate 1/2, at full length |
| `four-runs` | Four whole runs of eKEX |

## Timing

The code is written so that no branch or memory address depends on a secret. Both values of a bit run the same operations, masks are applied by sorting networks, and the search that corrects errors always runs to the end. Nothing here checks that the compiler preserves this, and power and frequency effects are not addressed.

## Where things are

| Path | Content |
|-|-|
| `src/session.rs` | Batches, key derivation, the channel |
| `src/scheme/run.rs` | The values of one run, and the samples |
| `src/scheme/pack.rs` | Alice's commitments, Bob's replies and the two cosets |
| `src/scheme/chart.rs`, `code.rs` | Encoding of self-orthogonal codes, elimination, frames |
| `src/scheme/coins.rs` | Samplers |
| `src/sys` | All unsafe code: matrix kernels and system randomness |
