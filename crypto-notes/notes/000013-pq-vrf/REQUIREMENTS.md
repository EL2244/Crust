# Requirements

The programs run on x86-64 Linux with bash and the GNU tools. The commands below are for Ubuntu 24.04 (gcc 13, clang 18, Python 3.12, GMP 6.3, OpenSSL 3.0, OpenJDK 21, CaDiCaL 1.7.4), and are run from this folder.

    sudo apt install --no-install-recommends build-essential clang libclang-rt-18-dev libgmp-dev libssl-dev cadical \
        python3 python3-venv openjdk-21-jdk-headless fonts-inter git curl zstd ca-certificates elan libc6-dbg
    python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt

Rust 1.99.1 comes through [rustup](https://rustup.rs), which fetches the version that [the toolchain file](rust-toolchain.toml) names when cargo first runs.

    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none && . ~/.cargo/env

The [mutants](code/README.md#tests), the fuzz targets and Miri need three more tools.

    cargo install --locked cargo-mutants@27.1.0 cargo-fuzz@0.13.2
    rustup toolchain install nightly-2026-11-14 --profile minimal -c miri -c rust-src

The [taint runs](code/taint/README.md) need Valgrind 3.27.1 as [tools/ct/valgrind](../../tools/ct/valgrind/README.md) builds it, first on the path, and its build with `PLAIN=1` on the path as `valgrind-plain`, a link to that build's bin/valgrind.

Lean 4.34.1 comes through elan, as [lean-toolchain](lean/lean-toolchain) names it, and Mathlib at the commit in [lake-manifest.json](lean/lake-manifest.json). The proofs import those of notes 000001, 000006 and 000014, and three controls of the checks import note 000010. These notes sit alongside this one, and the checks use [tools](../../tools/README.md). The stored runs of the [lattice estimator](https://github.com/malb/lattice-estimator) (commit 53da5982) are made again by model/estimator_runs.py under SageMath, which the checks do not need. The ties to Rust also need Aeneas's library, and Charon and Aeneas to translate the crates again, as [note 000001 builds them](../000001-threshold-ml-dsa/code/tools/README.md).

    (cd lean && lake exe cache get) && bash ../../tools/aeneas/get.sh

Two kernels other than Lean's, con-leche and nanoda, check the proofs again. They ship with the release of [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), whose Lean itself is not run. `LEAN435` names the unpacked folder. [tools/lean](../../tools/lean/README.md#other-kernels) holds the hash of the archive.

    curl -L https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst | tar --zstd -x -C /tmp
    export LEAN435=/tmp/lean-4.35.0-linux

## Running the programs

The folders model/ and figures/, and those in designs/ and analysis/, each have a file runs.toml, which lists every command with the output that it gives and its running time. [run.py](run.py) runs the commands in a copy of the note and compares what they give with the stored files.

    python3 run.py designs/d-lattice        # one folder
    python3 run.py designs/d-lattice:calc   # the commands that contain a word
    python3 run.py --list                   # all commands, with their times
    python3 run.py --write figures          # stores new outputs, here the figure

Sizes, counts and security levels must agree exactly, but for a few commands whose entry in runs.toml names lines that noise decides. Times must agree within a factor of ten, since the stored ones were measured on one core of [our test machine](model/timings.md) or of a similar Xeon, and those of the builds with AVX-512 IFMA on a newer one. The stored outputs were made with NumPy held to its AVX2 code, and floating-point searches may end otherwise on another processor.

Many C programs need AVX-512, and some need AES-NI, BMI2, carry-less multiplication, or AVX-512's IFMA. The taint runs of the crates need the instructions of Cascade Lake. A command is reported as not run on a processor that lacks what it needs, and check.sh then ends with INCOMPLETE.

Some programs reach further into these packages. One program in analysis/ intercepts `EVP_DigestFinalXOF` with the linker's `--wrap`. The fuzz targets link libFuzzer. The scans of object code read the listings of GNU binutils and clang's LLVM IR, and the list of public items reads rustdoc's JSON.

[code/bench.sh](code/bench.sh) times the crates beside their C prototypes and writes each rust/bench.out, in under 80 minutes.

## Times of the checks

The times of `full` and `mutants` are rough estimates.

| Check | What it runs | Time |
|-|-|-|
| `./check.sh quick` | short programs of the designs, the models and the figure; one crate | 3 minutes on 8 cores |
| `./check.sh one` | the lattice VRF's programs and crate; the shared games in Lean | 70 minutes for the programs; 3 to 7 core-hours for the build in Lean, most of it note 000001, with up to 7 GB a process and about 20 GB in all on 12 to 24 cores, and 5 core-hours for its audit, replay and the two other kernels |
| `./check.sh full` | all programs, crates, taint runs and proofs | about 75 core-hours, as set out below |
| `./check.sh mutants` | small wrong changes to the proofs and the crates, which must be refused | about 15 core-hours for the proofs, once they are built; about 80 for the crates against their tests, and 5 against the ties |
| `./check.sh timing` | the timing test of the lattice VRF's prover in C, which needs a quiet core and is reported as not run if it misses a planted delay | 16 minutes |

The time of `./check.sh full` divides as follows. Its [Lean checks](lean/README.md#how-to-check) use up to 25 GB per process and 64 GB for ten jobs.

| Part | Time |
|-|-|
| programs | 4 core-hours, of which 2 in analysis/; at most 20 minutes for one |
| crates | 10 minutes |
| crates under the sanitizer and Miri | 5 core-hours |
| taint runs of the crates | 6 core-hours; at most an hour for one |
| build in Lean | 13 core-hours |
| audit, replay, index and controls | 5 core-hours |
| the two other kernels | 21 core-hours |
| Lean's models on test vectors | 12 core-hours |
| translated crates on test vectors | 8 core-hours |

Fuzzing needs 11 core-hours more with `--record`, which stores the results in results/. The stored records come from several machines. The build, replay, kernels and mutants resume from what has passed, so their records show the time of the last pass only.
