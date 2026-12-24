# Requirements

The definitions require nothing beyond Lean, version 4.34.1 ([lean-toolchain](lean/lean-toolchain), installed by [elan](https://github.com/leanprover/elan)) or 4.33.1. The checks run on Linux, on x86-64 or AArch64, with the repository's [tools](../../tools/) in place. The commands are for Ubuntu 24.04 and are run from this folder.

    sudo apt-get install --no-install-recommends elan python3 python3-venv openssl rsync git curl ca-certificates zstd
    python3 -m venv venv && . venv/bin/activate && pip install -r tools/requirements.txt
    (cd theorems && lake exe cache get)    # Mathlib, at the commit in lake-manifest.json; check.sh does this if needed

con-leche and nanoda, the two other kernels that `full` uses, ship with Lean 4.35.0, whose digests are in [tools/lean](../../tools/lean/README.md#other-kernels).

    r=lean-4.35.0-linux    # lean-4.35.0-linux_aarch64 on AArch64
    curl -fsSLO https://github.com/leanprover/lean4/releases/download/v4.35.0/$r.tar.zst
    grep -qF "$r.tar.zst | \`$(sha256sum < $r.tar.zst | cut -c1-64)" ../../tools/lean/README.md && tar xf $r.tar.zst
    export LEAN435=$PWD/$r

The complete files of vectors come from ACVP-Server, Wycheproof, cryptography_vectors and the other sources in [fetch-vectors.py](tools/fetch-vectors.py), at pinned versions. Fetching takes about a quarter of an hour and 16 GB for the sources, and the files take 1.1 GB.

    python3 tools/fetch-vectors.py ~/vectors && export VECTORS=~/vectors

| Command | What it needs |
|---|---|
| `lake build` in `lean/` | Lean |
| `./check.sh quick`, `tools/table.py` | also Python 3.11 or later with the [two packages](tools/requirements.txt), and OpenSSL 3.0 or later |
| `./check.sh one`, `./check.sh mutants` | also Mathlib and rsync |
| `./check.sh full` | also `LEAN435`, Lean 4.33.1, `VECTORS` and, for [references](references/README.md), the network and [tools/aeneas](../../tools/aeneas/) |
| `tools/acvp.sh` | the folder `sources` under `VECTORS`, and what `quick` needs |
| `references/mutants.sh` | a finished `check.sh` in that folder of references |
| `references/run/run.sh` | Cryptol, or F\* with OCaml, at [the versions listed](references/README.md#specifications-in-other-languages) |

`JOBS` bounds how many files are built concurrently, by default 4 at around 1.5 GB apiece. `HEAVY` bounds those that evaluate vectors in the kernel, by default 1 at up to 8 GB apiece. Single vectors for scrypt, Argon2 and OPAQUE need about 3 GB. On all documents, `quick` finishes in about half an hour on 4 cores. `full` uses around 32 processor-hours without references; the two other kernels add roughly 70 minutes on 12 cores. The library's stages peak at about 35 GB in [the record](results/check-full.txt). The stage `build/verified-garbage` needs more than 57 GB unless it is run apart with six threads of nanoda (`ONLY=build/verified-garbage NANODA=6 ./check.sh full`, or as in [references](references/README.md#how-to-check)); the other stages keep nanoda's one thread.

Some random tests also compare with Perl's Digest::SHA, the Python packages cypari 2.5.7, ecdsa 0.19.2 and aioquic 1.7.2, Bouncy Castle 1.87 (`BCPROV` names its bcprov jar, which needs a JDK), and a Python whose `ssl` module has OpenSSL 3.5 for RFC 10024, if these are installed. Because the vectors include their stored outputs, the checks run without them. The programs under `vectors/DOC/` that made such outputs need Go, Rust, Node, Zig, a JDK or a C++ compiler, with the library versions given in the README of each folder.
