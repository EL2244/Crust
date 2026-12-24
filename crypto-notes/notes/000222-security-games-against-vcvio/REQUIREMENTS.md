# Requirements

The commands below target Ubuntu 24.04. The checks use the shared programs in [tools/](../../tools/README.md) and import Lean files from the notes named in [worlds.toml](worlds.toml), which have to be in their places.

    sudo apt install --no-install-recommends build-essential python3 git curl ca-certificates zstd elan

The scripts need Python 3.11 or later and only its standard library.

For Lean, [elan](https://github.com/leanprover/elan) downloads version 4.34.1 as given in [lean-toolchain](lean-toolchain). Lake fetches Mathlib and VCVio at the revisions in [lake-manifest.json](lake-manifest.json). VCVio v4.34.0 is compiled unchanged, with Lean 4.34.1 and its Mathlib in place of the 4.34.0 that the release names.

| Command | What it runs | What it needs |
| --- | --- | --- |
| `./check.sh quick` | the stored records | bash, git, Python |
| `./check.sh one` | the layer of standard games against VCVio, from source | also Lean and curl |
| `./check.sh full` | all proofs, the checks of what they rest on, and two other kernels | also a C compiler and, at the path in `LEAN435`, the unpacked release of Lean 4.35.0 |
| `./check.sh mutants` | changes of the games and of the translations against the proofs | as `one`, and a C compiler |
| `python3 ../../tools/lean/check.py lock --write` | the rewriting of `claims.lock` after an intended change of a statement | a finished build of all worlds |

The address and the hashes of the Lean 4.35.0 release are in [tools/lean](../../tools/lean/README.md#other-kernels). [SOUNDNESS.md](SOUNDNESS.md#running-the-checks) gives times and memory.
