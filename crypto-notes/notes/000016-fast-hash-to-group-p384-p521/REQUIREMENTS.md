# Requirements

The commands assume Ubuntu 24.04 (gcc 13, clang 18, binutils 2.42, Python 3.12) on x86-64 or AArch64, with notes [000002](../000002-fast-p521-p384/), [000014](../000014-standards/) and [000015](../000015-processor-model/) and [tools](../../tools/) in their places in the repository.

    sudo apt install --no-install-recommends build-essential clang libclang-rt-18-dev python3 python3-venv git curl ca-certificates zstd elan
    python3 -m venv ~/venv && . ~/venv/bin/activate && pip install sympy==1.14.0 -r ../../tools/ct/requirements.txt

[lean-toolchain](lean/lean-toolchain) names Lean 4.34.1, which elan fetches, and [lake-manifest.json](lean/lake-manifest.json) pins Mathlib; `lake exe cache get` in `lean/` fetches its compiled files. The independent kernels ship with Lean 4.35.0.

    r=lean-4.35.0-linux    # lean-4.35.0-linux_aarch64 on AArch64
    curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.35.0/$r.tar.zst | tar x --zstd
    export LEAN435=$PWD/$r

On x86-64, steptaint is built with Rust 1.100.0, which comes through [rustup](https://rustup.rs).

    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.100.0 && . ~/.cargo/env

| Folder | Needs |
|---|---|
| [code/reference](code/reference/), [vectors](vectors/), [figures](figures/) | Python and its standard library; Lean for `against_lean.py` |
| [code/c](code/c/), [bench](bench/) | gcc or clang, make and Python; clang's run-time libraries, with libFuzzer, for fuzzing. The backend `adx` needs ADX, BMI2 and AVX2, and `ifma` also AVX-512 IFMA, VBMI2 and GFNI; the tests skip a backend that the processor lacks and say so |
| [code/explore](code/explore/) | Python and SymPy |
| [lean](lean/) | Lean and Mathlib; a C preprocessor and Python to regenerate `Gen/`; `LEAN435` for the stage `kernels` |
| stages `taint` and `tests/landing` | the tools of [tools/ct](../../tools/ct/README.md), built by `make` in their folders: [valgrind](../../tools/ct/valgrind/README.md) with its build of Valgrind 3.27.1, [scan](../../tools/ct/scan/README.md), [landing](../../tools/ct/landing/README.md) and, on x86-64, [steptaint](../../tools/ct/steptaint/README.md) (cargo); on AArch64 the test of landing pads runs QEMU 11.1, built by [qemu.sh](../../tools/ct/qemu.sh) with the packages that it names |
| stage `timing` | NumPy, SciPy and `make` in tools/ct |
