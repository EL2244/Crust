# Requirements

The checks run on Linux, on x86-64 or on AArch64 with pages of 4 kB, with the folder tools/ of the repository in its place; the stage `text` also follows links into note 000002. They require Lean 4.34.1 (installed by [elan](https://github.com/leanprover/elan)), Bash 4.4, Git, Python 3.11 or later, GCC, GNU as 2.42 or later and zstd. The first commands are for Ubuntu 24.04 or Debian 13.

    sudo apt-get install build-essential git python3 zstd xz-utils qemu-user elan clang
    sudo apt-get install gcc-aarch64-linux-gnu libc6-dev-arm64-cross      # on x86-64 only
    elan toolchain install leanprover/lean4:v4.34.1

Sail and HOL Light are built from source at the commits named in the scripts. Sail needs OCaml 5.3 and dune 3.23. These commands target Debian 13 and run as root, after the first block and in a folder outside the repository.

    apt-get install --no-install-recommends ca-certificates curl bzip2 pkg-config z3 libgmp-dev zlib1g-dev \
      ocaml lem liblem-ocaml-dev liblinksem-ocaml-dev ott-tools menhir libmenhir-ocaml-dev camlp5 \
      lib{zarith,pprint,omd,yojson,base64,linenoise,sedlex,logs,fmt,csexp,pp,num,pcre2}-ocaml-dev
    curl -LO https://github.com/ocaml/dune/releases/download/3.23.1/dune-3.23.1.tbz
    echo '93b4e7157f6ba8feb61cfc5f86008efd2c59037ba78a017d92b4abf30632348f  dune-3.23.1.tbz' | sha256sum -c && tar xjf dune-3.23.1.tbz
    cd dune-3.23.1 && make release && make install PREFIX=/usr/local
    P="dune-site dune-private-libs dyn ordering stdune top-closure fs-io"
    dune build -p ${P// /,} @install; dune install --prefix /usr/local $P

The comparisons with the processor set its state through Linux's signal frames. [CrossCheckFormats](lean/Isa/X86/CrossCheckFormats.lean), a test program for note 000002's code, calls clang, gcc or rustc, and for Mach-O the linker `ld.lld` that ships with Lean.

A stage whose needs are not met is skipped, and the run ends with INCOMPLETE. Running every stage requires an x86-64 machine.

| Command or stage | What it needs |
|---|---|
| `./check.sh quick`, `one`, `full`, `mutants` | the first block; forms that the processor lacks are not compared |
| stage kernels | `LEAN435`: an unpacked [Lean 4.35.0](../../tools/lean/README.md) |
| stage tests/qemu | QEMU 10 or later: Debian 13 has 10.0, from which the records are, and [qemu.sh](../../tools/ct/qemu.sh) builds 11.1; the 8.2 of Ubuntu 24.04 serves the other stages of `check.sh` |
| stages mutants/a64, mutants/text | QEMU; x86-64 for the second |
| stage build/sail | `SAIL_PROOFS` set, x86-64 with FMA, 64 GB of memory, and the second block or [Nix](https://nixos.org/download/) |
| stage mutants/x86 | AVX-512 with IFMA, VBMI2, VNNI, GFNI and VAES (Ice Lake, Zen 4 or later) |
| stage mutants/sail | `SAIL_PROOFS` set, after build/sail |
| [other models on bytes](test/bytes/README.md) | QEMU 10 or later, on AArch64 with `gcc-x86-64-linux-gnu` and `libc6-dev-amd64-cross`; both blocks for HOL Light |
