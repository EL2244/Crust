# Taint runs

A taint run marks secrets, follows the marks through a program, and reports each branch and address that depends on them. [The page on the code](../README.md#tests) lists the results.

## The crates

All five design crates are checked in one way, by the tools of [tools/ct](../../../../tools/ct/README.md). From the note's folder,

    python3 code/taint/run.py d-lattice

builds a copy of the crate in the release profile and runs the two tools below on it. Each crate has two files for this. The adapter tools/taint.rs lists the calls, with their secret inputs and the planted leaks, while tools/taint.toml lists the builds, the values that the copy releases as public, and the places that may be reported. [run.py](run.py) fails on any other report and on a planted leak that is missed. [mark.rs](mark.rs) holds the parts that the adapters share.

- [Valgrind](../../../../tools/ct/valgrind/README.md), as built in that folder, runs machine code without AVX-512. It reports branches, conditional moves from memory, addresses, divisions and floating-point operations, on two or more values of the secrets. `./check.sh full` starts with the folder's self-test, which fails on the plain build and on an unmodified Valgrind.
- [steptaint](../../../../tools/ct/steptaint/README.md) covers AVX-512, because it steps through machine code on the processor itself. It also reports vector products of secrets outside [`set_flags!`](../primitives/README.md). Being slow, it runs only the calls that a crate's page names.

## The C prototypes

The [lattice VRF's C](../../designs/d-lattice/memcheck.c) has an adapter for the same Valgrind. The prototypes of the [tables and lottery](../../designs/d-hash/c/README.md) and the [Ascon ring VRF](../../designs/d-ring/c/README.md) are complete programs that run under the plain build of Valgrind from the same folder, a build that reports neither divisions nor floating point. They share [c.sh](c.sh), which runs a checker and its controls, and [marks.h](marks.h). For the ring VRF, [avx512.h](avx512.h) writes each AVX-512 intrinsic as two AVX2 halves so that Valgrind can run the code, and the run checks that this build gives the same bytes.

On AVX-512 the three prototypes run under MemorySanitizer, which operates on LLVM intermediate code. It does not trace a secret through a carry, and after a comparison, a product or a shift it may keep the mark on low bits alone. A build that only it covers is therefore tested only up to the first such step after each mark. Where the source is the same, Valgrind's run on other instructions is evidence for the rest. The stored outputs list the planted branches that each checker reports or misses.

## What the runs miss

A run misses code that it never reaches. A released value is taken as public on the word of the design. Multiplications, conditional moves between registers and the instructions for AES and carry-less products are taken to run in constant time. What the processor does by speculation with secrets in memory is not seen. The pages of the two tools list their further blind spots.
