# Tests for leaks

The note's C runs under the tests of [tools/ct](../../../../../tools/ct/README.md), with every input byte secret; the timing test there follows dudect, and the test under Valgrind the idea of ctgrind. [adapter.c](adapter.c) offers the public function, every map behind the [guard](../guard.c) and the symbol routines. The guard sets the processor's modes and clears registers and stack. [run.sh](run.sh) builds each backend that the processor runs with gcc and with clang and runs one test. The builds take the Makefile's default order of instructions for the IFMA squarings; the order for Ice Lake, which the [timings](../../../bench/RESULTS.md) use on that core, is not under these tests.

| `run.sh` | Finds | Record |
|---|---|---|
| `taint` | secret branches, addresses, divisions and floating point; on x86-64 also memory masks, conditional moves from memory, other instructions of variable time, vector products outside the MXCSR guard and loads against the rules below | [x86-64](../../../results/taint-x86_64.txt), [AArch64](../../../results/taint-aarch64.txt) |
| `scan` | secrets left in registers, stack or other memory | [x86-64](../../../results/scan-x86_64.txt), [AArch64](../../../results/scan-aarch64.txt) |
| `float` | floating-point instructions | [x86-64](../../../results/float-x86_64.txt), [AArch64](../../../results/float-aarch64.txt) |
| `landing` | faults under BTI, PAC, IBT and shadow stacks | [x86-64](../../../results/landing-x86_64.txt), [AArch64](../../../results/landing-aarch64.txt) |
| `levels` | taint and scan at `-O1`, `-O3` and `-Os` | [x86-64](../../../results/levels-x86_64.txt), [AArch64](../../../results/levels-aarch64.txt) |
| `time`, `join` | differences in time, with detection limits from inserted delays | [table](../../../results/timing.txt), [cells](../../../results/timing.csv) |

The controls are a planted branch for `taint`, and maps called without the guard for `scan` and, on x86-64, for `taint`; each has to be reported. [differences.txt](differences.txt) names the timing cells that do not pass.

## Classes of inputs

[classes.py](classes.py) draws patterned bytes, halves at or above p, every case of DERIVE and of the fourth-root map with both parities, the degenerate lines, special values of s, t, u and v, and sums of equal or opposite points. It also solves for inputs under which a symbol, an inversion or a power receives ±1, a power of two, a sparse or small value, or a value on which half-delta division steps end early or late. The inputs of Valgrind, the scan and the timing test come from these classes; on x86-64, steptaint covers all secrets from a few runs if its rules are sound. Because Valgrind is the only taint tracker on AArch64, the result there holds only for the paths that two members of each class take, and for the instructions that [Valgrind's build](../../../../../tools/ct/valgrind/README.md) reports. Valgrind does not follow DIT; [test/guard.c](../test/guard.c) tests that the guard sets the bit around a call where the processor has it. Every public entry is a single call of the guard.

## Results

Apart from the loads and the timing cells listed below, no test reports a fault in any map, backend or compiler. For the reasons given in [note 000002](../../../../000002-fast-p521-p384/writeup/13-constant-time.md), callers disable speculative store bypass (SSBD) on Granite and Emerald Rapids, and on Ice Lake for portable C, and prefer `adx` or `ifma` on Zen 3 and 4. [Prefetchers that follow data](../../../../000002-fast-p521-p384/writeup/13-constant-time.md#data-dependent-prefetchers) are outside these tests.

**Loads.** At `-O2`, `adx` and `ifma` keep [note 000002's rules on loads](../../../../000002-fast-p521-p384/writeup/13-constant-time.md#avoiding-plain-loads): no loaded word reaches an address or a jump, and no secret is read by a plain load, except in the AVX2 kernel for two powers on P-521 and for the sign bit of SwiftEC. Portable C keeps neither rule.

**Timing.** The test covers the main entries on fourteen processors, all shared virtual machines, in 932 cells (processor, build, curve, operation and mode). The detection limit, the shift that is flagged nine times out of ten, lies between 0.2 and 42 cycles per class, with median 2.9. Two cells are undecided in one run and pass in a second. A difference appears in three groups of cells:

- *Zen 5.* By the constant-rate clock, calls in which a power receives ±1 or a power of two are faster by 1 to 20 cycles, at most 0.05% of the call, in every backend and under SSBD as well; so is one inversion of 0, by 0.7. In core cycles the same operations show no difference, at limits of 0.2 to 5, which fits a clock frequency that follows the data.
- *Zen 3, portable C.* Under SSBD, form C′ on P-521 differs by about 6 cycles in 73,000, by either clock, if the square root receives −1 or a power of two. No difference remains (limit 1.9) once loads and pops are rewritten as for `adx`, by `make 'folded=$(filter %.c,$<)' CFLAGS='-O2 -ffixed-xmm15'`, which points to [loaded words](../../../../000002-fast-p521-p384/writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4).
- *Ice Lake, `adx` with `PLAIN_LOADS=1`.* This is the control for the rewriting: symbol and inverse take 3 to 5 cycles more on patterned values. It passes under SSBD.
