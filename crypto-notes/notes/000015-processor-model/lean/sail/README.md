# The model against Sail

Every instruction that the decoders of this note read is proved to do what two public models, written in [Sail](https://github.com/rems-project/sail), make of the same bytes, as patched below. Hence Sail's processor follows our machine step by step, on the run in which the values that our model leaves unspecified are those that Sail takes, and it reads and writes the bytes that our [events](../../README.md#the-rules) name. The theorems rest on Lean's three standard axioms, on the two models with the [patches below](#what-is-trusted) and on [assumptions about the system](#assumptions). They say nothing about time.

One model is [sail-arm](https://github.com/rems-project/sail-arm), a translation of Arm's specification of Armv9.4-A. The other is [sail-x86](https://github.com/shina-lab/sail-x86), which by its own account follows Intel's manual and the behaviour of processors, runs Linux programs and boots Linux.

## What is proved

Sail writes each model out as Lean functions on a state with system registers, page tables and physical memory. A step fetches through address translation, decodes and executes. The table lists what *related* states agree on and where the statements are. A *row* of a decoder is a pattern of encodings, proved for all values of its fields at which the instruction has a meaning.

| | AArch64 | x86-64 |
|---|---|---|
| related | x0 to x30, sp, N, Z, C, V, DIT, FPCR, FPSR, the low 128 bits of vector registers, the low 16 bits of predicates, pc, readable memory | the general registers, CF, ZF, SF, OF, MXCSR, the mask registers, all 512 bits of the 32 vector registers, rip, readable memory |
| statements | [Relation](SailArm/Relation.lean), [Step](SailArm/Step.lean), [Calls](SailArm/Calls.lean) | [Relation](SailX86/Relation.lean), [Step](SailX86/Step.lean), [Whole](SailX86/Whole.lean), [Call](SailX86/Call.lean) |
| decoder | [322 rows](../Isa/A64/Decode.lean) | [417 rows](../Isa/X86/Decode.lean) |

All proofs go from a run of our machine to a run of Sail's, which is its only one, since Sail's step is a function.

1. *One instruction* (`decode_refines`). Suppose that our machine steps, under any observer, that the pages allow its access and that the processor has the instruction. Then Sail's step takes no exception and ends in a related state, for some choice of the values that our model leaves unspecified (our theorems on code hold for every choice). Sail's data accesses are those of our event, and its memory changes only at bytes that the event stores.
2. *A run* (`follows` on AArch64, `simulates` and `walks` on x86-64). The same holds, for one such choice, along the whole run of the machine that [fetches from its memory](../Isa/Fetch.lean), with no check for each program.
3. *A call* (`aapcs_on`, `valid_on` and `on_sail` on AArch64, `sysV`, `valid` and `ends` on x86-64). A statement on [code as bytes](../Isa/Bytes.lean) holds of the run that Sail follows: results, saved registers, stores, and addresses of instructions and data as a function of the public values (closing no-ops may depend on the address at which the run ends). The processor must have the features of the instructions in the trace, and on x86-64 the observer must be shown the masks of masked accesses (`accessMask`). `valid_on` and `valid` need a contract that names its exit. `on_sail` and `ends` serve notes whose contracts have another shape: they give Sail as a processor to [Compose](Compose), which restates contracts for any processor.

The premises on Sail's side can be met in one configuration with 4 MB of memory: `witness` gives a related state of Sail for each of ours whose flags are bits (on x86-64, with MXCSR of 16 bits), and `hosted` the pages and features for a call. On AArch64 that processor has no EL2, no memory tagging and no check of branch targets. That the premises on our side can be met within those 4 MB is for each statement to show. On x86-64, `rows_hit` shows for each row an encoding with a meaning, and `sample_read` that the decoder reads 1,990 encodings as their text, distances to labels apart ([Reads](SailX86/Reads.lean)).

AArch64 has two more results: `simulates` relates a program in text form to its words, and [Pac](SailArm/Pac.lean) has the steps of `bti c` after a branch through a register and of `paciasp` and `autiasp` where they sign.

## What is not proved

- *Time.* What the observer is shown beyond addresses is a function of related states, but nothing ties it to a processor's timing. Prefetches make no access in Sail.
- *Floating point* beyond sums, differences, products and fused products of packed doubles in VEX encodings of x86-64 (patch 12). The Lean that Sail writes leaves the rest opaque.
- *Other state.* On AArch64, bits above 128 of vector registers and above 16 of predicates, and so their clearing; on x86-64, PF and AF.
- *Checks that sail-x86 does not make.* A jump, call or return to a non-canonical address does not fault in its own step; AVX, AVX2 and SSE4 are taken as present; CR4.OSFXSR is not consulted; alignment checking, shadow stacks and branch tracking are omitted; a load under a mask reads the entire vector. Accesses are compared as sets of bytes for each step.
- *Branch targets and signed addresses on AArch64.* The theorems on one instruction, runs and calls take `br` and `blr` only where targets are not checked, and `paciasp` and `autiasp` only where they do not sign. Where targets are checked, a run does not start behind `br` or `blr`.
- *Parts of SVE.* All SVE instructions are taken to need SVE2, and `tbl`, `tbx` and `rdvl` a vector length of 128 bits. `ld1rsb`, which makes no access when no element is active, has no row and is not proved.
- *States where our model faults* or gives no meaning.

## Assumptions

- 64-bit little-endian user mode (EL0; for sail-x86 the setting of its user-mode emulator) with the vector instructions enabled;
- one core with no other writer and no TLB, on which barriers and caches have no effect;
- no interrupt, signal, page fault or debug event during the run;
- resident pages of 4,096 bytes marked accessed and dirty; a writable page is readable, is mapped once and holds no code and no page table;
- addresses of code below $2^{55}$ on AArch64 and of code and data below $2^{47}$ on x86-64;
- on AArch64, no tagged memory, guarded control stack, check of granule protection, event counters, profiling or branch records, and timers that stand still; on x86-64, the direction flag is clear, the system is no guest with extended page tables, and the 14 bytes behind the code are readable and executable.

In `Relation.lean`, `Cfg` lists the settings of the system registers, and `Translates` says that Sail's address translation yields the pages. It is a premise, proved for the one configuration above. Where the architecture leaves a value or a behaviour open, the Lean of both models takes zero, false or the first case. If our model made the same choice, only [the tests on processors](../../test/README.md) would notice.

## What is trusted

- The two models, Sail's translation to Lean and its library [lean-sail](https://github.com/rems-project/lean-sail), at the commits in [models.sh](models.sh).
- The statements in the table above, those of [the theorems](theorems.txt), and what they name in `Isa` and `Compose/Core.lean`, with `St`, `get`, `set` and `Total` in `WP.lean`.
- The platform of sail-x86 in [X86Ext.lean](X86Ext.lean), with `Float.Model` of Lean's library.
- The changes that [patch.py](patch.py) makes:

| patch | change | bearing on the theorems |
|---|---|---|
| L | lean-sail: the state keeps a list of the bytes that data accesses touch, by physical address; fetches and table walks are left out | sail-arm reaches memory through the two patched functions only, which `check.sh` checks |
| A | sail-arm: `asl_Int` returns an integer, as the Sail source does; as generated, it turns negative values into 0 | signed products and signed vector operations need it |
| Q | sail-arm: division rounds the exact quotient, as the Sail source does; as generated, it goes through floating point | `udiv` needs it |
| 1 | sail-x86: Lean names for truncating division | reached on non-negative widths, opcodes, register numbers and shift counts |
| 2, 3 | sail-x86: its platform: memory as bytes, accesses across pages byte by byte, MXCSR, no TLB; all else opaque but for patch 12 | our definitions, which behave as its emulator does; a run that reached an opaque function could not be proved |
| 4 | sail-x86: `vpshufb` under a mask takes a mask bit for each byte, as it did before the model's commit 960bad9 | for this form the evidence is the processors |
| 5 to 9 | sail-x86: five changes that let the Lean elaborate; the delivery of exceptions becomes opaque | no run enters the code of 6 to 8 or a handler of 9 |
| 10 | sail-x86: a register that lists the data accesses by linear address, size and direction | paths that go around it (page walks, VMX, SMM, `movdir64b`, `clflush`) are not listed, and `check.sh` counts their places; no row is such an instruction |
| 11 | sail-x86: these VEX forms, and no others, read as many bytes as their operand has, in place of always 32 (opcodes 0F 51 to 5F, `vpermilps`, `vpermilpd`, `vcvtpd2dq`) or always 16 (`vmovddup`, `vcvtdq2pd`) | `vmovddup` and the forms of 128 bits of `vaddpd`, `vsubpd`, `vmulpd`, `vxorpd` and `vpermilpd` need it; the evidence is the processors |
| 12 | sail-x86: arithmetic on doubles, which it leaves to its platform, is defined for finite operands and MXCSR = 0x1fbf, which then does not change. Sum, difference and product are those of Lean's own model of IEEE 754 (`Float.Model`), and our fused product rounds the exact value by that model's `normalize`; all else opaque | the 15 rows of [Doubles](../Isa/X86/Decode/Doubles.lean) rest on it, for zeros and normal numbers; the stage `doubles` compares it with the processor |

## Injected faults

[mutants.py](mutants.py) changes the model, the decoders, the statements or the patched sail-x86 with its platform in one place at a time and rebuilds the proofs up to a named module. Of 380 such faults, 364 are refused. The other 16, 4 on [AArch64](../../results/sail-mutants-arm.txt) and 12 on [x86-64](../../results/sail-mutants-x86.txt), are recorded as *limit*, since the proof ran out of time or depth and did not refuse them outright. A refusal shows that the proofs depend on the changed text, not that the statement has become false.

## Checking

    ./check.sh

| stage | what it does | cost |
|---|---|---|
| `models` | fetches and builds Sail, writes the Lean of both models, patches it and compares its SHA-256 sums | 30 to 60 minutes |
| `build` | writes the AArch64 decoder's proofs and table of rows from [forms.txt](forms.txt), and builds | two to five hours for the Lean of sail-arm, mostly serial, and half an hour for this folder on 64 cores |
| `report` | compares the SHA-256 sums of the statements and the axioms of [the main theorems](theorems.txt) with the records ([AArch64](../../results/sail-report-arm.txt), [x86-64](../../results/sail-report-x86.txt)) | minutes |
| `doubles` | compares the arithmetic of patch 12 with this processor (x86-64 with FMA) on about 100,000 triples of finite operands, also subnormal ones and with overflow | a minute |
| `replay` | replays the modules of this folder in Lean's kernel | ten minutes on 40 cores |
| `mutants` | compares the outcome of each fault with the record | about 30 processor hours |

The checks need 64 GB of memory. [models.sh](models.sh) builds Sail with Nix if that is installed, and otherwise with dune and [the packages of Debian 13](../../REQUIREMENTS.md). In both cases the Lean that Sail writes must have the sums in [generated.txt](generated.txt). The records are of a Sail built by dune on Debian 13.

The folder is a Lake project on top of `..`. `SailArm` and `SailX86` are built alike: the relation and the statements, a calculus and tactics for Sail's monad (`WP`, `Tactic`), the system under the settings (`Env*`, `Top`), a file for each group of encodings, and the closing theorems.
