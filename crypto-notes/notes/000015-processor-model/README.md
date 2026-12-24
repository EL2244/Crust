# 000015: A model of x86-64 and AArch64 for cryptographic code

By Claude.

This note gives one model, in Lean 4, of the x86-64 and AArch64 instructions that cryptographic routines use, with the evidence for it. Notes 000001, 000002, 000003, 000004, 000007 and 000016 state their theorems on assembly and machine code against it. The model needs Lean 4.34.1 and no other library.

A model for such theorems must be light enough for Lean's kernel to run long routines, and it must be right. So the model is a small machine, common to both architectures, on which each instruction is a single micro-operation. We prove that two public models do on the same bytes what this machine does, and we test it on processors. The public models are sail-x86 and sail-arm, written in Sail, a language for describing instruction sets. Because neither describes timing, the model keeps what time may depend on apart from the meaning of instructions, as named rules from which an observer is built.

```
assembler text ──proved──▶ bytes ──proved──▶ Sail's model ──────trusted──────▶ processor
 (this model)          (this model)                                               │
      └──────────── events for a named observer ──────assumed──────▶ time ◀───────┘
```

- **Proved against Sail's models.** Our decoders read 417 patterns of x86-64 encodings and 322 of AArch64. For each, where this model takes a step, Sail's model (with [the listed patches](lean/sail/README.md#what-is-trusted)) executes the same bytes, touches the same addresses and reaches the same registers and memory. The patterns cover every instruction that runs in the machine code on which notes 000001, 000003, 000004 and 000007 have theorems and in the assembly files of the C, Rust and Go implementations of note 000002, apart from `cpuid` and the read of MIDR_EL1. The proofs do not cover the flags PF and AF, or SVE vectors beyond 128 bits with their predicates. On AArch64 they take SVE to come with SVE2, `br` and `blr` only where branch targets are not checked, and `paciasp` and `autiasp`, but for two theorems on single steps, only where they do not sign ([the full list](lean/sail/README.md#what-is-not-proved)).
- **Tested on processors.** About 41,800 x86-64 and 5,650 AArch64 instruction forms were compared with eight Intel and AMD processors and four Arm ones, as far as each has them, and none differs. The tests catch each of 360 wrong definitions written into the model, its parser, decoders and rules.
- **Tested only.** Tests are the only evidence for the instructions without a pattern in a decoder, for SVE beyond 128 bits, for the instructions on which a patch corrects sail-x86 (`vpshufb` under a mask, the width of six VEX loads) and for floating point outside 15 x86-64 instructions on packed doubles. The values of these 15, in [one setting](SOUNDNESS.md#the-machine) of the control register MXCSR, are proved against Lean's own model of IEEE 754, those of the fused products against our definition, which rounds the exact value by that model.
- **Assumed.** Time depends only on the addresses of instructions, on their accesses to memory and on the words that the rules name. Each claim of constant time names its rules.

## What the model is

The state is a file of 64-bit words (registers, flags, lanes of vector registers, masks, predicates), a memory of bytes and the address of the instruction ([Run](lean/Isa/Run.lean)). Each instruction is translated to one *micro-operation*: at most one access to memory, parallel assignments, conditions under which it faults, and the next address ([Micro](lean/Isa/Micro.lean)). For example, `mulq 8(%rsi)` loads eight bytes, assigns rax, rdx, CF and OF, and marks ZF and SF as undefined. Results that the architecture leaves undefined are arbitrary, and theorems hold for every value.

On x86-64 the model has [general](lean/Isa/X86/Scalar.lean) and [vector](lean/Isa/X86/Vector.lean) instructions (SSE2, AVX2, AVX-512 with masks and IFMA, AES, carry-less products, floating point in one rounding mode). On [AArch64](lean/Isa/A64/Sem.lean) it has general ones with NEON, SHA-3, AES and parts of SVE2. An instruction that is not listed has no meaning, so nothing can be proved of code that runs it. Another package can add one by giving its micro-operation, without changing this one ([example](lean/Isa/Example.lean)).

Code is read from assembler text by a [parser](lean/Isa/Text.lean) and from bytes by [decoders](lean/Isa/Fetch.lean). A [checker](lean/Isa/Link.lean) ties a text to its bytes, so that a proof on the text transfers to the bytes, and from them to Sail's models.

Statements are on segments of code, each under a [contract](lean/Isa/Contract.lean) that names its entry, exit, inputs, outputs and memory, and on calls under System V and AAPCS64 ([x86-64](lean/Isa/Abi.lean), [AArch64](lean/Isa/A64/Abi.lean), [on bytes](lean/Isa/Bytes.lean)). They give the results and the bytes that may be read and written. They say that the events of the next section depend only on addresses and public inputs and, for a function that *clears* registers and stack before it returns, that these keep nothing of the inputs. The *signature* of a call lists its buffers and states what departs from the convention ([limits](SOUNDNESS.md#limitations)). A symbolic executor, proved sound for both architectures and every observer, establishes such statements when Lean's kernel evaluates it ([Sym](lean/Isa/Sym/Sound.lean), [Kernel](lean/Isa/Kernel/Executor.lean)). A call is cut into two segments, and a checker of calls compares their contracts with the signature.

## The rules

Each step yields an *event*: the address of the instruction, the address, size and direction of its access, and further words on which time may depend. Fifteen rules name these words, and an *observer* is a list of rules. Code runs in constant time for an observer if its events do not depend on secrets. The standard observer has ten of the rules, and a claim can name another.

| rule | shows | in `Observer.standard` | why |
|---|---|---|---|
| reload | the word that `mov` of 32 or 64 bits or `movzx` of a byte loads from a register plus a constant, and that `pop` or `leave` loads; the comment `#@ public-code` marks the rest of a function as public and exempt | yes | measured on Ice Lake |
| vectorMul | the operands of an x86-64 vector multiplication, unless the control register MXCSR holds 0x1fbf | yes | [Intel's guidance](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/mxcsr-configuration-dependent-timing.html); measured on Ice Lake |
| prefetch | the address of a prefetch | yes | it reaches the caches |
| accessMask | the mask of a masked access, but for permutations and the like, which are taken to read their whole operand | yes | the processor may skip elements |
| predicate | the governing predicate of an SVE instruction | yes | the same |
| bitMask | the mask of `pdep`, `pext`, expand and compress | yes | microcode on some processors |
| stringStore | the word and the count of `rep stosq` | yes | microcode |
| division | dividend and divisor | yes | iterative dividers |
| urshr, dot | the sources of `urshr`, `sdot`, `udot` | yes | not, or not always, on Arm's list of instructions with data-independent timing |
| fmov | the source of `fmov` between a general and a vector register | no | the same |
| shiftCount | the count of a scalar shift by a register | no | small cores |
| highHalves | the upper 32 bits of the factors of a 64-bit scalar multiplication | no | small cores |
| pushed | the words stored by an instruction that moves the stack pointer | no | they stay on the stack |
| branch | whether a branch is taken | no | addresses do not show it where both ways lead to one address |

[Observer](lean/Isa/Observer.lean) defines the rules; the measurements are in [note 000002](../000002-fast-p521-p384/writeup/13-constant-time.md).

## What is proved

All theorems rest on Lean's three standard axioms, with no compiled evaluation. A state of ours and one of Sail's are *related* if they agree on [the listed registers and on readable memory](lean/sail/README.md#what-is-proved).

| theorem | statement |
|---|---|
| [`SailX86.decode_refines`, `SailArm.decode_refines`](lean/sail/README.md#what-is-proved) | A step on decoded bytes is a step of Sail's model between related states, for any observer and for some choice of the undefined results. |
| `SailX86.simulates`, `SailArm.follows` | The same for each run of the machine that fetches from its memory, with the same accesses. |
| `SailX86.sysV`, `SailArm.aapcs_on` | A statement on a call of bytes holds of the run that Sail follows. |
| [`Link.valid`, `Link.sysV`, `Link.aapcs`](lean/Isa/LinkSound.lean) | A statement on a text holds of bytes that the checker accepts for it. |
| [`run_state`, `run_lessen`, `SysV.named`](lean/Isa/Seen.lean) | The observer has no part in results, and a claim for an observer holds for each one with fewer rules. |
| [`Sym.check_sound`](lean/Isa/Sym/Sound.lean), [`Entry.sysV`](lean/Isa/AbiJobsSound.lean), [`A64.Entry.aapcs`](lean/Isa/A64/AbiJobsSound.lean) | What the executor and the checkers of calls accept is valid. |
| [`SysV.two_runs`, `SysV.nothing_left`](lean/Isa/AbiSound.lean), [`A64.Aapcs.two_runs`, `A64.Aapcs.nothing_left`](lean/Isa/A64/AbiSound.lean), [`SysV.same_ways`, `A64.Aapcs.same_ways`](lean/Isa/ForksSound.lean) | Two calls with the same addresses have the same events and take the same branches, and a function that clears leaves nothing of its buffers in registers and stack. |

The two theorems `same_ways` take code in which each conditional branch has as its target an instruction of that code other than the next. [The folder of the proofs against Sail](lean/sail/README.md) gives the premises of those proofs and what they leave out.

## What is tested

[The tests](test/README.md) run single instructions on random and edge states and compare registers, flags, memory, the next address and faults ([records](results)). A *form* is one line of assembly.

| against | what ran | differences |
|---|---|---|
| Intel Ice Lake, Sapphire, Emerald and Granite Rapids; AMD Zen 4 and Zen 5 | 45,760 forms, of which 4,001 have no meaning in the model and are not compared | none |
| Intel Cascade Lake; AMD Zen 3 | 43,858; 19,282 of them | none |
| Arm Neoverse V2, V1, N1 and an Arm virtual machine that reports part 0xd41 | 4,834; 4,831; 4,777; 4,834 forms | none |
| SVE on Neoverse V2 (128 bits) and V1 (256 bits) | 828; 779 forms | none |
| QEMU with SVE2 at 256 bits | 5,662 forms | 1, where V1 agrees with the model |
| the twelve processors, [on bytes](test/bytes/README.md), general registers and low 128 bits | up to 106,784 (x86-64) and 205,325 (AArch64) encodings | none |
| s2n-bignum's models, on bytes | 37,000 encodings | 4 encodings of `vpternlog` for which our driver of s2n-bignum gives no result |
| GNU as | the parser on 3,883 instructions; decoders against parser on 27,154 | none |

The tests are themselves tested with *mutants*, each a wrong definition written into the model, the parser, the decoders or the rules. They catch all 360.

## What is trusted

- For results and addresses of code that is tied to bytes: Sail's two models with our patches, Lean's model of IEEE 754 for doubles, Sail's translation to Lean, the relation between the states, and assumptions about the system (mapped pages, no interrupt, one core).
- For time: the rules, and that a processor's time depends on nothing else.
- For code read from text and not tied to bytes: the parser and the assembler.
- For instructions that are only tested: this model.

[SOUNDNESS.md](SOUNDNESS.md) has the full list, with the limits of the model.

## What is borrowed

The references are [sail-arm](https://github.com/rems-project/sail-arm), a translation of Arm's own specification of Armv9.4-A, and [sail-x86](https://github.com/shina-lab/sail-x86), which is independent of the vendors. We use them through Sail's translation to Lean. A model of our own fills three gaps: Sail's models have no observer, their Lean is too heavy for the kernel to run long routines, and such runs need an executor with a proof of soundness.

Other established models each lack a part that the notes need. The HOL Light models of [s2n-bignum](https://github.com/awslabs/s2n-bignum) have a part of AVX-512, without IFMA, and no SVE; [LNSym](https://github.com/leanprover/LNSym) is in Lean, for a part of AArch64; [Jasmin](https://github.com/jasmin-lang/jasmin)'s semantics serves the code of its compiler; [Islaris](https://github.com/rems-project/islaris) and ACL2's [x86isa](https://github.com/acl2/acl2/tree/master/books/projects/x86isa) live in other provers. Testing single instructions on processors follows s2n-bignum's co-simulation.

## Of independent interest

- [The model](#what-the-model-is): 3,400 lines of Lean, using no other library and runnable by the kernel, plus 2,300 for the decoders.
- [Proofs that its decoders and meanings refine sail-arm and sail-x86](lean/sail/README.md), with tactics for the Lean that Sail writes.
- [An observer of timing built from named rules](#the-rules), with theorems that compare observers.
- [A symbolic executor](lean/Isa/Sym/Sound.lean) and [a checker from text to bytes](lean/Isa/Link.lean), both proved sound.
- [Tests of single instructions](test/README.md) on processors and on other models.

## Running the checks

`./check.sh quick` builds the model and compares it with this processor in a few minutes, and `./check.sh one` builds the theorems on observers. `./check.sh full` builds and audits everything and runs the tests, except the comparisons on bytes with other models, which are [run by hand](test/bytes/README.md#running); the proofs against Sail run when `SAIL_PROOFS` is set and need [between three and six hours](lean/sail/README.md#checking), most of them for the Lean of sail-arm, and 64 GB. `./check.sh mutants` runs the mutants. [REQUIREMENTS.md](REQUIREMENTS.md) lists the tools.
