# Soundness

For the encodings that the decoders read, results and addresses rest on Sail's models as we patch them, and not on this model. The values of doubles, which sail-x86 leaves to its [platform](lean/sail/X86Ext.lean), rest on Lean's model of IEEE 754 (`Float.Model`) and our fused product over it. Time rests on the rules of the observer, which are assumed. Instructions without a pattern in a decoder, SVE beyond 128 bits, and the instructions that [patches](lean/sail/README.md#what-is-trusted) 4 and 11 repair in sail-x86, rest on this model and its tests (T5).

[The README](README.md#what-is-proved) states the main claims. All are listed in [claims.txt](lean/claims.txt) and [theorems.txt](lean/sail/theorems.txt) and checked by `./check.sh full`, those of the second list when `SAIL_PROOFS` is set. A1 to A4 are the assumptions and T1 to T7 the trusted parts listed below.

## Chain

| link | how it is held |
|---|---|
| claim on a text → claim on bytes | proved, from a check of the bytes that Lean's kernel evaluates |
| run on bytes → run of Sail's model | proved, under A1 and A2 |
| Sail's model → processor | trusted (T1, A3) |
| events → time | assumed (A4) |

## Assumptions

- **A1, system.** The processor has the extensions that the code uses and does not trap them; no interrupt, signal, page fault or debug event occurs during the run. AArch64 code runs at EL0, and sail-x86 in the setting of its user-mode emulator. [The list](lean/sail/README.md#assumptions) has the rest.
- **A2, memory.** Ordinary pages; code is not writable; one core and no other writer; barriers have no effect.
- **A3, open choices.** Where the architecture leaves a result open, the Lean of Sail's models takes one value. We assume that processors vary only where this model marks a result as undefined.
- **A4, time.** The time of a run depends only on its events for the named observer. So there is no speculation and no prefetch that depends on data, and operands that no rule of that observer shows, those of floating point among them, do not change the time. Arm and Intel promise this for lists of instructions in modes for data-independent timing (DIT, DOITM). The model does not check these lists, and the standard observer does not show `fmov`.

## Trusted base

| | what | lines | evidence |
|---|---|---|---|
| T1 | sail-arm, sail-x86, Sail's translation to Lean and its library | | as patched, they are proved to take the steps of this model on decoded bytes, within [the limits of the proofs](lean/sail/README.md#what-is-not-proved), and this model [agrees with processors](README.md#what-is-tested); no test runs them |
| T2 | [our patches](lean/sail/patch.py), the [platform of sail-x86](lean/sail/X86Ext.lean) with Lean's model of IEEE 754 for doubles, the relation of states and [the statements](lean/sail/README.md#what-is-proved) | about 1,450 | theorems that the premises can hold; a comparison of the doubles with a processor; [380 faults](lean/sail/README.md#injected-faults), eight in these parts and the rest in the model and its decoders, of which 364 are refused and 16 end at a limit of time or depth |
| T3 | the observer: [Observer](lean/Isa/Observer.lean), [Instr](lean/Isa/Instr.lean), [Sem](lean/Isa/Sem.lean), [Run](lean/Isa/Run.lean), and the mnemonics that the decoders give | 410 | a shown and a hidden case for each rule; mutants; measurements in note 000002 |
| T4 | statements: [Contract](lean/Isa/Contract.lean), [IR](lean/Isa/IR.lean), [Word](lean/Isa/Word.lean), [Abi](lean/Isa/Abi.lean), [A64/Abi](lean/Isa/A64/Abi.lean), [Bytes](lean/Isa/Bytes.lean), [Fetch](lean/Isa/Fetch.lean) | 1,040 | [states that meet a contract](lean/Isa/RealizableSound.lean); each statement on bytes includes that its code and data fit into one memory |
| T5 | the meanings of instructions without a pattern in a decoder, of SVE beyond 128 bits, of the instructions that patches 4 and 11 repair in sail-x86, and of the fused products that patch 12 defines | part of 3,000 | tests on processors |
| T6 | the parser, for texts that are not tied to bytes | 1,970 | comparison with GNU as |
| T7 | Lean's kernel | | the claims outside lean/sail are replayed in two other kernels, con-leche and nanoda, through [Lean's exporter](../../tools/lean/README.md#other-kernels) with a few lines changed |

Searches for certificates, such as the executor's regions and numbers of steps, run as compiled code, and the kernel checks what they find. The number of steps in `run` is quantified by the statements and is no bound taken on trust ([basis.txt](lean/basis.txt) classes each recursion). [Kernelize](lean/Isa/Kernelize.lean), which writes proved copies of definitions for the kernel, limits each attempt to five seconds, so proofs built under load can differ while statements do not.

The package also has two tools that no theorem of this note uses, and a switch for trials.

- [Quote](lean/Isa/Kernel/Quote.lean) writes a term by compiled code, which is trusted where a statement names the term.
- `searchOk` ([Found](lean/Isa/Found.lean)) states a property of the result of a search itself, in the form that note 000002 uses.
- For trials, the tactic for long evaluations ([Eval](lean/Isa/Kernel/Eval.lean)) leaves axioms when `NISTP_DRAFT` is in the environment. The stage `audit` rejects such axioms.

## Limitations

### The machine

- The model omits the flags PF, AF and DF, segments, x87, paging, shadow stacks and landing pads (with the field BTYPE, which `br` and `blr` set). Signed return addresses appear in the proofs against sail-arm only.
- The model may fault where a processor does not: a masked access counts as whole, an access by `sp` needs 16-byte alignment, and floating point needs zeros or normal numbers and one setting of the control register, MXCSR at 0x1fbf or FPCR at 0, both of which round to nearest.
- The AArch64 decoder reads most SVE instructions for vectors of 128 bits, so claims on bytes with them are on the low 128 bits. Against sail-arm these hold at any length, except with `tbl`, `tbx` and `rdvl`, which need vectors of 128 bits.
- No test reaches `cntd` and the vector `rev32`, which neither parser nor decoder yields.

### Statements on calls

- They take at most six (AArch64: eight) pointers to buffers of fixed size; other shapes use the statement on segments.
- *Cleared* means that registers and stack after a call are a function of what they were before it, the result register apart. This says nothing of PF and AF, nor, on Sail's run, of the bits above 128 of SVE registers.
- On x86-64 a signature can depart from System V by two fields, and a statement is on the plain convention if both are empty. `lost` names registers that the convention keeps and the function does not (MXCSR can be one; rsp, the return and clearing are not affected). `k0` is a value that the caller has put in the mask register k0; it is read only beside `mx`, the value of MXCSR that the function expects. AArch64 ignores both fields.

### The observer

- A `cmov` from memory always loads in the model, and no rule shows its condition. Code for secrets keeps to `cmov` between registers, which [CmovLoad](lean/Isa/CmovLoad.lean) tests.
- No rule covers [loaded words on Zen 3 and Zen 4](../000002-fast-p521-p384/writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4); notes that keep them out of addresses state this apart.
- The rules that go by mnemonic do not apply to an instruction given directly by its micro-operation, so what it shows is part of its definition. The test that a function is fit for secrets (`Program.forSecrets` in [Sem](lean/Isa/Sem.lean)) refuses such an instruction, along with code marked as public, weaker observers and jumps that it cannot follow.

### From text to bytes

- The checker of bytes does not read traps (`ud2`, `int3`, `udf`, `brk`) or the bytes behind jumps, adds the no-ops of padding (on AArch64 only `nop` and `bti c`) to the events, and refuses loads marked as public when the observer has the rule reload.
- Because landing pads (`endbr64`, `bti`), `paciasp` and `autiasp` are read as no-ops, a missing pad or unpaired signing passes the checker where the text has a no-op.
- The statements on bytes say nothing of barriers; a separate theorem (`part_idle` in [LinkSound](lean/Isa/LinkSound.lean)) says that they are those of the text.
- Statements on [code before linking](lean/Isa/LinkHoles.lean) take a linker that fills in addresses and may turn `adrp` and `add` into `nop` and `adr`, as lld does. Other rewriting of instructions is not covered.
- The parser fixes the meaning of the assembler macros `FASTP_*` that notes 000002 and 000003 use ([copies](test/include)).

## Reading guide

[Micro](lean/Isa/Micro.lean), [Instr](lean/Isa/Instr.lean), [Run](lean/Isa/Run.lean), [Observer](lean/Isa/Observer.lean) and [Fetch](lean/Isa/Fetch.lean) (480 lines), then the statements in lean/sail.
