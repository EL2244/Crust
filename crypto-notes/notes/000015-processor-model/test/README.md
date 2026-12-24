# Tests of the processor model

No test shows a difference between the model and a processor. The records are in [results](../results), and `./check.sh` in the note's folder runs the tests.

A *form* is one line of assembly. For each form, [run.sh](run.sh) assembles a stub around it, and `run.c` draws states (random words, edge values, addresses near the end of a buffer), lets the processor execute the form and records the state before and after. The program `difftest` ([x86-64](../lean/Isa/X86/DiffTest.lean), [AArch64](../lean/Isa/A64/DiffTest.lean)) compares registers, flags, the buffer, the next address and exceptions with the model's step. A form that names a label is compared twice, the second time with an offset in the place of the label.

| Part of `run.sh` | What it tests |
|---|---|
| `used` | the forms that the other notes use (`used.txt`); each has to have a meaning |
| `more` | x86-64: for each mnemonic of the model, a fixed sample of the operands that GNU as accepts; AArch64: written and generated lists |
| `sve` | SVE at the vector length of the processor, and forms read for any length |
| `control` | each form is changed for the model alone and has to differ; what stays unseen is listed |
| `assembler` | the parser reads a file as GNU as does |
| `decoder` | the decoder reads the encodings in the other notes' objects (`encodings.txt`, two of each shape), traps apart; it reads the bytes that GNU as makes of a form as the parser reads the form (all lists, and `x86/decoder.txt` for further encodings); rows of the decoder (patterns of encodings) that no form reaches are named by number |
| `reached` | each mnemonic of the model occurs in a list, but for the two traps, `cntd` and the vector `rev32` |

A form is not compared if the model gives it no meaning or the processor lacks it. The records count both, and name the forms on which every state ends in an exception. The model may raise an exception where a processor does not: masked accesses count as whole, and reserved bits of control registers are refused ([further cases](../SOUNDNESS.md#the-machine)). Such states are counted as "in the model only".

[The tests on bytes](bytes/README.md) run decoder and meaning together against processors and other models.

A *mutant* is a wrong definition. [seeded.py](seeded.py) writes the mutants of `seeds.txt` into the model, the parsers, the decoders and the observer's rules, one at a time. Records of processors have to show wrong meanings; `assembler`, `decoder` and [TextTest](../lean/Isa/X86/TextTest.lean) wrong readings; [ObserverTest](../lean/Isa/ObserverTest.lean) and [LeakTest](../lean/Isa/Sym/LeakTest.lean) wrong rules. The tests say nothing about time. They check which words a rule shows, not that a processor's time depends only on those words.

Other notes use two programs in [lean/tools](../lean/tools): `lake exe shown x86 FORMS` prints the rules that show something of each form, and `lake exe images` writes linked code as the Lean that [the checker of bytes](../lean/Isa/Link.lean) reads.

Tests draw their noise from SplitMix64 or Marsaglia's xorshift, with the published constants.
