# Lean

[Challenge.lean](Challenge.lean) states the claims without proof; [Solution.lean](Solution.lean) collects theorems with the same names and statements. [SOUNDNESS.md](../SOUNDNESS.md) says what each claim depends on.

| Path | Content |
|---|---|
| [Spec](Spec/) | the definitions under the claims |
| [TCB](TCB/) | the reader of C for functions on words |
| [Proof](Proof/) | the proofs; the claims are in [Proof/Claims](Proof/Claims/), those on assembly in `SymbolAsm` and `SymbolLanes` |
| [Witness](Witness/) | test vectors, counts on small curves, instances, and cases that violate a hypothesis |
| [Gen](Gen/README.md) | what is read from the C and the vectors, with the scripts |
| `Runner.lean`, `SymbolRunner.lean` | executables that run the definitions, for tests against the Python and the C |
| `PrintPrograms.lean` | prints hints that the proofs on the C check |
| `claims.txt`, `basis.txt`, `claims.lock`, `mutants.txt`, `survivors.txt` | the lists of [tools/lean](../../../tools/lean/README.md) |

## What to read

Fields, curves, byte strings and RFC 9380 come from [note 000014](../../000014-standards/), and the processor model and the functions on words from [note 000015](../../000015-processor-model/).

| Text | Definitions | Section of Challenge.lean |
|---|---|---|
| [specification](../writeup/spec.md), sections 2 and 3 | [Derive](Spec/Derive.lean), line by line; [Points](Spec/Points.lean) for the group and the admissible curves | curves and constants, tiling, DERIVE |
| section 4 | [Distance](Spec/Distance.lean) | count, mixing step, lines and special inputs, further counts, exponents, distance |
| section 5, and the point P0 | [Inverse](Spec/Inverse.lean) | inverse |
| section 4, indifferentiability | [Game](Spec/Game.lean), [Composition](Spec/Composition.lean), [Separation](Spec/Separation.lean), [Tries](Spec/Tries.lean) | indifferentiability, games |
| section 7 | [FourthRoot](Spec/FourthRoot.lean) | `FourthRoot` |
| [design space](../writeup/design-space.md) | [Sums](Spec/Sums.lean), [Baselines](Spec/Baselines.lean), [InPower](Spec/InPower.lean) | `Sums`, `AnyPrime`, `Code` |
| [symbol.c](../code/c/symbol.c) | [Symbol](Spec/Symbol.lean), [SymbolText](Spec/SymbolText.lean), [SymbolAsm](Spec/SymbolAsm.lean) | symbol, `Symbol.Asm` |
| [the maps in C](../code/c/) | [Program](Spec/Program.lean), [Portable](Spec/Portable.lean), [Cost](Spec/Cost.lean) | `Code` |

[proofs.md](../writeup/proofs.md) names the claim under each statement. Division by zero gives zero, as in note 000014, and `toPoint` gives the identity for a pair off the curve; for the maps, the claims of totality, `not_abscissa`, `Sums.icart` and `Sums.swu_numbers` exclude these cases.

## How the proofs go

The maps in Spec run on note 000014's fields. [Twin](Proof/Twin/) shows each equal to a function over `ZMod p`; [Standard](Proof/Standard.lean) identifies the group with Mathlib's points. [Derive](Proof/Derive/) has the elementary count. [Weil](Proof/Weil/) proves the bound for characters of the group, which gives [Hasse's bound](Proof/Hasse.lean) and the distances in [FourthRoot](Proof/FourthRoot/). [Stepanov](Proof/Stepanov/) bounds character sums on the line, on curves and on towers of double covers, and [Sharp](Proof/Sharp/) applies it to classes, collisions and preimages. [Game](Proof/Game/) leads from a sampler to indifferentiability and then to games.

## How the C is read

1. [flatten.py](Gen/flatten.py) rewrites `maps.c`, after the preprocessor, in the subset of C accepted by the [reader](TCB/ReadC.lean) of functions on words. Arrays replace structures, indices replace members and functions get the curve's prefix. The text stops short of the public entry.
2. The reader turns each function into a list of operations on words and calls; the lists form a table. It refuses branches and indices on data. Routines that are only declared stay open.
3. A claim under `Code` holds for every meaning of the table in which the open routines keep the contracts of [Program](Spec/Program.lean). [Proof/Program](Proof/Program/) lifts each function to a program on field elements with bounds on limbs, by a checker that is proved sound and run by the kernel.
4. `Code.portable_linked` closes the contracts with three files. The reader accepts `field/portable.c` unchanged; its products are proved by certificates that note 000002's search finds during the build and the kernel checks ([Proof/Field](Proof/Field/)). The same reader takes `runs.c`, with branches on the count of squarings. Note 000002's reader of whole files handles `symbol.c`, including loops, memory and undefined behaviour.

## Building

[REQUIREMENTS.md](../REQUIREMENTS.md) lists the tools. On 12 cores the build runs for 9 to 18 minutes; the largest module needs 7 GB.

    lake exe cache get
    lake build
    python3 ../../../tools/lean/check.py audit built used spec basis lock replay
