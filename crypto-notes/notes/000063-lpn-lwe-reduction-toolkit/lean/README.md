# The reductions in Lean

This library proves every theorem and lemma of [the paper](../lpn-lwe-reduction-toolkit.pdf), each numerical case, and the chain of three reductions in the introduction. For each reduction it also proves the number of steps, which the paper only lists. It is written in Lean 4.34.1 with Mathlib. No published result is assumed, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reading a statement

This one says that LWE in dimension 704, with any 64 linear equations on the secret revealed, is as hard as LWE in dimension 640.

```lean
def ExactEquations.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 15))] (H : Matrix (Fin 64) (Fin 704) (ZMod (2 ^ 15))),
    Reduces B (LWE 640 1024 (2 ^ 15) (Bin 16)).adv
      ((LWE 704 1024 (2 ^ 15) (Bin 16)).withHint fun s _ => H *ᵥ s).adv
      (steps := 2 ^ 32) (bound := fun ε => ε)
```

`Reduces B source target` says that there are oracle programs of the given number of steps. If none of them has advantage above `ε` on the source, then the solver that they call has advantage at most `bound ε` on the target. There is one program and one call unless `programs` or `calls` is given. `ReducesBoth` means "for decision and for search". The solver is any randomized map, so it may be quantum.

`B` may be any list of operations with their costs, and the hypotheses specify what it must provide. `Arith` requires ring arithmetic, comparison and uniform draws to cost one step each. `Inverts` and `Draws` set the cost of an inversion or of a draw of an error.

## What has to be trusted

[`Definitions/`](Toolkit/Definitions) defines the problems, programs and reductions, in that order and in under 300 lines. Each file of [`Statements/`](Toolkit/Statements) then states one section. Mathlib provides matrices, local rings and the Hamming weight. The reductions rely on the library `shared` for distributions of finite support (`Law`, shown there to be equivalent to Mathlib's `PMF` with finite support by `Law.equivPMF`), for `NoisyEquations` and for the discrete Gaussians.

The programs are straight-line programs in the sense of the paper, written for fixed parameters. They may contain tables, each entry of which costs one step, and the work of finding a table is not counted. Because we defined this model ourselves, [`Statements/ModelTests.lean`](Toolkit/Statements/ModelTests.lean) tests it over `ZMod q` against the circuits and the word RAM of the shared library.

- A Boolean circuit of `S` gates that reads residues in binary is a program of `O(S)` steps, given a price for extracting a bit, and `O(n log q)` more if it answers with `n` residues. So a problem that is hard for programs is hard for circuits, as the shared library defines it (`indist_of_hard`, `searchHard_of_hard`).
- A program of `c` steps over the ordinary machine operations runs on a word RAM in time `15 c`, apart from its input and output, which have to consist of residues, bits and positions below `q²`. A word has room for `2 q²` plus the time, and the machine is given the program's draws and constants as advice. So a problem that is hard for such machines is hard for programs (`hard_of_ram`, `search_hard_of_ram`). The assumption is meant for the shortest such words, since a very long word holds a table of all the answers.
- Programs have no loops and do not write at computed addresses, so an algorithm that uses its memory freely need not be a program with the same number of steps. It is still a solver. A reduction that makes `k` calls and takes `c` further steps runs on word RAMs in time `(7 k + 15) c` outside the calls, however they are answered, and not counting what it reads and writes (`ReductionsRunOnRAM`, `Reduces.on_ram`).
- The ordinary operations modulo `q` meet the prices set in the hypotheses (for primes up to 2¹²⁸ in `FastProduct.Sized`, where the field is arbitrary). They include exact draws by definition; as in the paper, the cost of a sampler is a hypothesis.
- `PublicKeyOnMachines` follows the chain of the introduction from one model to the other. If the plain problem is hard for the word RAM with advice in time `15 (22 S + 2^38 + 2^22)`, then the public key looks uniform to circuits of `S` gates.

[`Sanity.lean`](Toolkit/Sanity.lean) checks that the conditioned distributions are what their names say, that LWE and binary LPN are those of the shared library, and that broken objects fail: `Reduces`, `Hard`, `HardForRAM`, `FindsPreimages` and `SparseEmbeds` can be false, and a full hint or a zero trapdoor is detected.

## From the paper to the Lean

Each section has a file in [`Toolkit/`](Toolkit) that gives the ideas and puts the theorems together from their steps. Details are in the folder of the same name, and general lemmas are in `Background/`. To use the library for a scheme, start from [`Example.lean`](Toolkit/Example.lean).

| Section | File | Statements |
|-|-|-|
| 1 | `Example` | the chain: `PublicKeyExample` |
| 3 | `Reductions` | `HardnessTransfers`, `ReductionsCompose`, `LocalRings`, equation (3.1) `SpanProbability` |
| 4 | `StandardForms` | 4.1 `NormalForm`, 4.2 `SystematicForm`, 4.3 `ManySecrets`, 4.4 `SyndromeForm` |
| 5 | `HintsAndSecrets` | 5.1 `ExactEquations`, 5.2 `NoiseHints`, 5.3 `BitSecret`, 5.4 `TernaryWeight` |
| 6 | `ErrorDistributions` | 6.1 `SmallPlusSparse`, 6.2 `ErrorFreeSamples`, 6.3 `MeanSquareGap`, 6.4 `OtherLaw` (its row in Table 1 is `OtherLaw.Conditioned`), 6.5 `CheapSampler`, and the 4.6% of Section 2.2 `GaussianTails` |
| 7 | `HiddenStructure` | 7.1 `GadgetTrapdoor`, 7.2 `HalfKey`, 7.3 `FastProduct.key` and `.matrix`, 7.4 `FastProduct` |
| 8, B | `VisibleStructure` | 8.1 `DigitMatrix`, 8.2 `SymmetricBlocks`, `SymmetricBlocks.Fast` |
| 9 | `CompressionLimits` | 9.1 `DescriptionCount` |

The theorem `normal_form` proves the statement `NormalForm`, and `normal_form_sized` proves the numerical case of that statement, `NormalForm.Sized`. Other statements and theorems are named likewise.

## Where the Lean differs from the paper

The Lean says a little more in a few places. Remark 4.2 and the two lemmas have step counts. Several numerical cases also hold for search, as do `SymmetricBlocks.Fast` and the converse in Theorem 8.2 (`SymmetricBlocks.converse`). The Gaussian source may be the paper's, on [−46, 46], or the one on all the integers. `ManySecrets` allows a noncommutative ring.

The Gaussians are given by their width, and `gaussianWeight_gaussianWidth` shows that their weights are the paper's (20/21)^(x²). Likewise `localWithResidue_iff` shows that a local ring in Mathlib's sense, with a residue field of ρ elements, is one in the paper's sense.

Sizes in bytes, attack costs and other comparisons in the paper's text are not formal statements. Neither is the term 2dδ that Section 3 adds for inexact draws, nor what Theorem 9.1 means for reductions.

Some proofs take a slightly different route.

- Theorems 5.1 and 5.4 move the secret by a map with a left inverse, without completing it to a change of basis. For Theorem 5.1 the map comes from the freeness of subgroups of ℤⁿ, and not from Euclid's algorithm.
- Theorems 5.3, 5.4, 7.1 and 7.4 use the reductions of Section 4 with their steps counted more exactly.
- Lemma 6.2(b) finds the right inverse by completing rows to an invertible matrix, and not by elimination.
- The reduction of Theorem 8.2 gives up if the linear equations are dependent, and Step 3 counts bases in place of subspaces. The faster reduction, which the paper only states, solves a Sylvester equation.

## Checking

To check these proofs, run `python3 check.py lpn-lwe-reduction-toolkit` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
