# Shallow pseudorandom functions from LPN, in Lean

Every numbered result of the paper is proved here. If LPN is hard at a noise rate of at most 1/2 − 1/poly, then the
weighted vote is a weak PRF in TC⁰, and there is a full PRF in NC¹. Nothing is assumed beyond the hardness of LPN that the
statements name. The facts about shallow circuits that the proofs need are proved too, with a Turing machine that
writes the circuits down. The project uses Lean 4.34.1 and Mathlib.

## What to read in order to trust it

Read `WeightedVote/Statements.lean` and the four short files in `WeightedVote/Definitions`:

- `Vote`: the function of equation (1.1).
- `Security`: weak and full PRFs at a level of security, and the quasi-polynomial level.
- `ExplicitCircuits`: explicit NC¹, TC⁰ and AC⁰.
- `Trees`: the construction of Section 4, with the small changes listed below. Theorem 1.1 and Corollary 4.1 are stated
  without it.

They rest on Mathlib and on these files of the shared library:

- `Probability/Definitions`;
- `Levels`, `Attackers`, `NoisyEquations` and `Pseudorandomness` in `Cryptography/Definitions`;
- `Bits`, `Circuit`, `TuringMachine`, `Encoding` and `PolyTime` in `Complexity/Definitions`.

The library proves that its distributions are Mathlib's `PMF`s of finite support (`Law.equivPMF`), and that its polynomial
time is Mathlib's (`polyTime_iff_tm2`, applied to explicit circuits in `explicit_iff_tm2`). `Sanity.lean` tests the definitions
of this project.

## The paper and the Lean

| Paper | Statement | Proof |
|-|-|-|
| Theorem 1.1 | `MainTheorem` | `main_theorem` in `Main` |
| Theorem 3.3 | `ConcreteSecurity` | `concrete_security` in `Vote/Hybrids` |
| 161 levels of 4833 voters | `NumericalExample` | `numerical_example` in `Vote/Hybrids` |
| Lemma 3.4 | `Blurring` | `blurring` in `Vote/Blurring` |
| Theorem 3.5 | `WeakFunction` | `weak_function` in `Main` |
| Corollary 3.6 | `FewVoters` | `few_voters` in `Main` |
| Section 3.4, random inputs | `VoteNotFull`, `TopLevelLeans`, `TopLevelExposed` | `Limits/TopLevel`, `Limits/ChosenInputs` |
| Section 3.4, large levels | `SmallLevelsBroken` | `Limits/SmallLevels`, with `constant_levels_fail` and `polylog_levels_fail` in `Sanity` |
| Section 4, for any weak PRF | `WeakToFull` | `weak_to_full` in `Main` |
| Section 4, for the weighted vote | `ForestOfVotes` | `forest_of_votes` in `Main` |
| Corollary 4.1 | `FullFunction` | `full_function` in `Main` |
| The full PRF is not sub-exponentially secure | `ForestNotSubexponential` | `Limits/ShortHash` |

`Vote/` has the paper's idea. Read its files `Blurring`, `OneVoter`, `Rounding` and `Hybrids` in that order. `Tree/` has
Section 4. `Circuits/` is general machinery for explicit circuits of small depth; `Vote/Depth` and `Tree/Depth` apply it.

## Where they differ

- The constant of Theorem 3.3 is 168, and the TC⁰ circuits are explicit as well.
- The asymptotic statements use the library's weak PRF, defined by comparison with a uniform function. `isWeakPRF_iff` proves it equivalent to Definition 3.2. In Theorem 3.5 the input keeps its N bits and is not padded.
- The trees have an index of λ = ⌊lg N⌋ + 1 bits and heights j ≤ √λ, and their dimension is 2^⌊λ/j⌋, not ⌈N^(1/j)⌉. A
  string in a table has room for a key followed by an input.
- The trees are built from a weak function whose keys are strings, so `ForestOfVotes` is stated for such a function with
  the same distribution as the vote. The proof uses the vote with its key laid out as a string.
- Section 4 is proved without sampling on demand. At the right height, the whole table at the root is small enough to be
  given to the reduction. So the paper's intermediate bound for one height has a different form here (`prf_oneTree`).
- The sign of the total is computed from running totals modulo 6T + 1, in place of general iterated addition.
- The attacks are circuits, like all other attackers. The list for chosen inputs is shown to contain the secrets of the top
  level. The attack on the full PRF adds up the values on a subspace and does not go on to find the shift.

The formalization omits two side remarks at the end of Section 4, on quantum queries and on related keys.

To check these proofs, run `python3 check.py shallow-prf-from-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
