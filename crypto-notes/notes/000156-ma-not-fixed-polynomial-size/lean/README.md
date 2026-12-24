# MA has no circuits of fixed polynomial size, in Lean

This project proves the paper's theorems from Turing machines and Boolean circuits. It uses Lean 4.34.1 and Mathlib. Nothing from the literature is assumed.

## What is proved

The statements are in `MALowerBound/Statements.lean`. These two are the paper's main theorems, and `power k` is the bound *n*<sup>*k*</sup>.

    def LowerBoundForMA : Prop := ∀ k : ℝ, ¬MA ⊆ SIZE (power k)

    def CircuitsForPSPACE : Prop := ∀ k : ℝ, 1 ≤ k → NP ⊆ SIZE (power k) →
      PSPACE ⊆ PPoly ∧ ∀ ε : ℝ, 0 < ε → DSPACE (fun n => n) ⊆ SIZE (power (2 * k + ε))

| Paper | Statement | What it says |
|:-|:-|:-|
| Theorem 1.1 | `LowerBoundForMA` | MA ⊄ SIZE(*n*<sup>*k*</sup>) |
| Theorem 1.1 | `LowerBoundWrittenOut` | the same with Mathlib's polynomial time, a count of the accepting coins, and straight-line programs |
| Theorem 1.2 | `CircuitsForPSPACE` | NP ⊆ SIZE(*n*<sup>*k*</sup>) gives circuits for PSPACE, with the exponent 2*k* + ε for linear space |
| after Theorem 1.2 | `CollapseToMA` | it also gives PSPACE = MA |
| Corollary 10.1 | `OneLanguageSuffices` | one language in NTIME(*n*<sup>O(*k*)</sup>) is enough for the hypothesis, length by length |
| Proposition 10.2 | `LowerBoundForMATIME` | the hard language has a verifier of time *n*<sup>*ck*</sup> |
| Corollary 10.3 | `LowerBoundForLargerClasses` | the bound for AM, QMA, and ZPP with nonadaptive NP queries |
| Proposition 11.1 | `Algebrization` | the argument algebrizes |

## What one has to read

The shortest way in is `LowerBoundWrittenOut`, which uses Mathlib, the shared `encode` for strings and a two-line definition of programs. The other statements up to Corollary 10.1 use `power` and the classes of the shared library (`TuringMachine`, `Encoding`, `PolyTime`, `Classes`, `Promise`, `Circuit` and `CircuitClasses` in `Shared/Complexity/Definitions`). The last three also use the three short files in `MALowerBound/Definitions`, which build on Mathlib's fields and polynomials and on the shared oracle algorithms and quantum circuits. `Sanity.lean` tests these definitions. For instance, the fields are Mathlib's Galois fields, low-degree extensions exist, Proposition 11.1 with the empty oracle gives Theorem 1.1, and QMA is countable. The shared library has P ⊆ P/poly and MA ⊆ AM ⊆ NP/poly ∩ PSPACE.

## Reading the proof

Start with `Main.lean` and `Induction.lean`, and then read `Prediction.lean`, which has the main idea. The proof is done once, with oracles (`World.lean`), and the ordinary theorems are the case of empty oracles.

| Paper | File | Lean name |
|:-|:-|:-|
| Lemma 7.2, prediction | `Prediction.lean` | `prediction_lemma` |
| Fact 6.2, Corollary 7.3 | `Learning/ShortLists.lean` | `smallBias_stretch`, `exists_mem_shortList`, `byCensus_shortList` |
| Lemma 8.1, Fact 8.2 | `Learning/ListRecovery.lean`, `Learning/Design.lean` | `list_recovery`, `card_overlap_le` |
| Proposition 8.4, the learner | `Learning.lean`, `Learning/Efficiency.lean`, `Learning/Parameters.lean`, `Census/Learner.lean` | `learning`, `Coins.card_eq`, `Parameters.r_le`, `ptime_samples`, `parallelNP_learn` |
| Definition 9.1, Lemma 9.2 | `Family.lean`, `Arithmetization.lean` | `Family`, `exists_family` |
| Proposition 9.3, the induction | `Compression.lean`, `Induction.lean`, `Background/Padding.lean` | `ByCensus.compress`, `Family.small_circuits`, `padded_mem_NTIME` |
| Fact 6.4, diagonalization | `Diagonalization.lean` | `exists_hard_language` |
| The inclusions for Corollary 10.3 | `LargerClasses/` | `MA_subset_QMA`, `MA_subset_ZPPParallelNP`, and the shared `MA_subset_AM` |
| Arthur's tests in Section 11 | `Protocol.lean` | `Family.Decides.mem_MAWith` |

## Where it differs from the paper

Two statements are stronger. Corollary 10.1 by itself says that NTIME(*n*<sup>O(*k*)</sup>) ⊆ SIZE(*n*<sup>*k*</sup>) is enough for the conclusion, since a language of that class outside SIZE(*n*<sup>*k*</sup>) can be taken for *L*. `OneLanguageSuffices` adds what the proof gives: if 0 < η*k* < ε and *m* is large, a circuit of size *n*<sup>*k*</sup> for *L* at the one length *n* = ⌊*m*<sup>2+η</sup>⌋ yields a circuit of size *m*<sup>2*k*+ε</sup> for *H* at the length *m*. The paper's proof constructs *L*, but neither form of the corollary names it, so neither says anything when *k* = 1: one can then take for *L* a language in P that needs more than *n* gates at all large lengths. In Proposition 11.1 an oracle gate counts as one gate, with its fan-in bounded by the size, and the verifier may ask only about fields of characteristic two, in any representation by bit strings where addition is the bitwise sum and multiplication takes time polynomial in the size of the field.

The argument differs in these places.

- Fact 6.5 (PSPACE ⊆ P/poly implies PSPACE = MA) is neither used nor proved. The protocol of Section 11 takes its place.
- We use Sudan's bound from Fact 6.3, but not his algorithm. The learner decodes with a second round of NP queries, and the census technique merges the two rounds into one.
- Fact 10.4 (a pseudorandom generator) is neither used nor proved. One NP query can certify that a random sample is good for every witness (`LargerClasses/ZeroError.lean`).
- One NP language is given the size of the circuits as padding, so that the same language works for every *k*. Space *n*<sup>*a*</sup> is treated directly.
- The lemmas are proved in the form that is used. A circuit of size *s* has a description of O(*s*³) bits. The learner takes the least admissible field. The two points of a step in a family are projections. Fact 6.4 places its language in PSPACE, but not with the exponent *k* + 1.

The oracle barriers that Section 5 quotes from other papers are not formalized.

To check these proofs, run `python3 check.py ma-not-fixed-polynomial-size` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
