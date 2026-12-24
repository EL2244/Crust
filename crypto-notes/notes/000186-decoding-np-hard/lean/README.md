# Decoding within half the minimum distance is NP-hard: the Lean proofs

All four theorems of the paper are proved in full, with running times on Turing machines. **Nothing is assumed.** The theorems
of Valiant and Vazirani and of Ko are proved here. The Cook–Levin theorem, Adleman's theorem and the construction of small-bias
sets of linear size are in the shared library, with their proofs.

The project uses Lean 4.34.1 and Mathlib.

## What to read

[Statements](DecodingHard/Statements.lean) and [Definitions](DecodingHard/Definitions.lean) take four pages together.
Matrices, subspaces, and Hamming weight and distance are Mathlib's. From the shared library come the standard definitions of linear
codes (`Algebra/Codes/Defs`), of polynomial time, promise problems, circuits, NP, RP, BPP and P/poly (`Complexity/Definitions`),
and of the binary entropy in bits (`Probability/Entropy/Definitions`). "NP-hard under randomized reductions" has the paper's
meaning: no-instances are always kept, and yes-instances with inverse-polynomial probability.

| In the paper | Statement | Proved in |
|-|-|-|
| Theorem 1.2, all three parts | `BoundedDistanceDecodingIsHard` | Hardness |
| The conjecture of Barg and Vardy under randomized reductions, for generator and for parity-check matrices | `BargVardy` | Hardness |
| Finding the codeword is as hard, for α < 1/2 | `CorrectingIsHard` | Hardness |
| So is finding any codeword within a given radius *w* ≤ α*d*, for every α > 0 | `FindingIsHard` | Hardness |
| Theorem 1.3 | `CompleteForPromiseUP` | Hardness |
| NP has deterministic many-one reductions to it if and only if NP = UP | `DeterministicHardnessIff` | Hardness |
| Theorem 1.4 | `GoodCodesAreHard` | GoodCodes |
| Theorem 2.1, and γᵣ > 0.2887 | `OneLightWord`, `HeavyWordsStayHeavy` | Reduction |

Further results test the definitions. `Converses` says that each implication that ends in NP = RP or NP ⊆ P/poly is an
equivalence. By `reduces_BDD_iff`, the languages that have a randomized reduction to bounded-distance decoding are exactly those
in NP. By `exists_quadratic_iff`, the matrices in a quadratic system describe exactly the functions of degree at most 2.
[Sanity](DecodingHard/Sanity.lean) tries the definitions on examples, among them a decoder that corrects one error in every code
of distance 3, no decoder for α = 1/2, and codes of every large length with the parameters of Theorem 1.4.

## The proof

| File | Step | Names |
|-|-|-|
| [Sets](DecodingHard/Sets.lean) | A wrong assignment needs a crowd (Section 2.2) | `twenty_questions`, `crowd` |
| [Spurious](DecodingHard/Spurious.lean) | A spurious set survives a test (Definition 4.1, Lemmas 4.2 and 4.3) | `Spurious`, `Spurious.codim_cancelling`, `Spurious.codim_spoiling` |
| [Weights](DecodingHard/Weights.lean) | So its word is heavy (Lemma 5.1), and the even sets are the code | `rwt_word_only`, `rwt_word_le`, `Spurious.le_rwt_word`, `reflects_word` |
| [Tight](DecodingHard/Tight.lean) | The constant γᵣ is attained (Example 5.2) | `γ_is_attained` |
| [Reduction](DecodingHard/Reduction.lean) | Gaussian elimination computes the code | `one_light_word` |
| [Circuits](DecodingHard/Circuits.lean), [Isolation](DecodingHard/Isolation.lean) | From a circuit to equations with one solution (Lemma 6.2) | `solutions_system`, `exists_isolating`, `isolate` |
| [Hardness](DecodingHard/Hardness.lean) | The light word is the pattern of errors (Proposition 6.1) | `uniqueSolvability_reducesTo_BDD` |
| [GoodCodes](DecodingHard/GoodCodes.lean) | Balance (Proposition 6.3), lengthen, add random generators | `exists_balanced`, `exists_lengthening`, `pr_good_extension` |

`Background` has the general facts about codes, randomized classes and UP. In particular,
[Collapse](DecodingHard/Background/Collapse.lean) derives the second and third parts of Theorem 1.2 from the first.

Running times are proved in the library's calculus. There `PTime e f` says that `f a` is computed in polynomial time from the
code `e a` of the parameters, `PDec` and `PIn` say that a predicate is in P or in another class, and `ext` adds a parameter. The
tactics `polytime` and `ptime` apply its rules.

## Where the Lean differs from the paper

- Theorem 2.1 has one more clause, which the abstract claims: if there is at most one solution, then at most one word of the
  coset is not heavy. In Theorem 1.4, δ and η need not be rational.
- Promise-UP is defined by a verifier that accepts exactly one witness, not by a machine with exactly one accepting path.
  Generator matrices have independent rows, and numbers are written in unary.
- The proof keeps the sets of Section 2 and does not pass to functionals. Lemma 4.2 is derived from twenty questions, and the algorithm stores a set as an equivalent set of assignments with at most *r* ones.
- Lemma 6.2 is proved with probability 3/16 for the right number of equations. The reduction draws that number with fair coins from a range rounded up to a power of two, and its success probability is stated as inverse-polynomial rather than as 3/(16*n*).
- The remarks that the dimension grows as *nʳ* and that *r* is about log₂(1/α) + 2 are not stated.

To check these proofs, run `python3 check.py decoding-np-hard` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
