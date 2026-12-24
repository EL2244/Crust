# The Sakoda–Sipser conjecture in Lean

This proves the results of *A Short Proof of the Sakoda–Sipser Conjecture*, from the definition of a two-way automaton to the conjecture. A two-way deterministic automaton for one-way liveness on *h* lanes has at least 2<sup>⌊(*h*−2)/7⌋−1</sup> states, even over four letters. The better exponent at the end of Section 5 and the results of Section 6, on the limits of the method, are proved too. Nothing is assumed. The proofs use Lean 4.34.1, Mathlib and a few lemmas of our shared library, and only Lean's three standard axioms.

## What to read

To trust the result, read [Definitions.lean](TwoWayAutomata/Definitions.lean) and [Statements.lean](TwoWayAutomata/Statements.lean), about 250 lines. They import only Mathlib, which supplies languages and one-way nondeterministic automata. The two-way automaton is the paper's: it may turn anywhere, stay in place, and reject by running forever.

[Sanity.lean](TwoWayAutomata/Sanity.lean) tests the definitions. A live word is one with a path. Both kinds of two-way automata recognize exactly Mathlib's regular languages. An automaton, a system of equations and a linear cover for liveness exist. The bound needs the letter that adds an edge. If no letter branches, *h*(*h* + 2) states are enough: an automaton can follow one lane, then go back and try the next. Both acceptance by final states and acceptance by moving off the right end marker (as in Adeogun and Kapoutsis) are special cases of the model. One extra state can do the work of many initial states, or of starting the head on the first letter.

To see the idea, start at [Main.lean](TwoWayAutomata/Main.lean) and go to `EdgesLose.double` in [Doubling.lean](TwoWayAutomata/Doubling.lean), which compares the equations of eight edges with those of sixteen.

| In the paper | Statement |
|-|-|
| The conjecture, for one-way and for two-way nondeterminism | `SakodaSipser`, `SakodaSipserTwoWay` |
| Abstract and Section 1: Ω(2<sup>*h*/7</sup>) states over four letters | `ExponentialGap`, `ExponentialGapTwoWay` |
| Theorem 1.1 | `LivenessLowerBound` |
| End of Section 5: at least 2<sup>2(*h*−10)/7−1</sup> states | `BetterExponent` |
| Section 1: 2<sup>Ω(*n*)</sup> states over two letters, here Ω(2<sup>*n*/21</sup>) | `ExponentialGapBinary` |
| Section 1: *h* states guess a path, and 2<sup>*h*</sup> deterministic ones always suffice | `LivenessByGuessing`, `ExponentialSuffices` |
| Section 6: the method applies to any equations over 𝔽₂ | `DeterminismGivesEquations`, `EquationsLowerBound` |
| Section 6: Savitch's recursion, and counting paths over ℚ | `ShortWordsAutomaton`, `RationalEquations` |
| Proposition 6.1, and its form as equations for any alphabet | `ShortWordsMatrices`, `ShortWordsEquations` |

| Step of the proof | File | Name |
|-|-|-|
| Lemma 3.1, Definition 3.2 | Labeling | `TwoDFA.notMem_accepts_iff`, `TwoDFA.equations`, `TwoDFA.solvable_equations` |
| Lemma 3.3, Proposition 3.5 | Equations | `Solvable.replace`, `LinearSystem.cover`, `LinearSystem.nonempty_cover` |
| Definition 4.1, Lemma 4.2 | LinearRelation | `fix`, `loss`, `mem_fix_mul`, `mem_fix_of_between`, `fix_sandwich_le`, `mem_fix_sandwich_omega`, `fix_sandwich_omega_le`, `le_sandwich_of_loss_eq_zero` |
| Definition 3.4, Lemmas 4.3 and 5.2 | Cover | `LinearCover`, `MinimalLift.exists_conj`, `IdempotentLift.exists_restriction` |
| *c*(*h*) ≥ 2 *c*(*h* − 7) | Doubling | `Hub.exists_detours`, `EdgesLose.sixteen`, `EdgesLose.double` |
| Proposition 5.1, Theorem 3.6 | Doubling | `edgesLose_two_pow`, `LinearCover.two_pow_le_finrank` |
| Ten edges make twenty-five | BetterExponent | `EdgesLose.rows`, `edgesLose_rpow` |

## Where Lean and the paper differ

- The lanes are numbered from 0. A Boolean matrix is the set of positions of its ones, as in Section 3.4, so the zero matrix is `∅`.
- An automaton is first turned into a system of equations in the sense of Section 6, and the lower bound is proved for all such systems, over any finite field (`LinearSystem.two_pow_le_finrank`).
- A linear cover is given by the relation "*x* is a lift of *A*", which is the graph of the paper's homomorphism.
- `EdgesLose` is about one space and at least *h* lanes, whereas *c*(*h*) in the paper is about all spaces and exactly *h* lanes.
- Lemma 4.3 is proved without choosing a basis. Savitch's recursion is unrolled into a formula.
- Proposition 6.1 also allows *h* = 1. In its proof, the vector ξ has ones in all *n* places; in the paper it has them only in the first.

The paper cites, as motivation, the theorem that a superpolynomial bound on short inputs would separate L from NL. It is not used and is not formalized. The same goes for Sakoda and Sipser's reduction to liveness and for the earlier lower bounds that the introduction surveys.

To check these proofs, run `python3 check.py sakoda-sipser-one-way-liveness` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
