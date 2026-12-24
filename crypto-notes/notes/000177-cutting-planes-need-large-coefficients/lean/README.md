# Cutting planes need large coefficients, in Lean

The paper's theorems are proved in full, with nothing assumed. "Explicit" is proved too, as polynomial time on a Turing machine. The project uses Lean 4.34.1 and Mathlib.

## What is proved

The statements are in [Statements.lean](LargeCoefficients/Statements.lean). Here m is the number of clauses or of input bits, and k = m^(1/10+o(1)).

| Paper | Statement | It says |
|-|-|-|
| Theorem 1.1 | `CuttingPlanesSeparation` | Explicit 4-CNFs have refutations of O(m) lines with O(k)-bit coefficients, and need 2^(m^(1/10−o(1))) lines with k/3 bits, even semantically |
| Abstract, Section 2.6 | `PolynomialCoefficients` | Explicit 4-CNFs have refutations of O(m) lines, and with polynomial coefficients need 2^(m^(1/10+o(1))) lines, no fewer and no more |
| Introduction | `NoSimulation` | CP\* does not polynomially simulate cutting planes, even with semantic steps and with the simulated refutation measured in bits |
| Theorem 1.2 | `CircuitSeparation` | Explicit functions have monotone real circuits of linear size and need monotone Boolean circuits of size 2^(m^(1/10−o(1))) |
| Abstract, Proposition 5.6 | `GameExplicit`, `GameCircuits` | The winner of the game is such a function, and min, max and + are enough for it |
| Theorem 3.4 | `ManyValues` | A small triangle-dag has a node with many values |

## What one must read to trust it

`Statements` and [Definitions.lean](LargeCoefficients/Definitions.lean) (coefficient bounds, monotone real circuits, "explicit"), a page each. The last two rows of the table also use [Game.lean](LargeCoefficients/Game.lean), the definitions of Section 3. Besides Mathlib, they use these standard notions from the [shared library](../../000017-index-of-encryption-and-complexity-notes/lean/shared): `ProofSystems.CNF`, `.Derivation` and `.CuttingPlanes`, and `Complexity.Definitions.Circuit`, `.PolyTime`, `.Encoding` and `.TuringMachine`. That library's `polyTime_iff_tm2` shows that its polynomial time is the same as Mathlib's, and `ExplicitCNFs.tm2` applies this to the formulas. [Examples.lean](LargeCoefficients/Examples.lean) tests the definitions, and shows that the refutations, circuits and triangle-dags of the lower bounds exist.

## Where the steps are

[Adversary.lean](LargeCoefficients/Adversary.lean) and [ShortRefutation.lean](LargeCoefficients/ShortRefutation.lean) have the two halves of the argument, and are the places to start.

| Paper | Module | Names |
|-|-|-|
| Section 3.2, Lemma 3.2 | `Game.Instances` | `win_row`, `win_column`, `OneAhead.testBit` |
| Lemma 4.1 | `Adversary.SpreadRows` | `spread_rows` |
| Lemma 4.2 | `Adversary.Shifting` | `shifting_lemma` |
| Lemma 4.3 | `Adversary.DenseColumns` | `dense_columns` |
| Lemma 4.4 | `Adversary.SpreadLemma`, `Adversary.Extension` | `spread_lemma`, `Admissible.pr_not_grants_le` |
| Definition 4.5, Lemma 4.6, the shift | `Adversary.Safe` | `Safe`, `Rooted`, `Safe.bits_le`, `Safe.shift` |
| Lemma 4.7 | `Adversary.Extension` | `extension_lemma` |
| Proof of Theorem 3.4 | `Adversary` | `forgetting`, `many_values` |
| Section 5.1 | `Game.Circuit`, `Parameters` | `win_iff_le_value`, `standard_admissible`, `standard_le_R` |
| Definition 5.1 | `Formula`, `Game.Formula`, `Examples` | `formula`, `holds_formula`, `formula_says` |
| Proposition 5.2 | `SmallCoefficients` | `long_refutation` |
| Lemmas 5.3 and 5.4 | `ShortRefutation.Words`, `.Calculus` | `of_adder`, `of_cases`, in the rules `Derives`, which `Derives.exists_lines` turns into lists of lines |
| Proposition 5.5 | `ShortRefutation` | `short_refutation` |
| Proposition 5.6 | `RealCircuits`, `.Basic` | `exists_minMaxPlusCircuit`, `MinMaxPlusCircuit.monotoneReal`, `large_circuit` |
| Section 2.6 | `Optimality` | `exhaustive_refutation` |
| Polynomial time | `Explicit` | `Uniform.formula`, `Uniform.win` |
| The theorems | `Separation`, `Main` | `standard_separates` (Propositions 5.2 and 5.5 and Section 2.6, all for Ψ_w), and the statements above |

## Where Lean and the paper differ

- In Theorem 1.1, m is itself the number of clauses, and the number of variables is shown to be O(m). Part (a) and Section 2.6 bound the right sides of the lines as well as their coefficients.
- All lower bounds on refutations hold for semantic steps. These include the rule, common in the literature, that adds multiples of two lines in one step (`combination_is_semantic`).
- The size of a monotone real circuit counts the inputs that it reads, so the bound of Proposition 5.6 is 2^(w−3).
- The paper follows the adversary from the last node down. Lean runs the same argument as an induction from the leaves up.
- A set of rows counts as spread if some distribution on it is; the paper uses the uniform one.
- In the last layer, "s is the highest position at which p and q differ" is replaced by its consequence ⌊q/2ˢ⌋ = ⌊p/2ˢ⌋ + 1.
- The formula and its short refutation are given for any circuit of sums, minima and maxima. A minimum or maximum of r numbers takes r gates where r − 1 would do, and the formula has some variables that occur in no clause. The coefficients are bounded by 2^(2K+11), where the paper has 2^(2K).
- The refutation of Section 2.6 is obtained from a resolution refutation of width O(k). It has 2^(O(k log m)) lines where the paper has 2^(O(k)), and both are 2^(m^(1/10+o(1))).
- The formalization leaves out the estimate that the lower bound passes the number of clauses at about 2^130, and also the background results that the introduction cites.

To check these proofs, run `python3 check.py cutting-planes-need-large-coefficients` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
