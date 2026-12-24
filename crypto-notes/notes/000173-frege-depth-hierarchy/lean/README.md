# The depth hierarchy in Lean

The main results of *One More Level of Depth Can Shorten a Proof Exponentially* are proved here, for the paper's own proof systems and 3-CNFs. The project uses Lean 4.34.1 and Mathlib. Nothing is assumed, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Theorem | What it says |
|-|-|-|
| Theorem 1.1 | `depth_separation` | Some 3-CNFs of size *N* have LK refutations of size *N*<sup>*c*</sup> at depth *d*, and need 2^(*N*<sup>δ/*d*</sup>) at depth *d* − 1. |
| Theorem 1.2 | `fanIn_separation` | The same kind of gap separates bottom fan-in *k* + 1 from *k*. A Turing machine writes the 3-CNFs in polynomial time. |
| Corollary 15.5 | `res_separation` | Res(*k* + 1) is exponentially stronger than Res(*k*). |
| Theorem 16.1 | `frege_separation` | In every Frege system for 0, ¬ and ∨, depth *d* + *c* is exponentially stronger than depth *d*. |
| Theorem 7.1 | `theory_separation` | A ∀Σᵇ₁(α) sentence separates each Tⁱ₂(α) from the next. |
| Proposition 17.3, Theorem 17.5 | `search_separation` | The search problems of these theories form a strict hierarchy in the black-box model. |

## What to read

Read [the statements](DepthHierarchy/Statements.lean) and the three files of [definitions](DepthHierarchy/Definitions), about 360 lines in all. For Theorem 1.1, `SequentCalculus.lean` is enough. Its rules are those of the cedent calculus in Beckmann and Buss, [On transformations of constant depth propositional proofs](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/dLK_Correction/). The theories of arithmetic are sets of sentences in Mathlib's first-order logic. The definitions take `CNF`, `Derivation`, `Frege`, `FregeDepth` and `FregeComplete` from the shared library's `ProofSystems`, and `DecisionTree`, `TuringMachine`, `Encoding` and `PolyTime` from its `Complexity/Definitions`.

[Sanity.lean](DepthHierarchy/Sanity.lean) tests the definitions. It shows that LK at every depth, Res(*k*), and Frege systems from some depth on are sound and complete, so the lower bounds are about refutations that exist. It also shows that Frege systems exist, that Σᵇᵢ(α) has the right closure properties, that the theories are nested, that the first of them proves a local search problem total, and that every search problem reduces to itself. Finally, for a problem that is easy to check and provably total, it shows that trying all solutions is a reduction of complexity *a*<sup>O(1)</sup>. `Arithmetic/Semantics.lean` shows that the bounded quantifiers and the induction axioms mean what they should, and `Arithmetic/Standard.lean` that ℕ is a model of every theory.

[Variants.lean](DepthHierarchy/Variants.lean) extends the lower bound of Theorem 1.2 to other presentations of LK. It holds at the same depth when depth counts alternations, when gates are built by merging smaller ones, and when φ, ¬φ is an axiom for every formula (`Separates.merging`).

## Where the statements differ from the paper

- Lines and gates are lists, not sets, and the size of a CNF is the number of its literals. These choices affect only the constants.
- Where Sections 16 and 17 name the separating formulas, the statements say only that they exist, so that the reader need not check the construction. The forms with names are `Separates.frege` (with `exists_separates`), `exists_falseClauseProblem` and `no_short_reduction`.
- The machine of Theorem 1.2 reads *d*, *k* and *n*, and writes the variables, in unary.
- The theories are in Buss's original language, without the PV symbols that the paper adds for convenience. "Provable" is Mathlib's `T ⊨ᵇ φ`, which means "true in every model". Gödel's completeness theorem, which justifies this, is not formalized.
- Without PV symbols, a clause of η<sub>*d*</sub>(*a*) is coded by its three literals, and every number up to a bound gets a table. So the sentence of Proposition 17.3 speaks of a padded family, whose clauses `reading_eta` maps to those of η<sub>*d*</sub>(*a*).
- In a reduction the input of the target problem may depend on the oracle, as it does in a polynomial-time many-one reduction. In Definition 17.4 it is fixed, so the lower bound proved here is the stronger one.
- Corollary 17.7 restates the strict hierarchy in terms of Skelley and Thapen's complete problems GI<sub>*i*</sub>. We prove the hierarchy for the classes themselves, under decision tree reductions, and do not define those problems or polynomial-time reductions between them.

## Reading the proof

Start with `Formulas/Lift.lean`, which hides the variables in tables. `Main.lean` and `Arithmetic.lean` combine these steps into the theorems.

| Paper | File | Step |
|-|-|-|
| Lemmas 11.3(a), 13.1, 13.2, Proposition 13.3 | `UpperBound` | A wide term reads the hidden value (`upper_bound`). |
| Lemmas 12.4, 14.4, 14.2 | `Switching` | A narrow term misses a share (`exists_missing_share`). Without that share the uncolored rows are hidden (`hides_of_misses`, `pr_deep_of_misses`), so a narrow DNF collapses (`switching_lemma_few_shares`, `switching_lemma_many_shares`). |
| Lemma 15.2 | `Evaluation` | Undoing a lift turns one level into decision trees (`Evaluation.extend`). |
| Lemmas 11.3(b), 15.3, Proposition 15.4 | `Adversary`, `LowerBound` | The ordering principle can be defended against trees (`OP.consistent`, `separating_defensible`), and a short refutation would catch the defender (`Defensible.lk_lines`). |
| Section 11.1, Theorem 16.1 | `Simulation` | Res(*k*) and Frege systems imitate LK (`res_simulates`, `frege_simulates`). |
| Equation (12.3) | `Numbering` | The formulas are small and easy to write down (`exists_numbering`). |
| Lemma 17.2, Proposition 17.3 | `Arithmetic/Provable` | Each lift costs one level of induction (`Refutes.lift`, `refutes_eta`). |
| Theorem 17.5 | `Arithmetic/Unprovable` | One level less cannot find a false clause (`no_short_reduction`). |

The last step is proved differently. The paper invokes theorems of Pollett and of Buss and Krajíček; instead, we prove a witnessing theorem directly, by building a model of the theory inside an ultraproduct (`witnessing`).

To check these proofs, run `python3 check.py frege-depth-hierarchy` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
