# The Lean proof

The files in this folder prove the theorems of [the paper](../random-3cnf-hard-for-res-parity.pdf). Random formulas need exponential size in resolution over parities, up to nearly *n*<sup>*k*−1</sup> clauses; resolution width lifts to size; and finding short refutations is NP-hard. The proofs are written in Lean 4.34.1 with Mathlib, without any assumptions. The shared library proves the Alekhnovich–Razborov degree bound, the width of Tseitin formulas and the Cook–Levin theorem, while Rado's theorem and swap rounding are proved in `Matroids/`. The case in the title reads:

```lean
def NearlyQuadratic : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ →
    AlmostAll 3 (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) fun n Φ =>
      ¬Φ.Satisfiable ∧ NeedsSize Φ.toLinear (2 ^ (n : ℝ) ^ (ε / 10 - δ))
```

## What you must read to trust it

`DenseCNF/Statements.lean` and `DenseCNF/Definitions.lean` are about 240 lines together. Besides Mathlib, they use the shared library's short definitions in `ProofSystems` (`CNF`, `Derivation`, `Resolution`, `ParityResolution`, `RandomCNF`, `Expansion`, and `Algebraic` for Nullstellensatz). As in Definition 7.1, a line may be any consequence of two earlier lines, and size counts lines. The statements on proof search also use its Turing machines, P and NP, in `Complexity/Definitions`. Theorem 8.3, Proposition 11.1, Theorem 11.5 and the lemmas are stated in the files that prove them, using the definitions in those files, in `Spaces` and `Lines`, and the finite probability laws of the shared library.

The first three statements test the setting: the system is sound and complete, it simulates Gaussian elimination, and the random formulas really are unsatisfiable. The last one tests the notion of proof search: the system is automatable if P = NP. `DenseCNF/Sanity.lean` tests the note's own definitions. Unsatisfiable formulas meet the hypotheses on expansion, on width and on adversaries. Forced answers give no adversary, and the majority of three bits gives no balance. Without a gadget Theorem 5.1 fails, since Tseitin formulas need large width and have refutations of linear size.

## Where things are

| Paper | Statement or lemma | Proof |
|-|-|-|
| Theorem 1.1 | `RandomFormulas`, `NearlyQuadratic` | `Random` |
| The upper bound quoted in Section 1 | `UpperBound`, `EasyAtThreshold` | `UpperBound` |
| Theorem 5.1 | `Lifting`, `SmallLifts` | `Lifting` |
| Theorems 6.1, 12.3 | `ConstantDensity`, `ExpandingOnLinearSets` | `ConstantDensity` |
| Theorem 8.3 | `Adversary.size_depth`; at any depth `Adversary.needsSize`, and for resolution `Adversary.le_length_of_clauses`, `Adversary.needsResolutionSize` | `Criterion` |
| Lemmas 7.2, 8.5, 8.6, 8.7, 8.8 | `exists_question`, `exists_unguessed_answers`, `exists_popular_batch`, `playsStretch`, `exists_forced` and `Forced.*` | `Criterion/` |
| Theorems 9.1, 9.4 | `ExpandingFormulas`, `ExpandingRank` | `Expansion` |
| The adversaries of Section 9.1 | `exists_adversary_of_expansion`, `exists_resolution_adversary` | `Expansion` |
| Lemmas 9.2, 9.3 | `exists_spread_assignment`, `exists_spread_solution` | `WellSpread/Ordinary`, `WellSpread` |
| Lemmas 10.1, 10.2 | `exists_random_base`, `exists_vertex` | `Matroids/SwapRounding`, `WellSpread/Vertex` |
| Inequalities (10.2), (10.3) | `leadingForest`, `dim_leading_sup_le` | `WellSpread/LeadingTerms` |
| Lemma 10.3 | `Pointers.card_le`, `exists_exchanges` | `WellSpread/Paths` |
| The count of pivots in Section 10.3 | `exists_random_transversal` | `WellSpread/Pivots` |
| Lemma 11.4 | `stifling_majority`, `selected_stifling` | `Lifting/Majority`, `ProofSearch/Selector` |
| Proposition 11.1, Theorem 11.5 | `Strategy.adversary`, `Strategy.needsSize`, `Extendible.needsSize` | `Lifting/` |
| Theorem 11.2, Corollary 11.6 | `Pigeonhole`, `NullstellensatzSeparation` | `Lifting` |
| Theorem 11.7 and its consequences | `ProofSearch`, `HardToApproximate`, `NotAutomatable` | `ProofSearch` |
| The converse, which is not in the paper | `AutomatableOtherwise` | `ProofSearch/Converse` |
| Theorem 12.1 | `PolynomialCalculus.linear_degree`, `not_derives_one` | the shared library |
| Lemma 12.2 | `exists_low_degree` | `ConstantDensity/Multiplier` |
| The three steps of Theorem 12.3 | `exists_closed`, `le_card_dispensableSets`, `Dispensable.high_degree` | `ConstantDensity/Dispensable` |

For the paper's main idea, read `Criterion`, then `Criterion/Walk`, then `Expansion`.

## Where Lean and paper differ

- **Edmonds's theorems are not used.** Rado's theorem shows that the polytope of Section 10.2 is not empty, and the swaps of Lemma 10.1 are made directly on a point of the matroid polytope. For Lemma 9.2 they are made in the dual matroid, on the variables left to coins.
- Lemma 10.2 is proved for one vertex of the polytope and one chain of tight sets, which is all that Lemma 9.3 needs. A forest is a graph in which any *j* ≥ 1 edges have more than *j* ends. Lean then directs the edges so that each node has at most one parent, and shows that every path ends by the count of weight that proves Lemma 10.3.
- The bounds for plain resolution in Theorems 1.1 and 9.1 are deduced from those over parities, since its refutations are also refutations over parities.
- In the proof of Theorem 12.3, the paper chooses the clauses, but Lean chooses the variables to set aside and takes the clauses that lie within them. Lean also gets *d* from an explicit degree bound.
- In Proposition 11.1 and Theorem 11.5, all blocks have the same size. The formula of Theorem 11.7 is modified to match, with a string of *n* bits at every node. The blocks are drawn one by one (`CanDraw`), which the printed hypothesis allows (`canDraw_of_law`).
- `Automatable` measures the shortest refutation in bits instead of lines, which makes `NotAutomatable` stronger and its converse weaker. Variables are numbered in unary.
- The tree-like upper bound is proved from 2<sup>*k*</sup>*n* clauses on. Other background that the paper quotes, and the remarks that an inference can be checked and its question found in polynomial time (Lemma 7.2), are not formalized.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py random-3cnf-hard-for-res-parity` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
