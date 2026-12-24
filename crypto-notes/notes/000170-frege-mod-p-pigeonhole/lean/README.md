# Counting modulo a prime and the pigeonhole principle, in Lean

This project proves all the paper's theorems and corollaries and its one proposition, for every prime and with the printed constants. It also proves three upper bounds that the paper mentions, which show that the main bound has the right form and that the systems for different primes are incomparable. It uses Lean 4.34.1 and Mathlib. Nothing is assumed, and the only axioms are Lean's three standard ones. Here is Theorem 1.1:

```lean
def PigeonholeLowerBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : System p) (d : ℕ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    F.NeedsSize (PHP (n + 1) n) d (2 ^ (c * (n : ℝ) ^ (ε p / (d + 1)))) ∧
    F.NeedsSize (FPHP (n + 1) n) d (2 ^ (c * (n : ℝ) ^ (ε p / (d + 1))))
```

To trust it, read [ProofSystem.lean](FregeModP/Definitions/ProofSystem.lean) and [Principles.lean](FregeModP/Definitions/Principles.lean), about 200 lines, and the shared library's `CNF` and `Derivation`. All the results are in [Statements.lean](FregeModP/Statements.lean). Some use the three other files of [Definitions](FregeModP/Definitions), or the shared library's `Multigraph` and `Tseitin.formula`. Every other notion is Mathlib's.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1 | `PigeonholeLowerBound` | `LowerBounds` |
| Size 2^(n^O(1/d)) is enough, without counting gates | `PigeonholeUpperBound` | `UpperBounds` |
| A bijection is easy to refute if p ∤ m − n | `OntoUpperBound` | `UpperBounds` |
| Section 6.1: the bound in the sequent calculus | `SequentLowerBound` | `SequentCalculus` |
| Theorem 7.2: a short refutation leaves few survivors | `SmallRank` | `SmallRank` |
| Theorem 8.1: the pigeons have many survivors | `LargeRank` | `Counting` |
| Theorem 11.1 and Corollary 11.2 | `ExplicitBound`, `AsymptoticBound` | `LowerBounds` |
| Theorem 11.3 | `OntoLowerBound` | `LowerBounds` |
| Corollaries 11.4 and 11.5 | `GrowingDepth`, `ManyPigeons` | `LowerBounds` |
| Proposition 11.6 | `SurplusMatters` | `Surplus` |
| Theorem 12.1 | `CountLowerBound` | `OtherModuli` |
| Short refutations with MOD_q gates, so the systems are incomparable | `CountUpperBound`, `Incomparable` | `UpperBounds`, `Incomparable` |
| Theorem 12.2, and its case q = 2 for the usual formula | `TseitinLowerBound`, `ParityTseitinLowerBound` | `OtherModuli` |

[Sanity.lean](FregeModP/Sanity.lean) and the files that it names test the definitions. Every Frege system of the shared library is a system in our sense. Shoenfield's is complete, and every complete system refutes exactly the unsatisfiable CNFs in constant depth. A complete system simulates every system of the same modulus, as in Reckhow's theorem. The formulas are unsatisfiable exactly when they should be, and the grid meets the hypotheses of Theorem 12.2 with a formula of linear size. The rank ρ is the dimension of the surviving fakes of Part I. Every board interprets its own bijection in degree 2, and the boards of Theorem 11.1 do not interpret the empty clause below degree 2^s. The sequent calculus is proved sound and complete in its own file.

## The proof

Start with [LowerBounds.lean](FregeModP/LowerBounds.lean), where the two halves meet. Each top-level file puts its steps together, and the folder of the same name has the details.

| Paper | Lean | File |
|:-|:-|:-|
| Lemma 7.3, and the union bound | `disjoint_events`, `union_bound` | `SmallRank/Ranks` |
| Lemma 7.4 | `one_gate` | `SmallRank/OneGate` |
| The identity (2.1) | `identity_of_refutation` | `SmallRank` |
| Lemma 8.3 | `good_matchings_span` | `Matchings` |
| Lemmas 9.1 and 9.2 | `exists_design`, `card_good_le_rank` | `Functionals` |
| Lemma 10.1 | `card_goodMatchings` | `Counting/RobinsonSchensted` |
| Lemma 10.2 | `overlap_ge` | `Counting/Overlap` |

## Where the Lean and the paper differ

- A refutation may reach the constant 0 on any line. The graphs of Theorem 12.2 may have loops and parallel edges.
- A small calculus of events that are ruled out takes the place of Lemma 7.5. It gives Theorem 7.2 with C = 6R + 6, where the paper's proof has R + 8.
- A lexicographic order takes the place of the weight of a matching, and the blocks of Section 9 are added one at a time.
- The Robinson–Schensted correspondence is constructed using growth diagrams. Lemma 10.2 works with the Plancherel measure directly and exchanges consecutive entries, whereas the paper moves letters in lattice words.
- All interpretations come from one lemma, `LocallyTrue.interprets`, which is the paper's argument for Tseitin formulas. For the pigeonhole and counting principles it gives degree 2 where the paper has 1.
- The paper does not prove the upper bounds. Lean gets the three in the first table, in every system whose rules are implicationally complete for formulas without MOD gates (`System.Complete`), by counting a table in two ways, in the Prover–Liar game of Pudlák and Buss. The same game simulates the sequent calculus.
- The sequent calculus uses Maciel and Pitassi's rules for ¬, ∧, ∨ and MOD. The arguments of a gate form a list, not a multiset as for Maciel and Pitassi, and an initial sequent reorders them.
- The remark on treewidth after Theorem 12.2, which adds the grid-minor theorem, is not stated. Nor are the special cases after Corollary 11.5, the numerical remark after Theorem 11.1, the short refutations of Tseitin formulas with MOD_q gates, the figures, or other cited results.

To check these proofs, run `python3 check.py frege-mod-p-pigeonhole` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
