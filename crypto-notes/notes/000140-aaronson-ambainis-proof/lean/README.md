# The Lean proofs

This folder proves the Aaronson–Ambainis conjecture, the simulation conjecture, the polynomial compatibility conjecture and the other theorems of the paper, with the paper's exponents and constants. It uses Lean 4.34.1 and Mathlib, and nothing is assumed beyond Lean's three standard axioms. Here is the conjecture, in Mathlib's terms alone:

```lean
def booleanCube (n : ℕ) : Finset (Fin n → ℝ) := Fintype.piFinset fun _ => {0, 1}

def AaronsonAmbainisConjecture : Prop :=
  ∃ C : ℕ, ∀ (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) (ε : ℝ),
    1 ≤ d → p.totalDegree ≤ d → (∀ x ∈ booleanCube n, p.eval x ∈ Set.Icc 0 1) →
    0 < ε → ε ≤ 𝔼 x ∈ booleanCube n, (p.eval x - 𝔼 y ∈ booleanCube n, p.eval y) ^ 2 →
    ∃ i, (ε / d) ^ C ≤ 𝔼 x ∈ booleanCube n, (p.eval x - p.eval (update x i (1 - x i))) ^ 2
```

And here is Theorem 1.1:

```lean
def SimulationTheorem : Prop :=
  ∃ C : ℝ, ∀ (n T : ℕ) (A : QueryAlgorithm (Fin n × Bool) Bool) (ε δ : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
    ∃ g : Complexity.DecisionTree (Fin n) ℝ,
      g.depth ≤ C * T ^ 5 * Real.log (1 / δ) ^ 3 / ε ^ 3 ∧
      (unif (Fin n → Bool)).pr (fun x => ε < |A.acceptance (phaseOracle x) - g.eval x|) ≤ δ
```

## What to read

For the conjecture, read [`Statements/Conjecture.lean`](AaronsonAmbainis/Statements/Conjecture.lean), which imports only Mathlib. For Theorems 1.1 and 1.2, read [`Statements/Introduction.lean`](AaronsonAmbainis/Statements/Introduction.lean), which has 56 lines. Its probability distributions, decision trees and quantum query algorithms are the standard ones of the shared library. For everything else, read the folders [`Definitions`](AaronsonAmbainis/Definitions) and [`Statements`](AaronsonAmbainis/Statements), about 740 lines in all.

These rest on Mathlib and on short files of definitions in the shared library: `Probability/Definitions`, `Quantum/Definitions/{States, Mixed, Queries, Degree}`, `Complexity/Definitions/DecisionTree`, `Algebra/MvPolynomial/Defs` (the degree of a function of bits) and `Cryptography/Definitions/Queries` (classical oracle algorithms).

[`Sanity`](AaronsonAmbainis/Sanity) tests the definitions. The degree is that of a polynomial, Deutsch's algorithm works, the probabilities of a protocol add up to one, its parties can run any quantum query algorithm, examples meet the hypotheses of the main theorems, broken ones fail them, and the conclusions force queries where they should.

## Where each result is proved

| Paper | Lean | File |
|-|-|-|
| Theorem 1.1, also for random oracles | `simulation_theorem`, `random_oracle_simulation` | `Simulation` |
| Theorem 1.2, the conjecture as posed, Remark 6.3 | `influential_variable`, `aaronson_ambainis_conjecture`, `influential_coordinate` | `InfluentialVariable` |
| Lemma 4.2 | `certificate_from_degree` | `Certificates` |
| Lemmas 3.1 and 5.1, inequality (3.1) | `determinant_lemma`, `sum_distance_le_boundary` | `Determinant` |
| Lemma 6.2 | `FallsAndRises.one_level_strict` | `Concentration/OneLevel` |
| Theorem 6.1(a) | `variance_inequality`, `IsCertificate.weighted_changes_le`, `small_variance` | `Concentration/Variance` |
| Theorem 6.1(b), Proposition 7.3 | `thin_tails`, `thin_tails_from_squares` | `Concentration/Tails` |
| Lemma 7.4 | `spectral_sensitivity_acceptance` | `Simulation/Hybrid` |
| Theorem 7.1, Corollary 7.2 | `polynomial_simulation`, `quantum_simulation`, `simulation_on_product_spaces` | `Simulation/ProductSpaces` |
| Theorem 9.1, and its case of two functions | `separating_tree`, `separating_tree_in_few_rounds`, `separating_tree_for_subcubes`, `find_vanishing` | `DisjointSupports` |
| Corollary 9.2 | `nondeterministic_degree_bound`, `nondeterministic_le_rational`, `rational_degree_bound` | `RationalDegree` |
| Lemma 9.4 | `Compatibility.revealment` | `Compatibility/Revealment` |
| Proposition 9.3, the conjecture as posed | `polynomial_compatibility`, `polynomial_compatibility_for_measures`, `polynomial_compatibility_conjecture` | `Compatibility` |
| The comment after Corollary 9.2, and Remark 9.5 | `rational_degree_gap`, `incompatible_polynomials` | `Sharpness/Grid`, `Sharpness/Incompatible` |
| Theorem 10.1 | `cubic_eavesdropper`, `eavesdropper_in_few_rounds`, `eavesdropper_for_classical_alice` | `KeyAgreement` |
| Theorem 10.3 | `quantum_last_message` | `KeyAgreement` |

The main idea is in `Determinant` and `Concentration/OneLevel`, and the classical algorithm is `greedy` in `Simulation/Greedy`.

## Where Lean and the paper differ

- Coordinates need not have full support. Quantum registers have finite dimension.
- Who speaks next in a protocol may depend on the transcript. To count the queries of an execution, each party runs a counter (`Conversation.counted`), and it is enough to bound the queries in its circuits (`Protocol.queriesAtMost_of_circuits`). In Theorem 10.3 the last message may come from any channel and Alice's measurement may be any POVM, and the conclusion adds that the attack leaves the probability of each key unchanged.
- In Theorem 1.2 and Remark 6.3, one coordinate meets both bounds. Remark 9.5 has the explicit constant 80.
- Proposition 9.3 is stated for distributions of finite support, and again for random polynomials on any two probability spaces, with integrable influences. There the conclusion is a point at which each is nonzero with positive probability. The conjecture as posed is for the group with two elements and any two probability measures on the space of functions.
- Lemma 9.4 is proved for real-valued functions. Corollary 9.2 is stated for any polynomials that represent the function, whereas the paper uses those of least degree.
- The proofs follow the paper's, with changes that each file explains. One lowest monomial of the determinant stands in for its order, integrals over the level are finite sums, and mixed differences replace the Laplacians in Theorem 9.1.
- Not formalized are the examples that accompany the open problems of Section 8, the lower bounds quoted from other authors, the swap test example of Section 10.2, and the theorem of Chung, Lin and Mahmoody on commitments, whose hypothesis is Proposition 9.3. Time-lock puzzles are the case of one message in Theorem 10.1(b), and have no statement of their own.

To check these proofs, run `python3 check.py aaronson-ambainis-proof` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
