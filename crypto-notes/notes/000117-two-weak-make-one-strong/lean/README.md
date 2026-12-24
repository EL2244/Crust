# The Lean proofs

This folder proves the theorems of both parts of the paper, with the paper's constants. It uses Lean 4.34.1 and Mathlib. Nothing is assumed beyond Lean's three standard axioms. The Aaronson–Ambainis conjecture is imported, with its proof, from the Lean of the companion note 000140. Here are Theorems 1.1(a) and 6.1:

```lean
def TwoWeakPermutations : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (μ₁ μ₂ : Law (Perm V)) (Q : ℕ) (ε : ℝ),
    SecureNonAdaptively inPlaceOracle Q ε μ₁ → SecureNonAdaptively inPlaceOracle Q ε μ₂ →
    Secure (fun π => withInverse (inPlaceOracle π)) Q (9 * Q * √ε) (cascade μ₁ μ₂)

def ProductOfUnitaries : Prop :=
  ∀ setting S (n m : ℕ → ℕ) (ε : ℕ → ℝ) (U : Family fun κ => Unitary (n κ)), Parameters n m ε →
    U.IsPseudorandom (unitaries S n) setting ε →
    (U.product m).IsPseudorandom (unitaries S n) setting fun κ => ε κ ^ m κ
```

## What to read

For Part I, read [`Definitions/Groups`](TwoWeak/Definitions/Groups.lean), [`Definitions/Statistical`](TwoWeak/Definitions/Statistical.lean) and [`Statements/Adaptive`](TwoWeak/Statements/Adaptive.lean). For Part II, read the rest of [`Definitions`](TwoWeak/Definitions) and [`Statements`](TwoWeak/Statements). That is about 720 lines in all. Compact groups, the unitary group, the Haar measure and integrals are Mathlib's. Finite probability, unitary representations, query algorithms, circuits, Turing machines and quantum polynomial time are defined in the shared library, chiefly in `Probability/Definitions`, `Quantum/Definitions/{States, Queries, Circuits, Efficient}` and `Cryptography/Definitions/Algorithms`.

[`Sanity`](TwoWeak/Sanity.lean) tests the definitions. The Haar measure is invariant on both sides, acceptance probabilities are integrable, the error of a circuit is polynomially related to its error in diamond norm, ordinary ciphers are efficient families, adaptive classical distinguishers are uniform ones and uniform ones are non-uniform. Every unitary has a circuit, so for functions and permutations, security against circuits of all sizes amounts to security in the sense of Part I with standard queries. The hypotheses can be met: a function that two adaptive queries detect meets that of Theorem 1.1(b), exact designs meet that of Theorem 1.1(c), and the concrete ones can be met in all three groups at every block length of two bits or more. The identity and the zero function are efficient, yet both fail the definitions of security.

## Where each result is proved

| Paper | Lean | File |
|-|-|-|
| Theorem 1.1(a), (b) | `two_weak_permutations`, `two_weak_functions` | `Adaptive/Finite` |
| Theorems 1.1(c) and 4.2, Corollary 4.6 | `two_weak_unitaries`, `two_weak_in_compact_groups`, `many_weak_factors` | `Adaptive/Compact` |
| Sections 2.2 and 2.3 | `non_adaptivity_is_a_symmetry`, `feedback_fails_the_test`, `attacks_on_the_cascade_pass_the_test` | `Adaptive/Symmetry` |
| Section 3 | `classical_security_is_not_enough`, `cascade_resists_standard_queries`, `many_weak_permutations` | `Examples/OneTimePad`, `Adaptive/Finite` |
| Lemmas 4.4 and 4.5 | `exists_commonRegister`, `distance_call_le` | `Adaptive/Isometry`, `Adaptive/Hybrid` |
| Section 5.1 | `one_factor_is_not_enough` | `Examples/SwapsZero` |
| Proposition 5.1 and its consequence | `standard_queries_are_not_enough`, `in_place_queries_are_needed` | `Examples/StandardQueries` |
| Theorem 6.1 and its consequence | `product_of_unitaries`, `weak_unitaries_suffice` | `Amplification` |
| Theorems 6.2 and 6.3, Proposition 8.10 | `whitened_xor`, `whitened_cascade`, `plain_cascade`, `advantages_multiply` | `Amplification` |
| Section 6.4: the bounds are tight | `product_of_unitaries_is_tight`, `whitened_xor_is_tight`, `whitened_cascade_is_tight`, `plain_cascade_is_tight` | `Tightness` |
| Lemma 8.4 | `IsTest.wire`, with `allowsWiring_…` for each group | `Circuits/Wiring`, `Circuits/Ciphers` |
| Lemma 8.5 | `IsNearTest.exists_truncation` | `Circuits/Repetition` |
| Theorem 8.6, and the bound for unitaries after Lemma 8.11 | `product_theorem`, `concrete_product_of_unitaries` | `Product/Concrete` |
| Lemma 8.8 | `exists_foolsDegree` | `Shuffle/Simulation` |
| Lemma 8.11 | `concentration_for_unitaries` | `Unitaries/Concentration` |
| Theorem 9.1 and Lemma 9.2 | `aaronson_ambainis`, `sqrt_variance_le_of_symmetric` | `Concentration/Symmetric` |
| Proposition 9.3 | `concentration_for_functions`, `concentration_for_permutations` | `Concentration/Offsets` |
| Theorem 10.1, also for unbounded distinguishers | `concrete_plain_cascade`, `statistical_plain_cascade` | `Cascade/Concrete` |
| Lemmas 10.3 and 10.4 | `hard_core_lemma`, `dense_product_mixes` | `Cascade/HardCore`, `Cascade/Mixing` |
| Proposition 10.5 | `one_classical_query_attains_the_bound` | `Cascade/Example` |

The idea of Part I is in `Adaptive/Equivariance` and `Adaptive/Hybrid` (the four experiments). That of Part II is in `Product/Scores` and `Cascade/TwoFactors`. The folders `Circuits`, `Programs` and `Uniform` build the reductions as actual circuits and programs, and can be skipped on a first reading.

## Where Lean and the paper differ

Three deep theorems that the paper cites are not needed here.

- **The Thorp shuffle** (Theorem 8.7) is replaced by a swap-or-not shuffle, whose mixing is proved in `Shuffle`.
- **Unitary designs** (Lemma 8.9) are avoided by a different uniform reduction, in `Product/Stability`, which never simulates a uniform oracle.
- **Concentration of measure on U(N)** is replaced by a Poincaré inequality, in `Unitaries/Poincare`, which is enough for Lemma 8.11.

The statements differ in small ways.

- The circuits of efficient families and uniform distinguishers consist of Clifford, Toffoli and T gates. An efficient family's circuits may leave garbage in their ancillas. The paper ignores their negligible error, but the proofs carry it through. Every conclusion of Section 6 also says that the new family is efficient in this sense.
- In the concrete theorems, a distinguisher's size counts all its qubits, and circuit size *c* allows *c* ancillas. The constant *C* absorbs both changes. A family may have any finitely supported distribution.
- The absolute constants are given as numbers. For these sizes, Theorem 8.6 holds with *C* = 10⁸, the bound in Proposition 9.3(b) is 60000 *Q*² *n*⁴/*N*<sup>1/3</sup>, and in Theorem 10.1, *S* = 10⁹ *k* (*s* + *Qmc* + 10⁹ *QQ′n*⁷). They are not small. For *n* = 128, the bound of Proposition 9.3(b) exceeds 1, and the last term of *S* is about 2¹¹⁰ *k*²*Q*². A cipher can meet the hypothesis of Theorem 10.1 only while *S* stays below the cost of Grover's search for its key, so at this block length a key of 128 bits is too short. The version for unbounded distinguishers has no such term.
- Section 6.4 calls ε efficiently computable if a polynomial-time machine finds it to within 2<sup>−*n*</sup>. A hypothesis of these four theorems is that a pseudorandom family exists, for the same block length, access model and setting.
- Theorem 6.3 does not need ε ≤ 1 − 1/poly.
- For the tightness of Theorems 6.1 and 6.2, the paper leaves the distinguishers to the reader. Here they are simple tests for the identity and the zero function, with classical queries in the case of functions and ciphers.
- Lemmas are stated in the form in which they are used, and each file says where its proof departs from the paper's. For example, Section 4 is proved for finitely supported laws and then carried over to measures, Proposition 5.1 hides its blocks with a simpler linear map, and Lemma 10.4 does without the trace method.

Not formalized are Theorem 8.7 and Lemma 8.9, the results quoted for comparison (the classical theorems, and the example of shallow designs in Section 3), and the remark that Theorem 6.1 also holds for non-adaptive queries alone.

To check these proofs, run `python3 check.py two-weak-make-one-strong` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
