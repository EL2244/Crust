import ThreeXors.ThreeObjects.InvertingToDistinguishing.GeneratorAndHintProblem
import ThreeXors.ThreeObjects.MatrixAndFunction.LocalityGivesMatrix

/-! # What the proof needs from the function

Goldreich's function enters the security proof only through three secret-key objects: a pseudorandom lookup matrix, a
weak pseudorandom function of small depth, and a hard hint problem. Locality gives the first two, and random positions
give the third. After this file the function plays no further role.

The steps are stated at fixed lengths. `Inv P u M S` says that M outputs on a key of 2^u bits are one-way against size
S. `PseudorandomOutputs P u M S ε` says that they are pseudorandom, and `PseudorandomOutputSums P u c M S ε` says the
same of the sum of c copies of P. These and `Lock` and `Hard` are defined in
`ThreeObjects/InvertingToDistinguishing/RandomLocalFunctions`. -/
open scoped Classical

namespace ThreeObjects
open Pke AnyPredicate

/-! ## Locality gives the matrix and the function -/

/-- **From inverting to distinguishing** (Theorem 15.3). If P is balanced and one-way, then the sum of 60d copies of P
is pseudorandom, with 4d in place of d and any constant advantage 1/e. A distinguisher predicts a sum slightly better
than chance. By the XOR lemma it then predicts a single output of P much better, and each key bit receives enough votes.
One-wayness is used for a key that is longer by a constant factor. -/
theorem inverting_to_distinguishing : ∃ C, ∀ k d e, 0 < d → 0 < e → ∃ N, ∀ u ≥ N, ∀ (P : V k → F2) (i : ℕ),
    BalancedPredicate P →
    AnyPredicate.Inv P (u + (e + 5)) (2 ^ (u + (e + 5) + (u + (e + 5)) / d)) (2 ^ (i + C * u)) →
    PseudorandomOutputSums P u (60 * d) (2 ^ (u + u / (4 * d))) (2 ^ i) (1 / e) :=
  one_way_gives_pseudorandom_sums
    (hidden_key_gives_pseudorandom_sums bias_bounds votes_recover_key candidate_has_small_circuit) sorting_by_blocks

open Pke.LocalGenerators Pke.LookupMatrices Pke.WeakPrfs.Lin in
/-- **The lookup matrix and the shallow function** (a form of Theorem 17.2). Compose a k-local generator with itself
until it stretches N = 2^z bits to 2^(4n + 3) bits, where 4n + 3 ≤ 2^e z, and add independent copies. Each output is
then a sum of functions of at most 2^(x e) lookups, and has multiplicative depth at most x (e + 1). The exponent x
depends only on k and d. -/
theorem matrix_and_function : ∀ k d, 0 < d → ∃ x, 0 < x ∧ ∀ e c, ∃ F z₀, ∀ z ≥ z₀, ∀ n L,
    z ≤ n → 4 * n + 3 ≤ 2 ^ e * z → 16 * (L + F * n) ≤ 2 ^ z →
    (∀ u, z ≤ u → u ≤ 4 * n + 3 →
      ∃ p, HasLocalGenerator k u (u + u / d) p (2 ^ (F * (L + n))) (2 ^ (c * u)) (1 / (x * (e + 1) : ℕ))) →
    (∃ K ≤ 2 ^ (x * e), HasLookupMatrix n K z z z L) ∧ ∃ D ≤ x * (e + 1), HasWeakPrf n (x * (e + 1) * z) D L :=
  locality_gives_matrix

/-! ## Random positions give a hard hint problem -/

/-- **Labels from Goldreich's function** (Lemma 16.3). A secret coin chooses between two neighboring positions of the
key. If the key has the same bit at both, the coin has no effect; if not, it is a one-time pad for an output that
depends on this bit. The hypothesis `HiddenGivenSortedOutputs` says that the key stays hidden given G samples for each
position, and Q is the predicate with one argument singled out. The conclusion `Lock n J T s` gives a random circuit of
size T, with n hidden bits and labels whose bits are indexed by J. No circuit of size s finds all its hidden bits with
probability above 3/4. -/
theorem labels : ∃ c, ∀ (J : Type) [Fintype J] (u k g B G s τ : ℕ) (Q : V k → F2 → F2) (w : V k), Q w 0 ≠ Q w 1 →
    7 ≤ u → u ≤ τ → k ≤ τ → 2 ^ u * G ≤ 2 ^ τ → 4 * Fintype.card J * g ≤ G → 4 ^ k * B ≤ g →
    32 * (2 ^ u * Fintype.card J) ≤ 2 ^ B →
    HiddenGivenSortedOutputs Q u G 1 (2 * s + 2 ^ (c * τ + c)) → Lock (2 ^ u) J (2 ^ (c * τ + c)) s :=
  neighbors_give_labels bias_bounds

/-- **One hard bit** (a form of Lemma 16.4). The XOR of hidden bits from many independent instances cannot be guessed
with advantage 2^-E (`Hard`). Half of each label is spent on giving this XOR labels of its own. -/
theorem one_hard_bit : ∃ c, ∀ n m T τ E K : ℕ, n ≤ 2 ^ τ → m ≤ 2 ^ τ → E ≤ 2 ^ τ → T ≤ 2 ^ τ → 7 * E + c * τ + c ≤ K →
    Lock n (Fin m ⊕ Fin m) T (2 ^ K) → Hard m (2 ^ (c * τ + c)) E :=
  labels_give_hard_bit

/-- **The hint problem is hard** (a form of Theorem 16.1). If P is one-way and P' is pseudorandom for keys of 2^z bits
and more, then circuits of size 2^κ do not solve the hint problem with 2^y hidden bits. Sort the samples by one
position, make labels, amplify to one hard bit, and lengthen the labels with P'. A circuit that solved every instance of
the hint problem would solve this random one. -/
theorem hint_problem_is_hard : ∀ k k' d d', 0 < d → 0 < d' → ∃ F z₀, 0 < F ∧
    ∀ (P : V k → F2) (P' : V k' → F2) (z y κ : ℕ), z₀ ≤ z → F * z ≤ y → 32 * (κ + y) ≤ 2 ^ z →
    (∀ u, z ≤ u → AnyPredicate.Inv P u (2 ^ (u + u / d)) (2 ^ (32 * (κ + y))) ∧
      PseudorandomOutputs P' u (2 ^ (u + u / d')) (2 ^ (32 * (κ + y))) (1 / 4)) →
    ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ) :=
  hint_problem_hard_at_fixed_sizes sorting_by_one_position labels one_hard_bit outputs_give_strong_generator
    pseudorandom_outputs_monotone

/-! ## The asymptotic form -/

/-- Against polynomial size and against subexponential size, a balanced one-way predicate gives a local generator and a
hard hint problem (a form of Corollaries 15.5(a) and 16.7). The remaining arguments translate between the working
definitions and those used above. -/
theorem generator_and_hint_problem : OneWayGivesGenerator :=
  generator_and_hint_of_pseudorandom (pseudorandom_and_hint_of_reductions inverting_to_distinguishing
    sum_is_one_predicate hint_problem_is_hard one_way_from_strings pseudorandom_to_strings balanced_from_counting)
    goldreich_is_local_generator

end ThreeObjects
