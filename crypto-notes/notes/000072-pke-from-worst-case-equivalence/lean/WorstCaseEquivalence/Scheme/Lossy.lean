import WorstCaseEquivalence.Definitions
import Shared.Probability.Basic

/-! Lossy keys, and what it means to tell them from uniform ones. This is all that the reduction needs to know of the scheme. -/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Matrix Scheme

variable {n : ℕ}

theorem Scheme.lt_Q (n : ℕ) : 4 * n ^ 5 * w n + 2 < Q n := (Nat.find_spec (Nat.exists_infinite_primes _)).1

/-- Bertrand's postulate bounds the modulus. -/
theorem Scheme.Q_le (n : ℕ) : Q n ≤ 64 * n ^ 13 + 4 := by
  obtain ⟨p, prime, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * n ^ 5 * w n + 2) (by omega)
  exact (Nat.find_min' _ ⟨lt, prime⟩).trans (le.trans_eq (by rw [w]; ring))

/-- **Definition 6.2.** A vector `(x₁, x₂)` with `x₂ = Aᵀ x₁` modulo `Q`, whose entries are at most `2 n³` in absolute value. -/
structure IsSmallRelation (A : KeyMatrix n) (x : Fin (k n) ⊕ Fin (m n) → ℤ) : Prop where
  relation : ∀ j, (x (.inr j) : ZMod (Q n)) = ∑ i, A i j * x (.inl i)
  small : ∀ i, |x i| ≤ 2 * n ^ 3

/-- A matrix is lossy if it has `n²` linearly independent small relations. -/
def IsLossy (A : KeyMatrix n) : Prop :=
  ∃ x : Fin (n ^ 2) → Fin (k n) ⊕ Fin (m n) → ℤ, (∀ r, IsSmallRelation A (x r)) ∧ LinearIndependent ℤ x

/-- A randomized test on matrices. -/
abbrev Test (n : ℕ) : Type := KeyMatrix n → Law F2

/-- The test has a bias of nearly `ε` on a uniform matrix, and next to none on any lossy one. This follows from Lemma 6.3. -/
structure Separates (T : Test n) (ε : ℝ) : Prop where
  uniform : ε - 1 / 2 ^ (2 * n) ≤ |((unif (KeyMatrix n)).bind T).pr (· = 1) - 1 / 2|
  lossy : ∀ A, IsLossy A → |(T A).pr (· = 1) - 1 / 2| ≤ 1 / 2 ^ (2 * n)

end WorstCaseEquivalence
