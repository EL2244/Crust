import RigidMatrices.Definitions

/-!
# The results of the paper

These are the two theorems and the corollary of the introduction, and the argument of Valiant on which the corollary
rests. All four are proved outright. `Coded F` is any way of naming the finitely many elements of the field.
-/

namespace RigidMatrices

open Complexity Filter Real

/-- **The main theorem.** Over every finite field, a deterministic polynomial-time algorithm with an NP oracle
constructs `n × n` matrices whose rank stays above `ε n` after any `n ^ 1.03` changes, for all large `n`. -/
def RigidAtLinearRank : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F], ∃ ε > (0 : ℝ), ∃ M : ∀ n, Square n F,
    ConstructibleWithNP M ∧ ∀ᶠ n in atTop, Rigid (M n) (ε * n) ((n : ℝ) ^ (1.03 : ℝ))

/-- **Valiant's argument.** If the rank stays above `r` after `n ^ a` changes, where `a > 1`, then linear circuits of
logarithmic depth have size `Ω(r log log n)`. So any rank `ω(n / log log n)` rules out linear size. -/
def ValiantsArgument : Prop :=
  ∀ (F : Type) [Field F] (M : ∀ n, Square n F) (r : ℕ → ℝ), ∀ a > (1 : ℝ),
    (∀ᶠ n in atTop, Rigid (M n) (r n) ((n : ℝ) ^ a)) → LogDepthNeedsSize M fun n => r n * logb 2 (logb 2 n)

/-- **The corollary.** For the matrices of the main theorem, linear circuits of logarithmic depth have size
`Ω(n log log n)`. -/
def CircuitLowerBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F], ∃ ε > (0 : ℝ), ∃ M : ∀ n, Square n F,
    ConstructibleWithNP M ∧ (∀ᶠ n in atTop, Rigid (M n) (ε * n) ((n : ℝ) ^ (1.03 : ℝ))) ∧
      LogDepthNeedsSize M fun n => n * logb 2 (logb 2 n)

/-- **The second theorem.** Over a prime field, another such algorithm reaches `n ^ (3/2 - o(1))` changes at rank
`n ^ (1 - o(1))`. On input `1 ^ n₀` it chooses the order `n` itself, between `n₀ ^ (1/3)` and `n₀`. -/
def RigidAtAlmostLinearRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ A : ℕ → Σ n, Square n (ZMod p), PolyTimeWithNP A ∧ ∀ᶠ n₀ : ℕ in atTop,
    let ⟨n, M⟩ := A n₀
    (n₀ : ℝ) ^ (1 / 3 : ℝ) < n ∧ n ≤ n₀ ∧
      Rigid M (n / 2 ^ (8 * √(logb 2 n))) ((n : ℝ) ^ (3 / 2 : ℝ) / 2 ^ (11 * √(logb 2 n)))

end RigidMatrices
