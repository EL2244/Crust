import RigidMatrices.Halving.System

/-!
# What the algebra of a round provides

`FewClaims` is all that `Round/` knows of the curve and the rank-metric code. It corresponds to the paper's reduction of
the initial list to a short list of basic claims, with the bookkeeping of the decompositions left out.
-/

noncomputable section

namespace RigidMatrices

variable {K α : Type} [Field K] [Fintype K] {φ : Format}

/-- A condition on tables and matrices is in NP, when there are `O(log N)` places. -/
def ConditionInNP [Data α] (P : Condition K φ α) : Prop :=
  ∀ {Γ : Type} [Context Γ] {n : Γ → ℕ} {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)}
    {x : ∀ γ, α → Square (2 ^ logOrder γ) (Fin (n γ) → K)},
    PolyAccessible n → Logarithmic n → PolyAccessible T → PolyAccessible x → InNP fun γ => P (T γ) (x γ)

/-- Any number of instances of `P` reduce to `m` claims, with helpers that the oracle can find. -/
def ReducesToClaims [Data α] (Valid : ∀ ⦃N n : ℕ⦄, Tables K φ N n → Prop) (P : Condition K φ α) (m : ℕ) : Prop :=
  ∃ (helpers : ℕ) (Helped : Condition K φ (α ⊕ Fin helpers)), Batching Valid P Helped m ∧ ConditionInNP Helped

/-- There are tables, which the oracle can find, with which any number of equations of each kind reduce to `claims`
claims. -/
structure FewClaims (K : Type) [Field K] [Fintype K] where
  φ : Format
  /-- The tables with which the tests are sound and complete. -/
  Valid : ∀ ⦃N n : ℕ⦄, Tables K φ N n → Prop
  (c claims : ℕ)
  /-- At the order `N = s ^ 33` there are valid tables with `O(log N)` places, whose matrices are `s`-sparse. -/
  exists_valid : ∀ s, 0 < s → ∃ (n : ℕ) (T : Tables K φ (s ^ 33) n),
    0 < n ∧ n ≤ c * ((s ^ 33).log2 + 1) ∧ Valid T ∧ ∀ i, Sparse s (T.const i)
  valid_inNP : ∀ {Γ : Type} [Context Γ] {n : Γ → ℕ} {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)},
    PolyAccessible n → Logarithmic n → PolyAccessible T → InNP fun γ => Valid (T γ)
  lifts : ∀ {N n} {T : Tables K φ N n}, Valid T → T.Lifts
  sum : ReducesToClaims Valid IsSum claims
  product : ReducesToClaims Valid IsProduct claims
  member : ∀ code, ReducesToClaims Valid (IsMember code) claims

end RigidMatrices
