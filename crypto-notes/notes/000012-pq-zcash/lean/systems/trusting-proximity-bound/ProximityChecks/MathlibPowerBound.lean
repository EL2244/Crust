import Mathlib
/-- The bound for powers, stated with Mathlib definitions only. Uniqueness included. -/
def PowerBoundStatement : Prop :=
  ∀ (B K : Type) [Field B] [Field K] [Finite K] [Algebra B K] (Dom : Finset B) (k r w A : ℕ),
    1 ≤ w → k + 2 * r + 1 ≤ A → k + 3 * r ≤ A →
    ∀ (Xb : Fin (r + 1) → Polynomial K), LinearIndependent K Xb → (∀ j, (Xb j).degree ≤ r) →
    ∀ (U₀ : B → K) (U : Fin w → B → B),
      ((Set.ncard {χ : (Fin (r + 1) → K × K) | ¬ ∀ g : Polynomial K, g.degree < ((k + r : ℕ) : WithBot ℕ) →
          ∀ S : Finset B, S ⊆ Dom → A ≤ S.card →
          (∀ x ∈ S, g.eval (algebraMap B K x) = U₀ x + ∑ i : Fin w,
            (∑ j, Polynomial.C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j).eval (algebraMap B K x) * algebraMap B K (U i x)) →
          ∃ (D : Polynomial B) (P : Fin w → Polynomial B),
            (D ≠ 0 ∧ D.degree ≤ r ∧ ∀ i, (P i).degree < ((k + r : ℕ) : WithBot ℕ) ∧ ∀ x ∈ S, D.eval x * U i x = (P i).eval x) ∧
            ∀ (D' : Polynomial B) (P' : Fin w → Polynomial B),
              (D' ≠ 0 ∧ D'.degree ≤ r ∧ ∀ i, (P' i).degree < ((k + r : ℕ) : WithBot ℕ) ∧ ∀ x ∈ S, D'.eval x * U i x = (P' i).eval x) →
              ∀ i, D * P' i = D' * P i} : ℕ) : ℚ) / ((Nat.card K : ℚ) ^ 2) ^ (r + 1)
        ≤ ((w : ℚ) / Nat.card K) ^ (r + 1) * (Dom.card.choose (k + 2 * r + 1) : ℚ) / ((A - r - 1).choose (k + r) : ℚ)
