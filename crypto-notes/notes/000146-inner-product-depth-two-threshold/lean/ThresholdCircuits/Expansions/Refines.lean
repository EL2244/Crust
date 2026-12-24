import ThresholdCircuits.Expansions.Basic

/-!
# Refining an expansion

Each term of an expansion can be expanded again, and the new terms can then be regrouped in any way that respects their
counters. `Refines` names the result, so that one can speak of it without the expansion that came first.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {α O O' P : Type} [Fintype O] [Fintype O'] [Fintype P]

/-- The terms `val'` are obtained from the terms `val`, which have had `n` rounds, by `n'` more rounds. -/
def Refines (n n' : ℕ) (κ : O → Counters) (val : O → ℤ) (κ' : O' → Counters) (val' : O' → ℤ) (mass : ℝ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (κ₂ : O → M → Counters) (val₂ : O → M → ℤ) (μ : O → ℝ),
    (∀ o, Expands n' (val o) (κ₂ o) (val₂ o) (μ o)) ∧ ∑ o, μ o ≤ mass ∧
    ∀ φ : Counters → ℝ, (∀ k k' : Counters, (∀ i < n + n', k i = k' i) → φ k = φ k') →
      ∑ o, φ (κ' o) * val' o = ∑ o, ∑ m, φ (.append n (κ o) (κ₂ o m)) * val₂ o m

variable {n n' : ℕ} {κ : O → Counters} {val : O → ℤ} {κ' : O' → Counters} {val' : O' → ℤ} {κ₁ : P → Counters}
  {val₁ : P → ℤ} {μ μ' : ℝ}

/-- Regroup the new terms. -/
theorem Refines.regroup (h : Refines n n' κ val κ' val' μ) (hμ : μ ≤ μ')
    (e : ∀ φ : Counters → ℝ, (∀ k k' : Counters, (∀ i < n + n', k i = k' i) → φ k = φ k') →
      ∑ o, φ (κ₁ o) * val₁ o = ∑ o, φ (κ' o) * val' o) : Refines n n' κ val κ₁ val₁ μ' :=
  let ⟨M, _, κ₂, val₂, μ₂, expands, mass, same⟩ := h
  ⟨M, _, κ₂, val₂, μ₂, expands, mass.trans hμ, fun φ hφ => (e φ hφ).trans (same φ hφ)⟩

/-- Rename the old terms. -/
theorem Refines.equiv (h : Refines n n' κ val κ' val' μ) (e : P ≃ O) (hκ : ∀ o, κ₁ o = κ (e o))
    (hv : ∀ o, val₁ o = val (e o)) : Refines n n' κ₁ val₁ κ' val' μ :=
  let ⟨M, _, _, _, μ₂, expands, mass, same⟩ := h
  ⟨M, _, _, _, _, fun o => hv o ▸ expands (e o), (e.sum_comp μ₂).trans_le mass, fun φ hφ =>
    (same φ hφ).trans (Fintype.sum_equiv e _ _ fun o => by rw [hκ]).symm⟩

/-- Refining each family of terms of an expansion gives an expansion with more rounds. -/
theorem Expands.refine [Fintype α] {O O' : α → Type} [∀ i, Fintype (O i)] [∀ i, Fintype (O' i)] {a : ℤ}
    {κ : ∀ i, O i → Counters} {val : ∀ i, O i → ℤ} {κ' : ∀ i, O' i → Counters} {val' : ∀ i, O' i → ℤ}
    (h : Expands n a (fun o : Σ i, O i => κ o.1 o.2) (fun o => val o.1 o.2) 1)
    (h' : ∀ i, Refines n n' (κ i) (val i) (κ' i) (val' i) μ) (hμ : Fintype.card α * μ ≤ 1) :
    Expands (n + n') a (fun o : Σ i, O' i => κ' o.1 o.2) (fun o => val' o.1 o.2) 1 := by
  choose M _ κ₂ val₂ μ₂ expands mass same using h'
  refine (h.comp (fun o => expands o.1 o.2) ?_).regroup fun φ hφ => by simp only [Fintype.sum_sigma, same _ φ hφ]
  rw [Fintype.sum_sigma]
  exact (sum_le_sum fun i _ => mass i).trans (by simpa using hμ)

end ThresholdCircuits
