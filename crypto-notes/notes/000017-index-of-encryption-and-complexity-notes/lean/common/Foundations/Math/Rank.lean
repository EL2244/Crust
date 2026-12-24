import Mathlib

/-! Refining a rank function on a finite set to a linear order. -/

noncomputable section

namespace Pke

/-- There is a numbering of the elements in which smaller rank gives a smaller number. -/
theorem exists_equivFin_lt_of_rank_lt {α : Type} [Fintype α] (rk : α → ℕ) :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ a b, rk a < rk b → e a < e b := by
  let f := rk ∘ (Fintype.equivFin α).symm
  refine ⟨(Fintype.equivFin α).trans (Tuple.sort f).symm, fun a b h => lt_of_not_ge fun le => h.not_ge ?_⟩
  simpa [f] using Tuple.monotone_sort f le

end Pke
