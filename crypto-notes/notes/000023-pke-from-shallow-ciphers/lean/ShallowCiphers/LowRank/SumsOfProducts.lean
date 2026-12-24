import ShallowCiphers.Definitions

/-! # Rules for sums of products

More groups and more terms only make it easier to be a sum of products. -/

namespace ShallowCiphers

variable {μ T T' Λ Λ' : ℕ} {f : Table μ}

/-- The additional factors are 1. -/
theorem IsSumOfProducts.more_groups (low : IsSumOfProducts T Λ f) (le : T ≤ T') : IsSumOfProducts T' Λ f := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  intro group disjoint
  obtain ⟨h, ignores, sum⟩ := low (fun i => group (i.castAdd extra)) (disjoint.comp_of_injective (Fin.castAdd_injective ..))
  refine ⟨fun j => Fin.append (h j) fun _ _ => 1, fun j i => ?_, fun x => by simp [sum, Fin.prod_univ_add]⟩
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using ignores j i
  | right i => simp [DependsOn]

/-- The additional products are 0. -/
theorem IsSumOfProducts.more_terms (low : IsSumOfProducts T Λ f) (pos : 0 < T) (le : Λ ≤ Λ') : IsSumOfProducts T Λ' f := by
  obtain ⟨extra, terms⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right two_pos le)
  intro group disjoint
  obtain ⟨h, ignores, sum⟩ := low group disjoint
  rw [terms]
  refine ⟨Fin.append h fun _ _ _ => 0, fun j i => ?_, fun x => by simp [sum, Fin.sum_univ_add, pos.ne']⟩
  cases j using Fin.addCases with
  | left j => simpa only [Fin.append_left] using ignores j i
  | right j => simp [DependsOn]

end ShallowCiphers
