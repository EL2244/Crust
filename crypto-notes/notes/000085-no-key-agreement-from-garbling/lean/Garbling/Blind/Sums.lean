import Mathlib

/-! # A sum of natural numbers only grows if some terms are counted twice -/

namespace Garbling.Blind

variable {ι κ : Type} [DecidableEq ι]

theorem sum_union_le (s t : Finset ι) (f : ι → ℕ) : ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i :=
  le_self_add.trans_eq Finset.sum_union_inter

theorem sum_biUnion_le (s : Finset κ) (t : κ → Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s.biUnion t, f i ≤ ∑ k ∈ s, ∑ i ∈ t k, f i := by
  rw [← Finset.sup_eq_biUnion]
  exact s.apply_sup_le_sum (f := fun u : Finset ι => ∑ i ∈ u, f i) rfl (sum_union_le _ _ f)

theorem sum_toFinset_le (l : List ι) (f : ι → ℕ) : ∑ i ∈ l.toFinset, f i ≤ (l.map f).sum :=
  (l.dedup_sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _

end Garbling.Blind
