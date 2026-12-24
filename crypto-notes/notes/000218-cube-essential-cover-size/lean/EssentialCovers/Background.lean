import Mathlib
import Shared.LinearAlgebra.Permanent

/-! # General lemmas -/

open Finset

namespace EssentialCovers

variable {ι σ R : Type*}

/-! ## Pairs -/

theorem ceil_half (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 :=
  eq_of_forall_ge_iff fun m => by
    rw [Nat.ceil_le, div_le_iff₀ two_pos]
    norm_cast
    omega

theorem sum_range_two_mul [AddCommMonoid R] (f : ℕ → R) (r : ℕ) :
    ∑ i ∈ range (2 * r), f i = ∑ k ∈ range r, (f (2 * k) + f (2 * k + 1)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-! ## Matchings -/

/-- Hall's theorem, with `t` partners for each element of `C`. -/
theorem exists_multiple_matching [DecidableEq σ] (t : ℕ) (N : ι → Finset σ) {C : Finset ι}
    (hall : ∀ J ⊆ C, t * #J ≤ #(J.biUnion N)) : ∃ v : C × Fin t ↪ σ, ∀ p, v p ∈ N p.1 := by
  classical
  obtain ⟨v, injective, hv⟩ := (all_card_le_biUnion_card_iff_exists_injective fun p : C × Fin t => N p.1).1 fun S =>
    calc #S ≤ #(S.image Prod.fst ×ˢ (univ : Finset (Fin t))) :=
          card_le_card fun p hp => mem_product.2 ⟨mem_image_of_mem _ hp, mem_univ _⟩
      _ = t * #((S.image Prod.fst).image Subtype.val) := by
          rw [card_image_of_injective _ Subtype.val_injective, card_product, card_univ, Fintype.card_fin, mul_comm]
      _ ≤ #(((S.image Prod.fst).image Subtype.val).biUnion N) := hall _ (image_subset_iff.2 fun e _ => e.2)
      _ = _ := by rw [image_biUnion, image_biUnion]
  exact ⟨⟨v, injective⟩, hv⟩

/-- The case of one partner each. -/
theorem exists_matching [DecidableEq σ] (N : ι → Finset σ) {C : Finset ι} (hall : ∀ J ⊆ C, #J ≤ #(J.biUnion N)) :
    ∃ v : C ↪ σ, ∀ e : C, v e ∈ N e := by
  obtain ⟨v, hv⟩ := exists_multiple_matching 1 N (C := C) (by simpa using hall)
  exact ⟨⟨fun e => v (e, 0), fun _ _ h => congrArg Prod.fst (v.injective h)⟩, fun e => hv (e, 0)⟩

/-! ## Permanents -/

variable [Fintype ι] [DecidableEq ι]

/-- If no entry is negative, then nothing can cancel a positive diagonal. -/
theorem permanent_pos {A : Matrix ι ι ℝ} (nonneg : ∀ i j, 0 ≤ A i j) (diagonal : ∀ i, 0 < A i i) : 0 < A.permanent :=
  sum_pos' (fun _ _ => prod_nonneg fun _ _ => nonneg _ _) ⟨1, mem_univ _, prod_pos fun i _ => diagonal i⟩

/-- A nonzero permanent contains a nonzero permanent on any chosen rows. We expand along each of the other rows in turn, and keep
a nonzero term. -/
theorem exists_permanent_submatrix_ne_zero [CommSemiring R] {l : ℕ} {A : Matrix (Fin l) (Fin l) R} (h : A.permanent ≠ 0)
    {rows : ι → Fin l} (injective : rows.Injective) : ∃ cols : ι ↪ Fin l, (A.submatrix rows cols).permanent ≠ 0 := by
  induction l using Nat.strong_induction_on with | _ l ih =>
  by_cases surjective : rows.Surjective
  · let all := Equiv.ofBijective rows ⟨injective, surjective⟩
    exact ⟨all.toEmbedding, (A.permanent_submatrix_equiv all all).trans_ne h⟩
  obtain ⟨i, surplus⟩ : ∃ i, ∀ r, rows r ≠ i := by simpa [Function.Surjective] using surjective
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero i.pos.ne'
  obtain ⟨j, -, term⟩ := exists_ne_zero_of_sum_ne_zero (A.permanent_succ_row i ▸ h)
  choose rows' same using fun r => Fin.exists_succAbove_eq (surplus r)
  obtain rfl : i.succAbove ∘ rows' = rows := funext same
  obtain ⟨cols, nonzero⟩ := ih l l.lt_add_one (right_ne_zero_of_mul term) injective.of_comp
  exact ⟨⟨j.succAbove ∘ cols, Fin.succAbove_right_injective.comp cols.injective⟩, nonzero⟩

end EssentialCovers
