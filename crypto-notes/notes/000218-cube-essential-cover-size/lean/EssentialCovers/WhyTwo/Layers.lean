import EssentialCovers.Basic

/-!
# The layers of the cube (Sections 3.1 and 3.3)

The equations `y 0 + ⋯ + y (n - 1) = c`, for `c = 0, …, n`, are an essential cover over any field. Over the reals there are `n + 1` of
them, which meets Saxton's bound. Modulo `p`, at most `p` of them are different.
-/

noncomputable section

open Finset

namespace EssentialCovers

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- One equation for each possible sum of the bits. -/
def layers : Finset (Equation K n) := (range (n + 1)).image fun c : ℕ => sumEquation (c : K)

theorem isEssentialCover_layers (hn : 1 ≤ n) : IsEssentialCover (layers K n) where
  hyperplanes := forall_mem_image.2 fun _ _ => ⟨⟨0, hn⟩, one_ne_zero⟩
  isCover y vertex := by
    classical
    refine ⟨sumEquation #{i | y i = 1}, mem_image_of_mem _ (mem_range_succ_iff.2 ?_), ?_⟩
    · exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    · rw [holds_sumEquation, ← sum_boole]
      exact sum_congr rfl fun i _ => by obtain h | h := vertex i <;> simp [h]
  irredundant := irredundant_of_own_vertices <| forall_mem_image.2 fun c hc => by
    obtain ⟨ones, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := c)
      (by simpa using mem_range_succ_iff.1 hc)
    exact ⟨_, indicator_mem_cube (· ∈ ones), forall_mem_image.2 fun c _ holds => by simp [← holds_sumEquation.1 holds]⟩
  every_variable _ := ⟨_, mem_image_of_mem _ (self_mem_range_succ n), one_ne_zero⟩

theorem sumEquation_injective : Function.Injective (sumEquation : K → Equation K n) := fun _ _ => congrArg Equation.rhs

theorem card_layers [CharZero K] : #(layers K n) = n + 1 :=
  (card_image_of_injective _ (sumEquation_injective.comp Nat.cast_injective)).trans (card_range _)

theorem layers_nonneg : ∀ e ∈ layers ℝ n, ∀ i, 0 ≤ e.coeff i := forall_mem_image.2 fun _ _ _ => zero_le_one

/-- The layers meet the condition of Sauermann and Xu, because each of them involves every variable. -/
theorem layers_nondegenerate (hn : 1 ≤ n) : ∀ y ∈ cube K n, ∀ i, ∃ e ∈ layers K n, e.Holds y ∧ e.coeff i ≠ 0 := by
  intro y vertex i
  obtain ⟨e, he, holds⟩ := (isEssentialCover_layers hn).isCover y vertex
  obtain ⟨c, -, rfl⟩ := mem_image.1 he
  exact ⟨_, he, holds, one_ne_zero⟩

/-- Once `n ≥ p - 1`, there is one layer for each residue. -/
theorem layers_zmod {p : ℕ} [Fact p.Prime] (hn : p - 1 ≤ n) : layers (ZMod p) n = univ.image sumEquation := by
  refine Subset.antisymm (image_subset_iff.2 fun _ _ => mem_image_of_mem _ (mem_univ _)) (image_subset_iff.2 fun c _ => ?_)
  exact mem_image.2 ⟨c.val, mem_range.2 (by have := c.val_lt; omega), by rw [ZMod.natCast_zmod_val]⟩

end EssentialCovers
