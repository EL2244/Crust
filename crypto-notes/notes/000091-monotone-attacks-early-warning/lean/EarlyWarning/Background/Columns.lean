import EarlyWarning.Background.RandomCode

/-! # Solving on `r` chosen columns -/

noncomputable section
namespace EarlyWarning
open Matrix

theorem solveOn_eq_zero {ι : Type} (H : Matrix Row ι 𝔽) {chosen : Row ↪ ι} (y : Syndrome) {i : ι} (h : i ∉ Set.range chosen) :
    solveOn H chosen y i = 0 := Function.extend_apply' _ _ _ h

/-- A vector that vanishes outside independent columns is recovered from its syndrome. -/
theorem solveOn_mulVec {ι : Type} [Fintype ι] {H : Matrix Row ι 𝔽} {chosen : Row ↪ ι} (independent : IsUnit (H.submatrix id chosen))
    {e : ι → 𝔽} (h : ∀ i ∉ Set.range chosen, e i = 0) : solveOn H chosen (H *ᵥ e) = e := funext fun i => by
  have restricted : H.submatrix id chosen *ᵥ (e ∘ chosen) = H *ᵥ e := funext fun r =>
    Fintype.sum_of_injective chosen chosen.injective _ _ (fun i hi => mul_eq_zero_of_right _ (h i hi)) fun _ => rfl
  by_cases hi : i ∈ Set.range chosen
  · obtain ⟨j, rfl⟩ := hi
    rw [solveOn, chosen.injective.extend_apply, ← restricted, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 independent), one_mulVec, Function.comp_apply]
  · rw [solveOn_eq_zero _ _ hi, h i hi]

theorem mulVec_solveOn {ι : Type} [Fintype ι] {H : Matrix Row ι 𝔽} {chosen : Row ↪ ι} (independent : IsUnit (H.submatrix id chosen))
    (y : Syndrome) : H *ᵥ solveOn H chosen y = y := by
  have restricted : H.submatrix id chosen *ᵥ (solveOn H chosen y ∘ chosen) = H *ᵥ solveOn H chosen y := funext fun r =>
    Fintype.sum_of_injective chosen chosen.injective _ _ (fun i hi => mul_eq_zero_of_right _ (solveOn_eq_zero H y hi)) fun _ => rfl
  rw [← restricted, solveOn, Function.extend_comp chosen.injective, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 independent), one_mulVec]

/-- A vector is the completion of any vector that agrees with it on the information set. -/
theorem eq_add_solveOn {ι : Type} [Fintype ι] {H : Matrix Row ι 𝔽} {chosen : Row ↪ ι} (independent : IsUnit (H.submatrix id chosen))
    {e u : ι → 𝔽} (h : ∀ i ∉ Set.range chosen, e i = u i) : e = u + solveOn H chosen (H *ᵥ e - H *ᵥ u) := by
  rw [← mulVec_sub, solveOn_mulVec (e := e - u) independent fun i hi => sub_eq_zero.2 (h i hi), add_sub_cancel]

/-- Any `r` columns are dependent with probability at most `1 / (q - 1)`. -/
theorem pr_independent (chosen : Row ↪ Position) : 1 - 1 / 65520 ≤ randomCode.pr fun H => IsUnit (H.submatrix id chosen) := by
  have same (H : ParityCheck) : LinearIndepOn 𝔽 H.col (Finset.univ.map chosen) ↔ IsUnit (H.submatrix id chosen) := by
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, linearIndepOn_range_iff chosen.injective]
    exact linearIndependent_cols_iff_isUnit (A := H.submatrix id chosen)
  have dependent := pr_dependent_le (Finset.univ.map chosen)
  rw [Finset.card_map, Finset.card_univ, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))),
    show (q - 1 : ℝ) = 65520 by norm_num [q_eq], Law.pr_not, Law.pr_congr _ same] at dependent
  linarith

end EarlyWarning
