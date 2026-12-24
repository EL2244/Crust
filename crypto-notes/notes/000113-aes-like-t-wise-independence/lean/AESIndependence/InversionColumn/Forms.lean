import AESIndependence.InversionColumn.OneEquation
import AESIndependence.InversionColumn.Torus

/-!
# The torus gives almost every linear form

After a linear map `g`, the quadratic additions are those of the linear form `x ↦ g x o`. Nothing else about `g`
matters. The `(q - 1) ^ a` elements of the torus give distinct forms, and there are only `q ^ a` forms. So a uniform
element of the torus is nearly as good as a uniform linear map.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Finset Function

variable {F E : Type} [Field F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℕ} {o : Fin a}
  {M : (Fin a → F) ≃+ (Fin a → F)}

variable (F) in
/-- The linear maps that leave word `o` unchanged. -/
private abbrev Keeps (o : Fin a) : Type := {h : fieldLinearGroup F a // ∀ x, h.1 x o = x o}

private theorem torus_forms_distinct (linear : IsFieldLinear M) (mds : IsMDS M) {c d : Fin a → Fˣ}
    (same : ∀ x, torusElement M c x o = torusElement M d x o) : c = d := funext fun j => Units.ext <| by
  have h := same (M.symm (Pi.single j 1))
  rw [torusElement_apply, torusElement_apply, M.apply_symm_apply, symm_apply_eq_sum linear,
    symm_apply_eq_sum linear fun i => d i * _] at h
  simpa [Pi.single_apply, symm_entry_ne_zero mds] using h

variable [Fintype F]

private theorem card_fieldLinearGroup_le (o : Fin a) :
    Nat.card (fieldLinearGroup F a) ≤ Nat.card (Keeps F o) * Fintype.card F ^ a := by
  let form (g : fieldLinearGroup F a) (i : Fin a) : F := g.1 (Pi.single i 1) o
  have value (g : fieldLinearGroup F a) (x) : g.1 x o = ∑ i, x i * form g i := by
    obtain ⟨_, L, rfl⟩ := g
    show L x o = ∑ i, x i * L (Pi.single i 1) o
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have onto : Surjective fun p : Keeps F o × (Fin a → F) => p.1.1 * invFun form p.2 := fun g => by
    refine ⟨(⟨g * (invFun form (form g))⁻¹, fun x => ?_⟩, form g), inv_mul_cancel_right _ _⟩
    show g.1 ((invFun form (form g)).1.symm x) o = x o
    conv_rhs => rw [← (invFun form (form g)).1.apply_symm_apply x, value, invFun_eq (f := form) ⟨g, rfl⟩]
    exact value _ _
  simpa [Nat.card_prod] using Nat.card_le_card_of_surjective _ onto

variable [CharP F 2] (ρ : OrthRep (Perm (Fin a → F)) E)

private theorem sq_norm_avg_le_of_keeps (h : Keeps F o) (f : E) :
    ‖ρ.avg (quadraticAdditions F o) f‖ ^ 2 ≤ ‖ρ.avg (quadraticAdditions F o) (ρ h.1 f)‖ ^ 2 := by
  obtain ⟨⟨_, L, rfl⟩, keeps : ∀ x, L x o = x o⟩ := h
  let clear : (Fin a → F) →+ Fin a → F := .mk' (fun v j => if j = o then 0 else v j) fun _ _ => funext fun j => by
    by_cases hj : j = o <;> simp [hj]
  have hclear (v j) : clear v j = if j = o then 0 else v j := rfl
  have value (k : F → Fin a → F) (x) : additions o k x = x + clear (k (x o)) := funext fun j => by
    by_cases hj : j = o <;> simp [additions_apply, hclear, hj]
  have cleared (v) : clear (L.symm (clear v)) = L.symm (clear v) := funext fun j => by
    rw [hclear, ite_eq_right_iff]
    rintro rfl
    rw [← keeps (L.symm _), L.apply_symm_apply, hclear, ite_eq_left rfl]
  rw [quadraticAdditions, avg_span_map ρ (additions o) (fun k z => L.symm (clear (k z))) fun k => Equiv.ext fun x => ?_,
    ρ.norm_map]
  · refine ρ.sq_norm_avg_anti (span_mono ?_) f
    rintro _ ⟨k, hk, rfl⟩
    exact mem_quadratic.2 (((mem_quadratic.1 hk).map clear).map L.symm.toAddMonoidHom)
  · show additions o k (L x) = L (additions o _ x)
    rw [value, value, keeps, cleared, map_add, L.apply_symm_apply]

/-- Step 1 of **Lemma 12.3.** -/
theorem sq_norm_avg_quadratic_le_ex (linear : IsFieldLinear M) (mds : IsMDS M) (o : Fin a) {f : E}
    (fixed : ρ.Fixed (torus M) f) : ‖ρ.avg (quadraticAdditions F o) f‖ ^ 2 ≤
      (Fintype.card F / (Fintype.card F - 1)) ^ a *
        (unif (fieldLinearGroup F a)).ex fun g => ‖ρ.avg (quadraticAdditions F o) (ρ g f)‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite (fieldLinearGroup F a)
  let w (g : fieldLinearGroup F a) := ‖ρ.avg (quadraticAdditions F o) (ρ g f)‖ ^ 2
  let product (p : Keeps F o × (Fin a → Fˣ)) : fieldLinearGroup F a := p.1.1 * ⟨_, torusElement_linear linear p.2⟩
  have distinct : Injective product := by
    rintro ⟨h, c⟩ ⟨k, d⟩ eq
    obtain rfl : c = d := torus_forms_distinct linear mds fun x =>
      (h.2 _).symm.trans ((congrArg (fun g : fieldLinearGroup F a => g.1 x o) eq).trans (k.2 _))
    exact Prod.ext (Subtype.ext (mul_right_cancel eq)) rfl
  have cosets : ∑ _p : Keeps F o × (Fin a → Fˣ), ‖ρ.avg (quadraticAdditions F o) f‖ ^ 2 ≤ ∑ g, w g := calc
    _ ≤ ∑ p, w (product p) := sum_le_sum fun p _ => by
        simpa only [w, product, Subgroup.coe_mul, ρ.mul_apply, fixed _ (torusElement_mem _)] using
          sq_norm_avg_le_of_keeps ρ p.1 f
    _ ≤ _ := (sum_map univ ⟨product, distinct⟩ w).symm.trans_le
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
  have count : (Fintype.card (fieldLinearGroup F a) : ℝ) ≤ Fintype.card (Keeps F o) * Fintype.card F ^ a := by
    have h := card_fieldLinearGroup_le (F := F) o
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have some : (0 : ℝ) < Fintype.card (Keeps F o) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨1, fun _ => rfl⟩)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, card_units_real, sum_eq_card_mul_ex_unif] at cosets
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)) a)]
  refine le_of_mul_le_mul_left ?_ some
  linarith [mul_le_mul_of_nonneg_right count ((unif _).ex_nonneg w fun _ => sq_nonneg _)]

end AESIndependence.InversionColumn
