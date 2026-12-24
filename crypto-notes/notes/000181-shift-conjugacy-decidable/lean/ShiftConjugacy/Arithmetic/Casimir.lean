import ShiftConjugacy.Arithmetic.Reduced
/-!
# Casimir elements

An algebra whose regular trace form is non-degenerate has a Casimir element, made of a basis and its dual basis. This is
the only form in which semisimplicity is used.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

/-- Let the matrices α_k be the regular representation of an algebra, written in the basis α itself (`table`). Then this
basis and its dual under the trace form are a Casimir element. -/
theorem isCasimir_dual {α : ι → Matrix ι ι ℚ} (table : ∀ i k, α i * α k = ∑ j, α k i j • α j)
    (one : ∃ v : ι → ℚ, ∑ j, v j • α j = 1) (G : Frame ι) (gram : ∀ i j, G.val i j = (α i * α j).trace) :
    IsCasimir α fun i => ∑ j, G⁻¹.val i j • α j := by
  -- `comb v` is the element of the algebra with the coordinates v.
  obtain ⟨comb, hcomb⟩ : ∃ comb : (ι → ℚ) →ₗ[ℚ] Matrix ι ι ℚ, ∀ v, comb v = ∑ j, v j • α j :=
    ⟨Fintype.linearCombination ℚ α, fun _ => rfl⟩
  simp only [← hcomb] at table one ⊢
  have comb_vecMul (v) (M : Matrix ι ι ℚ) : comb (v ᵥ* M) = ∑ i, v i • comb (M i) := by
    simp only [vecMul_eq_sum, map_sum, map_smul]
  have comb_mul (v k) : comb v * α k = comb (v ᵥ* α k) := by
    rw [comb_vecMul, hcomb v, Finset.sum_mul]; simp only [Matrix.smul_mul, table]
  have trace_comb (v k) : (comb v * α k).trace = (v ᵥ* G.val) k := by
    simp only [hcomb, Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, ← gram]; rfl
  have triple (i k l) : (α i * α k * α l).trace = (α k * G.val) i l := by rw [table, trace_comb]; rfl
  constructor
  · -- Both sides have the same trace against each α_k.
    obtain ⟨v, hv⟩ := one
    obtain ⟨w, hw⟩ : ∑ i, α i * comb (G⁻¹.val i) ∈ LinearMap.range comb := sum_mem fun i _ => by
      rw [hcomb, Finset.mul_sum]
      exact sum_mem fun j _ => by rw [Matrix.mul_smul, table, ← map_smul]; exact ⟨_, rfl⟩
    rw [← hv, ← hw]
    refine congrArg comb (vecMul_injective_of_isUnit G.isUnit (funext fun k => ?_))
    beta_reduce
    rw [← trace_comb, ← trace_comb, hv, hw, one_mul]
    calc _ = (G⁻¹.val * (α k * G.val)).trace := by
          simp only [hcomb, Finset.sum_mul, Finset.mul_sum, trace_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← trace_mul_cycle, triple]; rfl
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right]
  · -- Multiplication by α_k on the left is the adjoint of multiplication on the right.
    intro k F
    have adjoint : α k * G.val = G.val * of fun j i => α i k j := by
      ext i l
      rw [← triple, ← trace_mul_cycle, triple, Matrix.mul_apply, Matrix.mul_apply]
      exact sum_congr rfl fun j _ => by rw [mul_comm, gram, gram, trace_mul_comm]; rfl
    have dual : G⁻¹.val * α k = (of fun j i => α i k j) * G⁻¹.val := by
      rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, adjoint, Units.inv_mul_cancel_left]
    have slide (j) : comb (G⁻¹.val j) * α k = ∑ i, α i k j • comb (G⁻¹.val i) := by
      rw [comb_mul, ← mul_apply_eq_vecMul, dual, mul_apply_eq_vecMul, comb_vecMul]; rfl
    simp only [Finset.sum_mul, mul_assoc, slide, Finset.mul_sum, table k]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      simp only [hcomb (α i k), map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul]

/-- An idempotent that commutes with the algebra can be adjoined. -/
theorem IsCasimir.adjoin {α β : I → Matrix ι ι ℚ} (h : IsCasimir α β) {E : Matrix ι ι ℚ}
    (idempotent : IsIdempotentElem E) (hα : ∀ i, Commute E (α i)) (hβ : ∀ i, Commute E (β i)) :
    IsCasimir (fun p : Bool × I => α p.2 * cond p.1 E (1 - E)) fun p => β p.2 * cond p.1 E (1 - E) := by
  have product {X} (hX : Commute E X) (Y) (b c : Bool) :
      Y * cond b E (1 - E) * (X * cond c E (1 - E)) = if b = c then Y * X * cond b E (1 - E) else 0 := by
    have : Commute (cond b E (1 - E)) X := by cases b; exacts [(Commute.one_left X).sub_left hX, hX]
    rw [this.mul_mul_mul_comm]
    cases b <;> cases c <;> simp [sub_mul, mul_sub, idempotent.eq]
  constructor
  · simp only [Fintype.sum_prod_type, product (hβ _), ite_true, ← Finset.sum_mul, h.sum_eq]; simp
  · rintro ⟨c, k⟩ F
    have slide := congrArg (· * cond c E (1 - E)) (h.slide k (F ∘ₗ LinearMap.mulRight ℚ (cond c E (1 - E))))
    simp only [Finset.sum_mul, LinearMap.comp_apply, LinearMap.mulRight_apply] at slide
    simp only [Fintype.sum_prod_type_right, Finset.sum_mul, ← mul_assoc (F _), product (hα _)]
    simpa only [apply_ite F, map_zero, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true] using slide

end ShiftConjugacy.Arithmetic
