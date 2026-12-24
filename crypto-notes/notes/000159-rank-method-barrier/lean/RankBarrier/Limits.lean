import RankBarrier.Limits.Circuits
import RankBarrier.Limits.Programs
import RankBarrier.Limits.Restricted
import RankBarrier.Limits.Sharp
import RankBarrier.Limits.Size

/-!
# What gets past the barrier (Section 8)

* A high degree or a tiny gap does (`Limits.TinyGap`, `Limits.Width`, `Limits.Size`).
* A list of matrices does not, since every easy cone is the image of one polynomial map (`Limits.Lists`).
* Looking only at forms that vanish at a given point does not.
* A small field does in part: the fraction `a/q` of the rank can be lost (`Limits.Sharp`), and little more
  (`Limits.FiniteFields`).

Here lists and small fields are put together for all the models.
-/

namespace RankBarrier

open Statements

variable {F ι : Type} [Field F] {a : ℕ} {δ v : ℝ} {Easy Easy' : AddMonoidAlgebra F ι → Prop}

theorem IsEasyCone.mono {W X : Set (AddMonoidAlgebra F ι)} (h : IsEasyCone a δ W Easy X v) (larger : ∀ f, Easy f → Easy' f) :
    IsEasyCone a δ W Easy' X v :=
  { h with easy := fun f hf => larger f (h.easy f hf) }

theorem FiniteBarrier.mono [Fintype F] {W : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)}
    (h : FiniteBarrier F a δ W Easy) (larger : ∀ f, Easy f → Easy' f) : FiniteBarrier F a δ W Easy' := fun N =>
  let ⟨f, mem, easy, attains⟩ := h N
  ⟨f, mem, larger f easy, attains⟩

/-- **Each of the seven models has an easy cone with parameters of degree `d + 1`,** so whatever follows from that holds in
all of them. -/
theorem inEveryModel_of_cones
    {B : ∀ {F ι : Type} [Field F] (_ _ : ℕ) (_ : ℝ), Set (AddMonoidAlgebra F ι) → (AddMonoidAlgebra F ι → Prop) → Prop}
    (follows : ∀ {F ι : Type} [Field F] [Infinite F] [AddMonoid ι] {n d a : ℕ} {δ v : ℝ} {W : Set (AddMonoidAlgebra F ι)}
      {Easy : AddMonoidAlgebra F ι → Prop} {X : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)},
      Standing n d a δ → IsPolynomialFamily (d + 1) X → IsEasyCone a δ W Easy (X F) v → B d a δ W Easy) :
    InEveryModel B := by
  obtain ⟨C, design⟩ := exists_recursionDesign
  refine ⟨C + 3 * 10 ^ 11, factorCount, fun F _ _ n d a δ h => ?_⟩
  have hd := one_le_two.trans h.two_le_d
  have : 0 ≤ kappa F a δ := zero_le_four.trans (four_le_kappa h.a_pos h.δ_pos h.δ_lt_one)
  obtain ⟨D⟩ := design (C + 3 * 10 ^ 11) (by omega) n d h.n_pos h.two_le_d
  obtain ⟨D₂⟩ := design (C + 3 * 10 ^ 11) (by omega) 2 d one_le_two h.two_le_d
  exact ⟨follows h (isPolynomialFamily_programs h.n_pos h.two_le_d) (isEasyCone_programs h),
    follows h (isPolynomialFamily_circuitCone hd) ((isEasyCone_circuits h).mono fun _ easy => easy.mono (by gcongr; omega)),
    follows h (isPolynomialFamily_formulaCone hd) (isEasyCone_formulas h),
    fun b hb le => ⟨factorCount_mul_lt hb le, follows h (isPolynomialFamily_productCone b hd) (isEasyCone_depthFour hb)⟩,
    follows h (isUniformPlacement_nc.isPolynomialFamily D h.two_le_d) (D.isEasyCone_nc h),
    follows h (isUniformPlacement_setMultilinear.isPolynomialFamily D h.two_le_d) (D.isEasyCone_setMultilinear h),
    follows h (isUniformPlacement_multilinear.isPolynomialFamily D₂ h.two_le_d) (D₂.isEasyCone_multilinear h)⟩

/-- **Corollary 8.2.** -/
theorem lists : Lists := inEveryModel_of_cones fun h family cone => (cone.lists_and_random family h).1

/-- **Corollary 8.4.** -/
theorem random_parameters : RandomParameters := inEveryModel_of_cones fun h family cone => (cone.lists_and_random family h).2

/-- **Theorem 8.5.** -/
theorem finite_fields : FiniteFields := by
  obtain ⟨C, restricted⟩ := finiteBarrier_restricted
  refine ⟨C + 10 ^ 8, fun F _ _ n d a δ h hq => ?_⟩
  have : 0 ≤ kappa F a δ := zero_le_four.trans (four_le_kappa h.a_pos h.δ_pos h.δ_lt_one)
  have : 0 ≤ Real.logb 2 (a * d / δ) := Real.logb_nonneg one_lt_two (one_le_two.trans h.two_le)
  exact ⟨(finiteBarrier_programs h hq).mono fun _ easy => easy.mono (by gcongr; norm_cast; omega),
    (finiteBarrier_circuits h hq).mono fun _ easy => easy.mono (by gcongr; norm_cast; omega),
    restricted _ (by omega) F n d a δ h hq⟩

open MvPolynomial in
/-- Project onto these forms along a power of a linear form that is 1 at the point. -/
theorem vanishing_at_point : VanishingAtPoint := by
  intro F _ _ n d a δ h u hu
  have cone := isEasyCone_programs (F := F) h
  have hd := one_le_two.trans h.two_le_d
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  let power : MvPolynomial (Fin n) F := ((u i)⁻¹ • X i) ^ d
  have program : HasProgram d 1 power :=
    ⟨1, .replicate d (.of fun _ _ => (u i)⁻¹ • X i), 0, 0, by simp, by simp,
      fun M hM _ _ => List.eq_of_mem_replicate hM ▸ (isHomogeneous_X F i).smul _, by
        rw [List.prod_replicate, ← Matrix.det_fin_one (_ ^ d), Matrix.det_pow, Matrix.det_fin_one]; rfl⟩
  have one : eval u power = 1 := by simp [power, smul_eval, inv_mul_cancel₀ hi]
  let π : MvPolynomial (Fin n) F →ₗ[F] MvPolynomial (Fin n) F := .id - (aeval u).toLinearMap.smulRight power
  have apply (f) : π f = f + (-eval u f) • power := by simp [π, sub_eq_add_neg, aeval_eq_eval]
  refine IsEasyCone.barrier (X := π '' _) (v := 3)
    { subspace := ⟨homogeneousSubmodule (Fin n) F d ⊓ LinearMap.ker (aeval u).toLinearMap,
        Submodule.finiteDimensional_inf_left _ _, rfl⟩
      isCone := cone.isCone.image _
      subset := Set.image_subset_iff.2 fun f hf => ⟨apply f ▸ (cone.subset hf).add ((program.isHomogeneous hd).smul _),
        by simp [apply, smul_eval, one]⟩
      one_le := cone.one_le
      ratio := (cone.ratio.image _).mono subset_rfl (fun f hf => ⟨f, hf.1, by simp [apply, hf.2]⟩) le_rfl
      easy := fun f hf => ?_ } h.a_pos h.δ_pos h.δ_lt_one
  obtain ⟨g, hg, rfl⟩ := (image_sums _).superset hf
  obtain ⟨w, pos, le, first⟩ := (cone.easy g hg).exists_isProgram hd
  obtain ⟨w', -, le', second⟩ := (program.smul hd (-eval u g)).exists_isProgram hd
  exact apply g ▸ ((first.add second).hasProgram (by omega) () ()).mono (by push_cast; linarith)

end RankBarrier
