import RealLDC.Background.Blocks
import Shared.LinearAlgebra.Frobenius
import Shared.LinearAlgebra.PositiveMatrices
import Shared.LinearAlgebra.Projections

/-!
# Traces and quadratic forms of Hermitian matrices

Between matrices, `A ≤ B` means that `B - A` is positive semidefinite.
-/

noncomputable section

namespace RealLDC

open Finset Matrix RCLike
open scoped ComplexOrder MatrixOrder

/-- The `k × k` matrices. -/
abbrev Mat (𝔽 : Type) (k : ℕ) := Matrix (Fin k) (Fin k) 𝔽

variable {𝔽 ι E : Type} [RCLike 𝔽] {k : ℕ} {A B C : Mat 𝔽 k}

/-! ## The trace -/

/-- The trace as a real number. It is applied only to matrices whose trace is real. -/
def tr (A : Mat 𝔽 k) : ℝ := re A.trace

@[simp] theorem tr_zero : tr (0 : Mat 𝔽 k) = 0 := by simp [tr]
theorem tr_add (A B : Mat 𝔽 k) : tr (A + B) = tr A + tr B := by simp [tr]
theorem tr_sub (A B : Mat 𝔽 k) : tr (A - B) = tr A - tr B := by simp [tr]
theorem tr_neg (A : Mat 𝔽 k) : tr (-A) = -tr A := by simp [tr]
theorem tr_smul (c : ℝ) (A : Mat 𝔽 k) : tr (c • A) = c * tr A := by simp [tr, smul_re]
theorem tr_sum (s : Finset ι) (A : ι → Mat 𝔽 k) : tr (∑ i ∈ s, A i) = ∑ i ∈ s, tr (A i) := by simp [tr, trace_sum]
theorem tr_mul_comm (A B : Mat 𝔽 k) : tr (A * B) = tr (B * A) := by rw [tr, trace_mul_comm, tr]

theorem tr_nonneg (hA : A.PosSemidef) : 0 ≤ tr A := hA.re_trace_nonneg
theorem tr_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ tr (A * B) := hA.re_trace_mul_nonneg hB
theorem tr_mul_le_tr_mul (hC : C.PosSemidef) (h : A ≤ B) : tr (C * A) ≤ tr (C * B) := hC.re_trace_mul_le_of_le h
theorem tr_mul_le_mul_tr (hA : A.PosSemidef) {c : ℝ} (h : B ≤ c • 1) : tr (A * B) ≤ c * tr A :=
  hA.re_trace_mul_le_of_le_smul_one h

/-- An eigenvalue `λ` of `A` contributes `λ / (1 + λ) ≤ 1` to this trace. -/
theorem tr_mul_inv_one_add_le_rank (hA : A.PosSemidef) : tr (A * (1 + A)⁻¹) ≤ A.rank := by
  have diag := hA.isHermitian.isDiagonalization
  have pos (i) : 0 < 1 + hA.1.eigenvalues i := by linarith [hA.eigenvalues_nonneg i]
  rw [tr, (diag.mul (((isDiagonalization_one diag.1).add diag).inv fun i => (pos i).ne')).re_trace_eq, diag.rank_eq,
    card_filter, Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : hA.1.eigenvalues i = 0
  · simp [h]
  · rw [ite_eq_left h, ← div_eq_mul_inv, Nat.cast_one, div_le_one (pos i)]
    linarith

/-! ## The quadratic form -/

/-- The quadratic form `x* A x`. -/
def quad (A : Mat 𝔽 k) (x : Fin k → 𝔽) : ℝ := re (star x ⬝ᵥ A *ᵥ x)

theorem quad_eq_tr (A : Mat 𝔽 k) (x : Fin k → 𝔽) : quad A x = tr (A * vecMulVec x (star x)) := by
  rw [quad, tr, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem quad_sub (A B : Mat 𝔽 k) (x) : quad (A - B) x = quad A x - quad B x := by
  simp only [quad_eq_tr, sub_mul, tr_sub]
theorem quad_smul (c : ℝ) (A : Mat 𝔽 k) (x) : quad (c • A) x = c * quad A x := by
  simp only [quad_eq_tr, Matrix.smul_mul, tr_smul]
theorem quad_sum (s : Finset ι) (A : ι → Mat 𝔽 k) (x) : quad (∑ i ∈ s, A i) x = ∑ i ∈ s, quad (A i) x := by
  simp only [quad_eq_tr, Finset.sum_mul, tr_sum]
theorem quad_one (x : EuclideanSpace 𝔽 (Fin k)) : quad 1 x = ‖x‖ ^ 2 := by
  rw [quad, one_mulVec, ← l2Norm_sq_eq_re, l2Norm_eq_norm_toLp]
theorem quad_nonneg (hA : A.PosSemidef) (x) : 0 ≤ quad A x := hA.re_dotProduct_nonneg x
theorem quad_mono (h : A ≤ B) (x) : quad A x ≤ quad B x := re_dotProduct_le_of_le h x
theorem le_of_quad_le (hA : A.IsHermitian) (hB : B.IsHermitian) (h : ∀ x, quad A x ≤ quad B x) : A ≤ B :=
  (hA.le_iff_re_dotProduct hB).2 h

theorem re_sq_le_norm_sq (z : 𝔽) : re z ^ 2 ≤ ‖z‖ ^ 2 :=
  sq_abs (re z) ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm z) 2

/-- The Cauchy–Schwarz inequality for a sum of positive forms. -/
theorem sum_re_sq_le [Fintype ι] {A : ι → Mat 𝔽 k} (hA : ∀ i, (A i).PosSemidef) (x : Fin k → 𝔽) (y : ι → Fin k → 𝔽) :
    re (star x ⬝ᵥ ∑ i, A i *ᵥ y i) ^ 2 ≤ quad (∑ i, A i) x * ∑ i, quad (A i) (y i) := by
  rw [dotProduct_sum, map_sum, quad_sum]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => quad_nonneg (hA i) _) (fun i _ => quad_nonneg (hA i) _)
    fun i _ => (re_sq_le_norm_sq _).trans ((hA i).norm_dotProduct_mulVec_sq_le _ _)

/-- The operator norm of `A^{1/2} C B^{1/2}` is at most its Frobenius norm. -/
theorem re_sq_le_tr_mul (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.IsHermitian) (x y : Fin k → 𝔽) :
    re (star (A *ᵥ x) ⬝ᵥ C *ᵥ B *ᵥ y) ^ 2 ≤ tr (A * C * B * C) * (quad A x * quad B y) := by
  obtain ⟨X, rfl⟩ := hA.exists_eq_conjTranspose_mul_self
  obtain ⟨Y, rfl⟩ := hB.exists_eq_conjTranspose_mul_self
  have inner : star ((Xᴴ * X) *ᵥ x) ⬝ᵥ C *ᵥ (Yᴴ * Y) *ᵥ y = star (X *ᵥ x) ⬝ᵥ (X * C * Yᴴ) *ᵥ Y *ᵥ y := by
    simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have trace : tr (Xᴴ * X * C * (Yᴴ * Y) * C) = (X * C * Yᴴ).frobeniusNorm ^ 2 := by
    rw [frobeniusNorm_sq_eq_re_trace, trace_mul_comm, tr]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hC.eq, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have bound := (norm_star_dotProduct_le (X *ᵥ x) _).trans
    (mul_le_mul_of_nonneg_left (l2Norm_mulVec_le_frobeniusNorm (X * C * Yᴴ) (Y *ᵥ y)) (l2Norm_nonneg _))
  rw [inner, trace, quad, quad, ← l2Norm_mulVec_sq, ← l2Norm_mulVec_sq]
  exact (re_sq_le_norm_sq _).trans ((pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq (by ring))

/-- A vector in the range of large matrices `A i` is short after they have been inverted. -/
theorem quad_inv_le [Fintype ι] {A : ι → Mat 𝔽 k} (hA : ∀ i, (A i).PosSemidef) (hB : B.PosDef) (le : ∑ i, A i ≤ B)
    (y : ι → Fin k → 𝔽) : quad B⁻¹ (∑ i, A i *ᵥ y i) ≤ ∑ i, quad (A i) (y i) := by
  have nonneg : 0 ≤ ∑ i, quad (A i) (y i) := sum_nonneg fun i _ => quad_nonneg (hA i) _
  have cs := (sum_re_sq_le hA (B⁻¹ *ᵥ ∑ i, A i *ᵥ y i) y).trans (mul_le_mul_of_nonneg_right (quad_mono le _) nonneg)
  generalize ∑ i, A i *ᵥ y i = x at cs
  rw [quad, mulVec_mulVec, mul_nonsing_inv _ hB.isUnit_det, one_mulVec, hB.inv.isHermitian.star_mulVec_dotProduct,
    ← quad] at cs
  nlinarith

/-- **Bessel's inequality** for nearly orthogonal unit vectors. -/
theorem bessel [Fintype ι] {x : ι → EuclideanSpace 𝔽 (Fin k)} {μ : ℝ} (hμ : 0 ≤ μ) (unit : ∀ i, ‖x i‖ = 1)
    (small : Pairwise fun i j => ‖inner 𝔽 (x i) (x j)‖ ≤ μ) (hA : A.PosSemidef) :
    ∑ i, quad A (x i) ≤ (1 + μ * Fintype.card ι) * tr A := by
  classical
  let X : Matrix (Fin k) ι 𝔽 := of fun a i => x i a
  have entry (i j) : (Xᴴ * X) i j = inner 𝔽 (x i) (x j) := dotProduct_comm _ _
  have nonneg : 0 ≤ μ * Fintype.card ι := mul_nonneg hμ (Nat.cast_nonneg _)
  -- The bound on the Gram matrix holds by diagonal dominance.
  have gram : Xᴴ * X ≤ (1 + μ * Fintype.card ι) • 1 := by
    refine ((isHermitian_one.real_smul _).sub (isHermitian_conjTranspose_mul_self X)).posSemidef_of_sum_norm_le
      fun i => ?_
    have diag : ((1 + μ * Fintype.card ι) • 1 - Xᴴ * X : Matrix ι ι 𝔽) i i = (μ * Fintype.card ι : ℝ) := by
      rw [Matrix.sub_apply, entry, inner_self_eq_one_of_norm_eq_one (unit i)]
      simp [real_smul_eq_coe_mul]
    calc _ ≤ ∑ j, (μ + if j = i then μ * Fintype.card ι else 0) := sum_le_sum fun j _ => by
            by_cases h : j = i
            · rw [h, diag, norm_ofReal, abs_of_nonneg nonneg, ite_eq_left rfl]; linarith
            · simpa [h, entry, one_apply_ne' h] using small (Ne.symm h)
      _ = _ := by rw [diag, ofReal_re]; simp [sum_add_distrib]; ring
  have outer : ∑ i, vecMulVec (x i) (star (x i)) = X * Xᴴ := by
    ext a b; simp [X, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  simp only [quad_eq_tr]
  rw [← tr_sum, ← Finset.mul_sum, outer]
  exact tr_mul_le_mul_tr hA (mul_conjTranspose_le_smul_one (by linarith) gram)

/-! ## Averages of matrices -/

variable [Fintype E] {F : E → Mat 𝔽 k}

theorem posSemidef_avg (hF : ∀ σ, (F σ).PosSemidef) (P : Setoid E) (σ : E) : (avg P F σ).PosSemidef :=
  avg_eq_smul_sum P F σ ▸ (posSemidef_sum _ fun τ _ => hF τ).smul (inv_nonneg.2 (card_block_pos P σ).le)

theorem tr_mul_avg (A : Mat 𝔽 k) (P : Setoid E) (F : E → Mat 𝔽 k) (σ : E) :
    tr (A * avg P F σ) = avg P (fun τ => tr (A * F τ)) σ := by
  rw [avg_eq_smul_sum, avg_eq_smul_sum, Matrix.mul_smul, tr_smul, Finset.mul_sum, tr_sum, smul_eq_mul]

theorem quad_avg (P : Setoid E) (F : E → Mat 𝔽 k) (σ : E) (x) : quad (avg P F σ) x = avg P (fun τ => quad (F τ) x) σ := by
  rw [avg_eq_smul_sum, avg_eq_smul_sum, quad_smul, quad_sum, smul_eq_mul]

theorem mul_avg_mul (A : Mat 𝔽 k) (P : Setoid E) (F : E → Mat 𝔽 k) (σ : E) :
    A * avg P F σ * A = avg P (fun τ => A * F τ * A) σ := by
  rw [avg_eq_smul_sum, avg_eq_smul_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]

end RealLDC
