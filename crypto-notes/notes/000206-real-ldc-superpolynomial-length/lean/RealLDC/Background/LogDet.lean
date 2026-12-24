import RealLDC.Background.Matrices
import Shared.LinearAlgebra.MeanValue

/-!
# The logarithm of the determinant

Its derivative, its growth and its continuity, and the compactness of the positive matrices of bounded trace.
-/

noncomputable section

namespace RealLDC

open Finset Matrix
open RCLike (re)
open scoped ComplexOrder MatrixOrder

variable {𝔽 X : Type} [RCLike 𝔽] {k : ℕ} {A Z : Mat 𝔽 k}

/-- `ln det A`, for a positive definite matrix. -/
def logDet (A : Mat 𝔽 k) : ℝ := Real.log (re A.det)

theorem re_det_pos (hA : A.PosDef) : 0 < re A.det := (RCLike.pos_iff.1 hA.det_pos).1

/-- The determinant along a line. The numbers `c i` are the eigenvalues of `A^{-1/2} Z A^{-1/2}`. -/
theorem exists_det_add_smul (hA : A.PosDef) (hZ : Z.IsHermitian) :
    ∃ c : Fin k → ℝ, (Z.PosSemidef → ∀ i, 0 ≤ c i) ∧ ∑ i, c i = tr (A⁻¹ * Z) ∧
      ∀ t : ℝ, re (A + t • Z).det = re A.det * ∏ i, (1 + t * c i) := by
  obtain ⟨R, hR⟩ := hA.inv.posSemidef.exists_eq_conjTranspose_mul_self
  have hW := isHermitian_mul_mul_conjTranspose R hZ
  refine ⟨hW.eigenvalues, fun h => (h.mul_mul_conjTranspose_same R).eigenvalues_nonneg, ?_, fun t => ?_⟩
  · rw [hW.sum_eigenvalues, trace_mul_comm, ← Matrix.mul_assoc, hR, tr]
  · have factor : A + t • Z = A * (1 + Rᴴ * (t • (R * Z))) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hR, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hA.isUnit_det, one_mul]
    rw [factor, det_mul, det_one_add_mul_comm, Matrix.smul_mul,
      ((isDiagonalization_one hW.isDiagonalization.1).add (hW.isDiagonalization.smul t)).det_eq, ← RCLike.ofReal_prod,
      mul_comm, RCLike.re_ofReal_mul, mul_comm]

/-- The derivative of `ln det A` in the direction `Z` is `tr A⁻¹ Z`. -/
theorem hasDerivAt_logDet (hA : A.PosDef) (hZ : Z.IsHermitian) :
    HasDerivAt (fun t : ℝ => logDet (A + t • Z)) (tr (A⁻¹ * Z)) 0 := by
  obtain ⟨c, -, sum, det⟩ := exists_det_add_smul hA hZ
  have ne := (re_det_pos hA).ne'
  simp only [logDet, det]
  refine (((HasDerivAt.fun_finsetProd fun i _ => ((hasDerivAt_id' 0).mul_const (c i)).const_add 1).const_mul _).log
    (by simpa)).congr_deriv ?_
  simp [ne, sum]

theorem one_add_tr_le_exp_logDet_sub (hA : A.PosDef) (hZ : Z.PosSemidef) :
    1 + tr (A⁻¹ * Z) ≤ Real.exp (logDet (A + Z) - logDet A) := by
  obtain ⟨c, nonneg, sum, det⟩ := exists_det_add_smul hA hZ.isHermitian
  have := det 1
  simp only [one_smul, one_mul] at this
  rw [Real.exp_sub, logDet, logDet, Real.exp_log (re_det_pos hA), Real.exp_log (re_det_pos (hA.add_posSemidef hZ)), this,
    mul_div_cancel_left₀ _ (re_det_pos hA).ne', ← sum]
  induction (univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    nlinarith only [ih, nonneg hZ i, sum_nonneg fun j (_ : j ∈ s) => nonneg hZ j]

theorem logDet_le_logDet_add (hA : A.PosDef) (hZ : Z.PosSemidef) : logDet A ≤ logDet (A + Z) := by
  rw [← sub_nonneg, ← Real.exp_le_exp, Real.exp_zero]
  linarith [one_add_tr_le_exp_logDet_sub hA hZ, tr_mul_nonneg hA.inv.posSemidef hZ]

/-- A matrix that changes the determinant by a bounded factor is itself bounded. -/
theorem tr_le_exp_logDet_sub (hA : A.PosDef) (hZ : Z.PosSemidef) : tr Z ≤ tr A * Real.exp (logDet (A + Z) - logDet A) := by
  have diag := hA.isHermitian.isDiagonalization
  have le : 1 ≤ tr A • A⁻¹ :=
    ((isDiagonalization_one diag.1).le_iff ((diag.inv fun i => (hA.eigenvalues_pos i).ne').smul _)).2 fun i =>
      div_eq_mul_inv (tr A) _ ▸ (one_le_div (hA.eigenvalues_pos i)).2 (hA.posSemidef.eigenvalues_le_re_trace i)
  have := tr_mul_le_tr_mul hZ le
  rw [mul_one, Matrix.mul_smul, tr_smul, tr_mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (by linarith [one_add_tr_le_exp_logDet_sub hA hZ]) (tr_nonneg hA.posSemidef))

/-! ## Topology -/

theorem continuousOn_logDet [TopologicalSpace X] {F : X → Mat 𝔽 k} (hF : Continuous F) {s : Set X}
    (pos : ∀ x ∈ s, (F x).PosDef) : ContinuousOn (fun x => logDet (F x)) s :=
  (RCLike.continuous_re.comp hF.matrix_det).continuousOn.log fun x hx => (re_det_pos (pos x hx)).ne'

theorem isCompact_posSemidef_tr_le (c : ℝ) : IsCompact {A : Mat 𝔽 k | A.PosSemidef ∧ tr A ≤ c} := by
  have closed : IsClosed {A : Mat 𝔽 k | A.PosSemidef ∧ tr A ≤ c} := by
    simp only [posSemidef_iff_dotProduct_mulVec, IsHermitian, tr, Set.ofPred_and, Set.ofPred_forall]
    refine ((isClosed_eq ?_ ?_).inter (isClosed_iInter fun x => isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_) <;> fun_prop
  refine (isCompact_closedBall (0 : 𝔽) c).matrix.of_isClosed_subset closed fun A ⟨hA, le⟩ i j => ?_
  have hc := (tr_nonneg hA).trans le
  have diag (i) : 0 ≤ re (A i i) ∧ re (A i i) ≤ c :=
    ⟨by simpa using re_diag_le_of_le hA.nonneg i,
      le_trans (by simpa [tr, RCLike.smul_re] using re_diag_le_of_le hA.le_re_trace_smul_one i) le⟩
  refine mem_closedBall_zero_iff.2 (le_of_pow_le_pow_left₀ two_ne_zero hc ((hA.norm_apply_sq_le i j).trans ?_))
  exact (mul_le_mul (diag i).2 (diag j).2 (diag j).1 hc).trans (sq c).ge

end RealLDC
