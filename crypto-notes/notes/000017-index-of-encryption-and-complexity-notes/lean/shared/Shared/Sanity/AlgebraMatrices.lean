import Shared.LinearAlgebra.MatrixMultiplication
import Shared.LinearAlgebra.MinMax
import Shared.LinearAlgebra.Schatten
import Shared.LinearAlgebra.TraceNorm

/-! # Matrices and tensors

Tests of the norms, eigenvalues, singular values and square roots of matrices, of tensor rank, and of the exponent of matrix
multiplication. They give the values on small matrices and tensors, and the values outside the range for which the
definitions are meant. -/

noncomputable section

open Finset Matrix

namespace Shared.Sanity.AlgebraMatrices

/-! ## Norms, eigenvalues and singular values -/

section Matrices

/-- The Euclidean length differs from the norm of a plain function. -/
theorem l2Norm_example : l2Norm ![(3 : ℝ), 4] = 5 ∧ ‖![(3 : ℝ), 4]‖ = 4 := by
  refine ⟨(l2Norm_eq_iff (by norm_num)).2 (by norm_num [Fin.sum_univ_two]), le_antisymm ?_ ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm ![(3 : ℝ), 4] 1

/-- The diagonal matrix with entries 3 and -4 has operator norm 4, Frobenius norm 5 and trace norm 7. -/
theorem norms_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -4]
    A.opNorm = 4 ∧ A.frobeniusNorm = 5 ∧ A.traceNorm = 7 := by
  have h := isDiagonalization_diagonal (𝕜 := ℝ) ![3, -4]
  refine ⟨le_antisymm ((h.opNorm_le_iff (by norm_num)).2 fun i => by fin_cases i <;> norm_num) ?_, ?_, ?_⟩
  · simpa using h.abs_le_opNorm 1
  · rw [frobeniusNorm_diagonal, l2Norm_eq_iff (by norm_num)]; norm_num [Fin.sum_univ_two]
  · rw [traceNorm_diagonal]; norm_num [Fin.sum_univ_two]

/-- The operator norm of a single row is its Euclidean length, and neither its largest entry nor the sum of its entries. -/
theorem opNorm_row : (!![3, 4] : Matrix (Fin 1) (Fin 2) ℝ).opNorm = 5 := by
  refine le_antisymm ((opNorm_le_frobeniusNorm _).trans_eq ?_) ?_
  · rw [frobeniusNorm_def, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]; norm_num [Fin.sum_univ_two]
  · rw [← opNorm_transpose]
    exact l2Norm_example.1.ge.trans ((congrArg _ (by ext i; fin_cases i <;> rfl)).trans_le (l2Norm_col_le_opNorm _ 0))

/-- Eigenvalues are listed by value and singular values by size. After the last eigenvalue comes zero, which can be larger. -/
theorem eigenvalues_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -4]
    A.nthEigenvalue 0 = 3 ∧ A.nthEigenvalue 1 = -4 ∧ A.nthEigenvalue 2 = 0 ∧ A.nthSingularValue 0 = 4 := by
  have h := (isDiagonalization_diagonal (𝕜 := ℝ) ![3, -4]).nthEigenvalue_eq (.refl _)
    (Fin.antitone_iff_succ_le.2 fun i => by fin_cases i; norm_num)
  exact ⟨h 0, h 1, nthEigenvalue_of_card_le _ (by simp), (nthSingularValue_zero _).trans norms_example.1⟩

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- For a matrix that is not Hermitian, `nthEigenvalue` is zero. -/
theorem nthEigenvalue_of_not_isHermitian (h : ¬A.IsHermitian) (k : ℕ) : A.nthEigenvalue k = 0 := dite_eq_right fun e => h e.1

open scoped ComplexOrder MatrixOrder in
/-- For a matrix that is not positive semidefinite, the square root is zero. -/
theorem sqrt_of_not_posSemidef (h : ¬A.PosSemidef) : A.sqrt = 0 := CFC.sqrt_of_not_nonneg fun e => h e.posSemidef

/-- `IsDiagonalization` is unitary: a triangular matrix with eigenvalues 1 and 2 that is not Hermitian has none. -/
theorem not_isDiagonalization (U d) : ¬(!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).IsDiagonalization U d := fun h => by
  simpa using congrFun₂ h.isHermitian 0 1

/-- At the exponent zero, the Schatten norm is one. -/
theorem schattenNorm_zero (A : Matrix n n 𝕜) : A.schattenNorm 0 = 1 := by simp [schattenNorm]

end Matrices

/-! ## Tensors -/

/-- The tensor `e₀ e₀ e₁ + e₀ e₁ e₀ + e₁ e₀ e₀` has rank 3 over every field. Its border rank is known to be 2, so
`tensorRank` is not the border rank. -/
theorem tensorRank_w (F : Type*) [Field F] :
    tensorRank (fun i j k : Fin 2 => if i.val + j.val + k.val = 1 then (1 : F) else 0) = 3 := by
  refine le_antisymm (tensorRank_le_iff.2 ⟨![![1, 0], ![1, 0], ![0, 1]], ![![1, 0], ![0, 1], ![1, 0]],
    ![![0, 1], ![1, 0], ![1, 0]], ?_⟩) (not_lt.1 fun h => ?_)
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_succ]
  · obtain ⟨a, b, c, e⟩ := tensorRank_le_iff.1 (Nat.le_of_lt_succ h)
    simp only [Fin.forall_fin_two, Fin.sum_univ_two] at e
    norm_num at e
    obtain ⟨⟨⟨e₁, e₂⟩, e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈⟩ := e
    set D := (a 0 0 * a 1 1 - a 0 1 * a 1 0) * (b 0 0 * b 1 1 - b 0 1 * b 1 0)
    have h₁ : c 0 0 * c 1 0 * D = -1 := by grind
    have h₂ : c 0 1 * c 1 1 * D = 0 := by grind
    have h₃ : (c 0 0 * c 1 1 + c 0 1 * c 1 0) * D = 0 := by grind
    have hD : D ≠ 0 := by rintro h; simp [h] at h₁
    have h₀ : c 0 0 ≠ 0 := by rintro h; simp [h] at h₁
    have h₀' : c 1 0 ≠ 0 := by rintro h; simp [h] at h₁
    replace h₂ := (mul_eq_zero.1 h₂).resolve_right hD
    replace h₃ := (mul_eq_zero.1 h₃).resolve_right hD
    have zero : c 0 1 = 0 ∧ c 1 1 = 0 := by grind
    simp [zero.1, zero.2] at e₂

/-- The rank depends on the field. The product in the field with four elements has rank three over the field with two
elements, and the same array has rank at most two over every field of characteristic two in which `x ^ 2 + x + 1` has a root. -/
theorem tensorRank_depends_on_field {K : Type} [Field K] [CharP K 2] {w : K} (hw : w ^ 2 + w + 1 = 0) :
    let T (F : Type) [Field F] : Fin 2 → Fin 2 → Fin 2 → F := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 1]]]
    tensorRank (T (ZMod 2)) = 3 ∧ tensorRank (T K) ≤ 2 := by
  refine ⟨le_antisymm (tensorRank_le_iff.2 ⟨![![1, 0], ![0, 1], ![1, 1]], ![![1, 0], ![0, 1], ![1, 1]],
    ![![1, 1], ![1, 0], ![0, 1]], by decide⟩) (Nat.succ_le_of_lt (not_le.1 (mt tensorRank_le_iff.1 (by decide +kernel)))),
    tensorRank_le_iff.2 ⟨![![1, w], ![1, w + 1]], ![![1, w], ![1, w + 1]], ![![w + 1, 1], ![w, 1]], fun i j k => ?_⟩⟩
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_two] <;> grind

/-- The product of an `l × m` matrix and a vector has rank `l m`. -/
theorem matMulRank_vector (F : Type*) [Field F] (l m : ℕ) : tensorRank (matMulTensor F l m 1) = l * m :=
  le_antisymm ((matMulRank_le F l m 1).trans_eq (mul_one _)) (mul_le_matMulRank F l m one_pos)

open Filter Asymptotics in
/-- Over a field, `matMulExponent` is the greatest lower bound of the `τ` for which the rank is `O(n ^ τ)` in Mathlib's sense. -/
theorem isGLB_matMulExponent (F : Type*) [Field F] :
    IsGLB {τ : ℝ | (fun n : ℕ => (tensorRank (matMulTensor F n n n) : ℝ)) =O[atTop] fun n => (n : ℝ) ^ τ}
      (matMulExponent F) := by
  refine ⟨fun τ h => ?_, fun a ha => le_of_forall_gt_imp_ge_of_dense fun τ hτ => ha ?_⟩
  · obtain ⟨C, -, hC⟩ := bound_of_isBigO_nat_atTop h
    refine csInf_le ⟨2, fun σ ⟨D, hD⟩ => ?_⟩ ⟨C, fun n hn => ?_⟩
    · by_contra lt
      have big : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - σ)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      obtain ⟨n, hn, pos⟩ := ((big.eventually_gt_atTop D).and (eventually_gt_atTop 0)).exists
      have pos' : (0 : ℝ) < n := by exact_mod_cast pos
      have low : (n : ℝ) ^ (2 : ℝ) ≤ tensorRank (matMulTensor F n n n) := by
        rw [Real.rpow_two, sq]
        exact_mod_cast mul_le_matMulRank F n n pos
      rw [Real.rpow_sub pos', lt_div_iff₀ (Real.rpow_pos_of_pos pos' σ)] at hn
      linarith [hD n pos]
    · have pos : (0 : ℝ) < (n : ℝ) ^ τ := Real.rpow_pos_of_pos (by exact_mod_cast hn) τ
      simpa [abs_of_pos pos] using hC pos.ne'
  · obtain ⟨C, -, hC⟩ := exists_matMulRank_le_of_lt F hτ
    exact .of_bound C (.of_forall fun n => by
      simpa [abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg τ)] using hC n)

/-- Over the zero ring the infimum is taken over all real numbers, and the exponent of matrix multiplication is zero. Over a
field it lies between 2 and `log₂ 7`. -/
theorem matMulExponent_range (F : Type*) [Field F] :
    matMulExponent (ZMod 1) = 0 ∧ 2 ≤ matMulExponent F ∧ matMulExponent F ≤ Real.logb 2 7 := by
  refine ⟨?_, two_le_matMulExponent F, matMulExponent_le_logb_seven F⟩
  have zero (n : ℕ) : tensorRank (matMulTensor (ZMod 1) n n n) = 0 := tensorRank_eq_zero_iff.2 (Subsingleton.elim _ _)
  refine (congrArg sInf (Set.eq_univ_of_forall fun τ => ?_)).trans Real.sInf_univ
  exact ⟨0, fun n _ => by simp [zero]⟩

end Shared.Sanity.AlgebraMatrices
