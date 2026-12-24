import Shared.LinearAlgebra.CharPoly
import Shared.Algebra.Polynomial.Roots
import Shared.LinearAlgebra.Compactness
import Shared.LinearAlgebra.Frobenius
import Shared.LinearAlgebra.Orthonormal

/-! # Schur's triangular form

Every complex square matrix is upper triangular in some orthonormal basis. Its eigenvalues then stand on the diagonal,
so the traces of its powers are their power sums, and their squares add up to at most the squared Frobenius norm. -/

namespace Matrix

open Finset Polynomial

variable {n : Type*} [Fintype n]

/-- Every complex square matrix has an eigenvalue. -/
theorem exists_complex_eigenvalue [Nonempty n] (A : Matrix n n ℂ) : ∃ μ : ℂ, ∃ v ≠ 0, A *ᵥ v = μ • v :=
  (Module.End.exists_eigenvalue A.mulVecLin).imp fun _ h =>
    h.exists_hasEigenvector.imp fun _ hv => ⟨hv.2, hv.apply_eq_smul⟩

/-- **Schur's triangular form.** Take an eigenvector as the first vector of the basis, and go on in its orthogonal
complement. -/
theorem exists_unitary_upperTriangular {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∃ U : Matrix (Fin k) (Fin k) ℂ, Uᴴ * U = 1 ∧ (Uᴴ * A * U).IsUpperTriangular := by
  induction k with
  | zero => exact ⟨1, by simp, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨μ, v, hv, eigen⟩ := A.exists_complex_eigenvalue
    obtain ⟨c, unit⟩ := exists_smul_star_dotProduct_self_eq_one hv
    obtain ⟨U, hU, first⟩ := exists_unitary_col_eq unit 0
    replace hU : Uᴴ * U = 1 := hU.1
    replace eigen (j) : (A * U) j 0 = μ * U j 0 :=
      congrFun (show A *ᵥ Uᵀ 0 = μ • Uᵀ 0 by rw [first, mulVec_smul, eigen, smul_comm]) j
    have column (i : Fin k) : (Uᴴ * A * U) i.succ 0 = 0 := by
      rw [Matrix.mul_assoc, mul_apply]
      simp only [eigen, mul_left_comm _ μ, ← Finset.mul_sum]
      rw [← mul_apply, hU, one_apply_ne i.succ_ne_zero, mul_zero]
    obtain ⟨V, hV, triangular⟩ := ih ((Uᴴ * A * U).submatrix Fin.succ Fin.succ)
    let W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i => Fin.cases 0 (V i) j) i
    refine ⟨U * W, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases
      case succ.succ i j => simpa [W, mul_apply, Fin.sum_univ_succ, one_apply] using congrFun (congrFun hV i) j
      all_goals simp [W, mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero]
    · rw [show (U * W)ᴴ * A * (U * W) = Wᴴ * (Uᴴ * A * U) * W by simp only [conjTranspose_mul, Matrix.mul_assoc]]
      generalize Uᴴ * A * U = B at column triangular
      intro i j lt
      cases i using Fin.cases with
      | zero => exact absurd lt (Fin.not_lt_zero j)
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [W, mul_apply, Fin.sum_univ_succ, column]
        | succ j => simpa [W, mul_apply, Fin.sum_univ_succ] using @triangular i j (Fin.succ_lt_succ_iff.1 lt)

/-- A power of an upper triangular matrix is upper triangular, and its diagonal entries are powers. -/
theorem upperTriangular_pow {R : Type*} [Semiring R] [LinearOrder n] [DecidableEq n] {T : Matrix n n R}
    (h : T.IsUpperTriangular) (k : ℕ) : (T ^ k).IsUpperTriangular ∧ ∀ i, (T ^ k) i i = T i i ^ k := by
  refine ⟨h.pow k, fun i => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply, Fintype.sum_eq_single i, ih, pow_succ]
    intro l ne
    obtain below | above := lt_or_gt_of_ne ne
    · exact mul_eq_zero_of_left (h.pow k below) _
    · exact mul_eq_zero_of_right _ (h above)

/-- The eigenvalues of a complex matrix, with multiplicity. The traces of the powers are their power sums, and they
satisfy **Schur's inequality**. -/
theorem exists_complex_eigenvalues [DecidableEq n] (A : Matrix n n ℂ) : ∃ z : Fin (Fintype.card n) → ℂ,
    A.charpoly = ∏ i, (X - C (z i)) ∧ (∀ k, (A ^ k).trace = ∑ i, z i ^ k) ∧ ∑ i, ‖z i‖ ^ 2 ≤ A.frobeniusNorm ^ 2 := by
  obtain ⟨E, hE, -⟩ := exists_isometry_extension (𝕜 := ℂ) (n := n) (Fintype.card_fin _).le ∅ 0 (by simp)
  obtain ⟨V, hV, triangular⟩ := exists_unitary_upperTriangular (Eᴴ * A * E)
  have left : (E * V)ᴴ * (E * V) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul, hV]
  rw [show Vᴴ * (Eᴴ * A * E) * V = (E * V)ᴴ * A * (E * V) by simp only [conjTranspose_mul, Matrix.mul_assoc]]
    at triangular
  generalize E * V = U at left triangular
  have right : U * Uᴴ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivFin n).symm).1 left
  have similar : A = U * (Uᴴ * A * U) * Uᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, right, Matrix.mul_assoc, right, Matrix.one_mul, Matrix.mul_one]
  generalize Uᴴ * A * U = T at similar triangular
  subst similar
  refine ⟨fun i => T i i, ?_, fun k => ?_, ?_⟩
  · have := charpoly_mul_comm' (U * T) Uᴴ
    rw [← Matrix.mul_assoc, left, Matrix.one_mul, Fintype.card_fin, T.charpoly_of_isUpperTriangular triangular] at this
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this
  · have power : (U * T * Uᴴ) ^ k = U * T ^ k * Uᴴ := by
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, right]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ, left, Matrix.one_mul]
    rw [power, trace_mul_cycle, left, Matrix.one_mul]
    exact sum_congr rfl fun i _ => (upperTriangular_pow triangular k).2 i
  · rw [frobeniusNorm_isometry_conj left, frobeniusNorm_sq]
    exact sum_le_sum fun i _ => single_le_sum (fun j _ => sq_nonneg ‖T i j‖) (mem_univ i)

end Matrix
