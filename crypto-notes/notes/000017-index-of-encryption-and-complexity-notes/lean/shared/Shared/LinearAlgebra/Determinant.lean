import Shared.LinearAlgebra.Definitions.Matrices

/-! # Determinants and invertible matrices

Expansions by multilinearity, triangular matrices, the criteria for a matrix to be invertible, and the crude bound on
a determinant. Block matrices are in `BlockDeterminant`. -/

open Finset Equiv Function

namespace Matrix

variable {n κ α R K : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Field K]

/-! ## Multilinearity -/

/-- The determinant of a sum of matrices: choose, for each column, the summand that it comes from. -/
theorem det_sum [Fintype κ] (A : κ → Matrix n n R) :
    det (∑ k, A k) = ∑ g : n → κ, det (of fun i j => A (g j) i j) := by
  simp only [det_apply', sum_apply, of_apply, Fintype.prod_sum, Finset.mul_sum]
  exact sum_comm

theorem det_add (A B : Matrix n n R) :
    det (A + B) = ∑ s : Finset n, det (of fun i j => if j ∈ s then A i j else B i j) := by
  simp only [det_apply', add_apply, of_apply, prod_add, powerset_univ, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun σ _ => ?_
  rw [prod_ite]
  congr 3 <;> ext <;> simp

/-- A determinant is linear in each row, with the cofactors as coefficients. -/
theorem det_updateRow_eq_sum (A : Matrix n n R) (i : n) (v : n → R) :
    det (A.updateRow i v) = ∑ j, v j * A.adjugate j i := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem det_updateCol_eq_sum (A : Matrix n n R) (j : n) (v : n → R) :
    det (A.updateCol j v) = ∑ i, A.adjugate j i * v i := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl

theorem det_submatrix_eq_zero_of_not_injective_row (A : Matrix κ n R) {f : n → κ} (hf : ¬Injective f) :
    (A.submatrix f id).det = 0 := by
  obtain ⟨i, j, e, hij⟩ := not_injective_iff.1 hf
  exact det_zero_of_row_eq hij (funext fun k => by simp only [submatrix_apply, e])

theorem det_submatrix_eq_zero_of_not_injective_col (A : Matrix n κ R) {f : n → κ} (hf : ¬Injective f) :
    (A.submatrix id f).det = 0 :=
  (det_transpose _).symm.trans (det_submatrix_eq_zero_of_not_injective_row Aᵀ hf)

/-- A matrix with a nonzero determinant has a diagonal of nonzero entries. -/
theorem exists_perm_ne_zero_of_det_ne_zero {A : Matrix n n R} (h : A.det ≠ 0) : ∃ σ : Perm n, ∀ i, A (σ i) i ≠ 0 := by
  rw [det_apply'] at h
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun i hi => hσ (by rw [prod_eq_zero (f := fun i => A (σ i) i) (mem_univ i) hi, mul_zero])⟩

/-! ## Triangular matrices -/

/-- A permutation other than the identity moves some point to one that is at least as high. -/
theorem _root_.Equiv.Perm.exists_ne_and_le [LinearOrder α] {σ : Perm n} (hσ : σ ≠ 1) (b : n → α) :
    ∃ i, σ i ≠ i ∧ b i ≤ b (σ i) := by
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := not_forall.1 fun h => hσ (Equiv.ext h)
  obtain ⟨i, hi, least⟩ := exists_min_image {i | σ i ≠ i} b ⟨j, by simpa using hj⟩
  have hi : σ i ≠ i := by simpa using hi
  exact ⟨i, hi, least _ (by simpa using hi)⟩

/-- If every nonzero entry off the diagonal leads upwards in some ranking `b` of the indices, then the determinant is
the product of the diagonal. -/
theorem det_eq_prod_diag [LinearOrder α] {M : Matrix n n R} (b : n → α) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [det_apply', sum_eq_single_of_mem 1 (mem_univ _) fun σ _ hσ => ?_]
  · simp
  obtain ⟨i, hi, hb⟩ := Perm.exists_ne_and_le hσ b
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ i) (h _ _ hi hb), mul_zero]

/-! ## Singular and invertible matrices -/

section Domain

variable [IsDomain R] {M : Matrix n n R}

theorem det_ne_zero_iff_forall_mulVec : M.det ≠ 0 ↔ ∀ v, M *ᵥ v = 0 → v = 0 :=
  ⟨fun h _ => eq_zero_of_mulVec_eq_zero h, fun h hM =>
    (exists_mulVec_eq_zero_iff.2 hM).elim fun v hv => hv.1 (h v hv.2)⟩

theorem linearIndependent_rows_iff_det_ne_zero : LinearIndependent R (fun i => M i) ↔ M.det ≠ 0 := by
  rw [← det_transpose, det_ne_zero_iff_forall_mulVec, Fintype.linearIndependent_iff]
  exact forall_congr' fun v => by rw [mulVec_transpose, vecMul_eq_sum, funext_iff (f := v)]; rfl

theorem linearIndependent_cols_iff_det_ne_zero : LinearIndependent R (fun j i => M i j) ↔ M.det ≠ 0 :=
  det_transpose M ▸ linearIndependent_rows_iff_det_ne_zero (M := Mᵀ)

end Domain

section Field

variable {A : Matrix n n K}

theorem isUnit_iff_det_ne_zero : IsUnit A ↔ A.det ≠ 0 := (isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero

/-- The spectrum of a matrix over a field consists of its eigenvalues. -/
theorem mem_spectrum_iff_exists_eigenvector {μ : K} : μ ∈ spectrum K A ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, isUnit_iff_det_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, Algebra.algebraMap_eq_smul_one]
  exact exists_congr fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

theorem det_inv (A : Matrix n n K) : A⁻¹.det = A.det⁻¹ := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv]

theorem inv_eq_inv_det_smul_adjugate (A : Matrix n n K) : A⁻¹ = A.det⁻¹ • A.adjugate := by
  rw [inv_def, Ring.inverse_eq_inv]

/-- **Cramer's rule**. -/
theorem inv_mulVec_apply (A : Matrix n n K) (b : n → K) (j : n) : (A⁻¹ *ᵥ b) j = (A.updateCol j b).det / A.det := by
  rw [inv_eq_inv_det_smul_adjugate, smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply,
    smul_eq_mul, inv_mul_eq_div]

end Field

/-- **Cramer's rule** without division. -/
theorem det_updateCol_mulVec (A : Matrix n n R) (x : n → R) (j : n) : (A.updateCol j (A *ᵥ x)).det = A.det * x j := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl

/-! ## The size of a determinant -/

section Bound

variable [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix n n R} {B : R}

theorem abs_det_le_factorial_mul_pow (h : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [← nsmul_eq_mul]
  exact det_le (abv := AbsoluteValue.abs) h

theorem abs_adjugate_le_factorial_mul_pow (hB : 1 ≤ B) (h : ∀ i j, |A i j| ≤ B) (i j : n) :
    |A.adjugate i j| ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [adjugate_apply]
  refine abs_det_le_factorial_mul_pow fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  · rwa [abs_one]
  · exact abs_zero.trans_le (zero_le_one.trans hB)
  · exact h k l

end Bound

end Matrix
