import Shared.LinearAlgebra.Determinant

/-! # Determinants and inverses of block matrices

Schur complements, the formulas of Woodbury and of Sherman and Morrison, and principal minors. Inverses are written `A⁻¹`,
under the hypothesis `IsUnit A.det`. -/

open Finset Equiv Function

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

section Schur

variable (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)

/-- The determinant through the **Schur complement** of the upper left block. -/
theorem det_fromBlocks_of_isUnit₁₁ (hA : IsUnit A.det) : (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  have := A.invertibleOfIsUnitDet hA
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

/-- The determinant through the **Schur complement** of the lower right block. -/
theorem det_fromBlocks_of_isUnit₂₂ (hD : IsUnit D.det) : (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  have := D.invertibleOfIsUnitDet hD
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]

theorem det_one_add_vecMulVec (u v : m → R) : (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

/-- The **matrix determinant lemma**. -/
theorem det_add_vecMulVec (hA : IsUnit A.det) (u v : m → R) :
    (A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ A⁻¹ *ᵥ u) := by
  rw [← det_one_add_vecMulVec, ← det_mul, Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_mulVec,
    mul_nonsing_inv A hA, one_mulVec]

/-- The inverse of a block matrix, through the Schur complement `S` of the upper left block. -/
theorem inv_fromBlocks₁₁ {S : Matrix n n R} (e : S = D - C * A⁻¹ * B) (hA : IsUnit A.det) (hS : IsUnit S.det) :
    (fromBlocks A B C D)⁻¹ = fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S⁻¹)) (-(S⁻¹ * C * A⁻¹)) S⁻¹ := by
  obtain rfl := sub_eq_iff_eq_add.1 e.symm
  apply inv_eq_right_inv
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hA,
    mul_nonsing_inv_cancel_left _ _ hS, mul_nonsing_inv _ hA, mul_nonsing_inv _ hS]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

/-- **Woodbury's formula**. -/
theorem inv_add_mul (hA : IsUnit A.det) (hS : IsUnit (1 + C * A⁻¹ * B).det) :
    (A + B * C)⁻¹ = A⁻¹ - A⁻¹ * B * (1 + C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
  simpa using add_mul_mul_inv_eq_sub A B 1 C ((isUnit_iff_isUnit_det A).2 hA) isUnit_one
    (by rwa [inv_one, isUnit_iff_isUnit_det])

end Schur

/-- The **Sherman-Morrison formula**. -/
theorem inv_add_vecMulVec {K : Type*} [Field K] (A : Matrix m m K) (hA : IsUnit A.det) (u v : m → K)
    (h : 1 + v ⬝ᵥ A⁻¹ *ᵥ u ≠ 0) :
    (A + vecMulVec u v)⁻¹ = A⁻¹ - (1 + v ⬝ᵥ A⁻¹ *ᵥ u)⁻¹ • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  have : (A + vecMulVec u v) * vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) = (1 + v ⬝ᵥ A⁻¹ *ᵥ u) • vecMulVec u (v ᵥ* A⁻¹) := by
    rw [Matrix.add_mul, vecMulVec_mul_vecMulVec, mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec,
      vecMulVec_smul, add_smul, one_smul]
  apply inv_eq_right_inv
  rw [Matrix.mul_sub, Matrix.mul_smul, this, inv_smul_smul₀ h, Matrix.add_mul, mul_nonsing_inv A hA, vecMulVec_mul,
    add_sub_cancel_right]

/-! ## Principal minors -/

/-- Columns that are those of the identity matrix may be deleted, together with their rows. -/
theorem det_eq_det_submatrix (M : Matrix n n R) {f : m → n} (hf : Injective f)
    (h : ∀ j ∉ Set.range f, ∀ i, M i j = (1 : Matrix n n R) i j) : M.det = (M.submatrix f f).det := by
  refine (congrArg det (ext fun i j => ?_)).trans ((det_one_add_mul_comm ((M - 1).submatrix id f)
    ((1 : Matrix n n R).submatrix f id)).trans (congrArg det (ext fun i j => ?_)))
  · by_cases hj : j ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hj
      simp [mul_apply, one_apply, hf.eq_iff]
    · simp [mul_apply, one_apply, h j hj, show ∀ k, f k ≠ j from fun k e => hj ⟨k, e⟩]
  · simp [mul_apply, one_apply, hf.eq_iff]

/-- The expansion of a determinant into principal minors. -/
theorem det_diagonal_add (d : n → R) (A : Matrix n n R) :
    (diagonal d + A).det = ∑ s : Finset n, (∏ i ∈ sᶜ, d i) * (A.submatrix ((↑) : s → n) ((↑) : s → n)).det := by
  rw [add_comm, det_add]
  refine sum_congr rfl fun s _ => ?_
  have := det_mul_row (fun j => if j ∈ sᶜ then d j else 1) (of fun i j => if j ∈ s then A i j else (1 : Matrix n n R) i j)
  rw [det_eq_det_submatrix (of fun i j => if j ∈ s then A i j else (1 : Matrix n n R) i j)
    (f := ((↑) : s → n)) Subtype.val_injective fun j hj i => ite_eq_right fun h => hj ⟨⟨j, h⟩, rfl⟩,
    prod_ite_mem, univ_inter] at this
  refine (congrArg det (ext fun i j => ?_)).trans (this.trans (congrArg _ (congrArg det (ext fun i j => ite_eq_left j.2))))
  by_cases hj : j ∈ s <;> by_cases e : i = j <;> simp [hj, e]

theorem det_one_add (A : Matrix n n R) :
    (1 + A).det = ∑ s : Finset n, (A.submatrix ((↑) : s → n) ((↑) : s → n)).det := by
  simpa only [diagonal_one, prod_const_one, one_mul] using det_diagonal_add (fun _ => 1) A

end Matrix
