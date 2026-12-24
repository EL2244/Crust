import Shared.LinearAlgebra.Loewner

/-! # Classical theorems on positive semidefinite matrices

Criteria for being positive semidefinite, entrywise products, Schur complements, the monotonicity of the inverse, the
square root and the determinant, and Hadamard's inequality. -/

noncomputable section

open scoped ComplexOrder MatrixOrder
open RCLike (re)

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {A B : Matrix n n 𝕜}

/-! ## Criteria -/

theorem posSemidef_iff_sum_nonneg {A : Matrix n n ℝ} :
    A.PosSemidef ↔ (∀ i j, A j i = A i j) ∧ ∀ x : n → ℝ, 0 ≤ ∑ i, ∑ j, x i * A i j * x j := by
  simp only [posSemidef_iff_dotProduct_mulVec, IsHermitian.ext_iff, star_trivial, dotProduct, mulVec, Finset.mul_sum,
    mul_assoc]

theorem posSemidef_of_dotProduct (v : n → m → 𝕜) : (of fun i j => star (v i) ⬝ᵥ v j).PosSemidef :=
  posSemidef_conjTranspose_mul_self (of v)ᵀ

theorem PosSemidef.exists_eq_dotProduct (hA : A.PosSemidef) : ∃ v : n → n → 𝕜, ∀ i j, A i j = star (v i) ⬝ᵥ v j := by
  obtain ⟨X, rfl⟩ := hA.exists_eq_conjTranspose_mul_self
  exact ⟨fun i k => X k i, fun _ _ => rfl⟩

theorem PosSemidef.exists_eq_sum_vecMulVec (hA : A.PosSemidef) :
    ∃ v : n → n → 𝕜, A = ∑ k, vecMulVec (v k) (star (v k)) := by
  obtain ⟨X, rfl⟩ := hA.exists_eq_conjTranspose_mul_self
  refine ⟨fun k => star (X k), Matrix.ext fun i j => ?_⟩
  simp only [star_star, Matrix.sum_apply]
  rfl

/-- A diagonally dominant Hermitian matrix with a nonnegative diagonal is positive semidefinite. The sum includes the
diagonal entry. -/
theorem IsHermitian.posSemidef_of_sum_norm_le (hA : A.IsHermitian) (h : ∀ i, ∑ j, ‖A i j‖ ≤ 2 * re (A i i)) :
    A.PosSemidef := by
  classical
  refine hA.isDiagonalization.posSemidef_iff.2 fun k => ?_
  have hv := hA.mulVec_eigenvectors k
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hA.isDiagonalization.col_ne_zero k)
  generalize hA.eigenvectorsᵀ k = v at hv hl
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) ⟨k, Finset.mem_univ k⟩
  have e : ((hA.eigenvalues k : 𝕜) - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_mul, ← RCLike.real_smul_eq_coe_mul]
    exact congrArg (· - _) (congrFun hv i).symm
  have b : ‖(hA.eigenvalues k : 𝕜) - A i i‖ ≤ ∑ j, ‖A i j‖ - ‖A i i‖ := by
    refine le_of_mul_le_mul_right ?_ ((norm_pos_iff.2 hl).trans_le (hi l (Finset.mem_univ l)))
    rw [← norm_mul, e, ← Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (norm_nonneg _)))
  have r := (abs_le.1 (RCLike.abs_re_le_norm ((hA.eigenvalues k : 𝕜) - A i i))).1
  rw [map_sub, RCLike.ofReal_re] at r
  linarith [h i, RCLike.re_le_norm (A i i)]

/-- Schur's product theorem, for any number of factors. -/
theorem posSemidef_entrywise_prod {ι : Type*} (s : Finset ι) {A : ι → Matrix n n 𝕜} (h : ∀ k ∈ s, (A k).PosSemidef) :
    (of fun i j => ∏ k ∈ s, A k i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (PosSemidef.one (n := Unit) (R := 𝕜)).submatrix fun _ : n => ()
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (h k (Finset.mem_insert_self k s)).hadamard (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem PosSemidef.entrywise_pow (hA : A.PosSemidef) (k : ℕ) : (of fun i j => A i j ^ k).PosSemidef := by
  simpa only [Finset.prod_const, Finset.card_range] using posSemidef_entrywise_prod (Finset.range k) fun _ _ => hA

/-! ## Block matrices -/

theorem posSemidef_fromBlocks_zero_iff {D : Matrix m m 𝕜} :
    (fromBlocks A 0 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef := by
  classical
  exact ⟨fun h => ⟨h.submatrix Sum.inl, h.submatrix Sum.inr⟩, fun ⟨hA, hD⟩ =>
    (hA.1.isDiagonalization.fromBlocks hD.1.isDiagonalization).posSemidef_iff.2
      (Sum.rec hA.eigenvalues_nonneg hD.eigenvalues_nonneg)⟩

theorem posSemidef_blockDiagonal_iff [DecidableEq m] {A : m → Matrix n n 𝕜} :
    (blockDiagonal A).PosSemidef ↔ ∀ k, (A k).PosSemidef := by
  classical
  refine ⟨fun h k => ?_, fun h => (IsDiagonalization.blockDiagonal fun k => (h k).1.isDiagonalization).posSemidef_iff.2
    fun p => (h p.2).eigenvalues_nonneg p.1⟩
  have e : (blockDiagonal A).submatrix (·, k) (·, k) = A k := Matrix.ext fun i j => blockDiagonal_apply_eq A i j k
  exact e ▸ h.submatrix _

variable [DecidableEq n]

theorem posSemidef_conjTranspose_mul_mul_iff {X : Matrix n m 𝕜} {Y : Matrix m n 𝕜} (h : X * Y = 1) :
    (Xᴴ * A * X).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun k => ?_, fun k => k.conjTranspose_mul_mul_same X⟩
  have : ((X * Y)ᴴ * A * (X * Y)).PosSemidef := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using k.conjTranspose_mul_mul_same Y
  rwa [h, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at this

/-- A block matrix with a positive definite corner is positive semidefinite exactly when the Schur complement is. -/
theorem PosDef.posSemidef_fromBlocks₁₁ (hA : A.PosDef) (X : Matrix n m 𝕜) (D : Matrix m m 𝕜) :
    (fromBlocks A X Xᴴ D).PosSemidef ↔ Xᴴ * A⁻¹ * X ≤ D :=
  letI := hA.isUnit.invertible
  hA.fromBlocks₁₁ X D

theorem PosDef.posSemidef_fromBlocks₂₂ (hA : A.PosDef) (D : Matrix m m 𝕜) (X : Matrix m n 𝕜) :
    (fromBlocks D X Xᴴ A).PosSemidef ↔ X * A⁻¹ * Xᴴ ≤ D :=
  letI := hA.isUnit.invertible
  hA.fromBlocks₂₂ D X

/-! ## Monotone functions -/

/-- The inverse reverses the order. -/
theorem PosDef.inv_le_inv (hA : A.PosDef) (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have := ((hA.of_le h).posSemidef_fromBlocks₁₁ 1 A⁻¹).symm.trans (hA.inv.posSemidef_fromBlocks₂₂ B 1)
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, nonsing_inv_nonsing_inv _ hA.isUnit_det] at this
  exact this.2 h

theorem IsHermitian.le_of_mul_self_le (hA : A.IsHermitian) (hB : B.PosSemidef) (h : A * A ≤ B * B) : A ≤ B := by
  obtain ⟨U, d, hD⟩ : ∃ U d, (B - A).IsDiagonalization U d := ⟨_, _, (hB.1.sub hA).isDiagonalization⟩
  refine hD.posSemidef_iff.2 fun i => not_lt.1 fun hi => ?_
  have e : B * B - A * A = B * (B - A) + (B - A) * B - (B - A) * (B - A) := by noncomm_ring
  have k := PosSemidef.re_dotProduct_nonneg h (Uᵀ i)
  rw [e] at k
  generalize B - A = D at hD k
  rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, map_sub, map_add, (hD.mul hD).re_col_dotProduct_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ← hD.isHermitian.star_mulVec_dotProduct, hD.mulVec_col, mulVec_smul, dotProduct_smul,
    star_smul, smul_dotProduct, RCLike.smul_re, RCLike.smul_re, star_trivial (d i)] at k
  linarith [mul_nonpos_of_nonpos_of_nonneg hi.le (hB.re_dotProduct_nonneg (Uᵀ i)), mul_pos_of_neg_of_neg hi hi]

/-- The square root preserves the order. -/
theorem PosSemidef.sqrt_le_sqrt (hA : A.PosSemidef) (h : A ≤ B) : A.sqrt ≤ B.sqrt :=
  (posSemidef_sqrt A).1.le_of_mul_self_le (posSemidef_sqrt B) (by rwa [hA.sqrt_mul_self, (hA.of_le h).sqrt_mul_self])

/-! ## Determinants -/

theorem IsHermitian.prod_eigenvalues (hA : A.IsHermitian) : ∏ i, hA.eigenvalues i = re A.det := by
  rw [hA.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]

theorem PosSemidef.det_le_det (hA : A.PosSemidef) (h : A ≤ B) : A.det ≤ B.det := by
  by_cases h0 : A.det = 0
  · exact h0 ▸ (hA.of_le h).det_nonneg
  have hP := hA.posDef_iff_det_ne_zero.2 h0
  have h₁ := hP.posDef_sqrt.inv.1.conj_le_conj h
  rw [hP.inv_sqrt_conj] at h₁
  have hC := isHermitian_one.of_le h₁
  have h₂ : 1 ≤ (A.sqrt⁻¹ * B * A.sqrt⁻¹).det := by
    rw [hC.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, ← RCLike.ofReal_one, RCLike.ofReal_le_ofReal]
    exact Finset.prod_const_one.ge.trans (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ =>
      hC.smul_one_le_iff.1 (by rwa [one_smul]) i)
  have h₃ := congrArg det hP.inv_sqrt_conj
  refine (le_mul_of_one_le_right hA.det_nonneg h₂).trans_eq ?_
  rw [det_mul, det_mul, det_one] at h₃
  rw [det_mul, det_mul]
  linear_combination B.det * h₃

theorem PosSemidef.re_det_le_exp (hA : A.PosSemidef) : re A.det ≤ Real.exp (re A.trace - Fintype.card n) := by
  have : re A.trace - Fintype.card n = ∑ i, (hA.1.eigenvalues i - 1) := by
    rw [Finset.sum_sub_distrib, hA.1.sum_eigenvalues, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [this, Real.exp_sum, ← hA.1.prod_eigenvalues]
  exact Finset.prod_le_prod₀ (fun i _ => hA.eigenvalues_nonneg i) fun i _ => by
    linarith [Real.add_one_le_exp (hA.1.eigenvalues i - 1)]

/-- **Hadamard's inequality** for a positive semidefinite matrix. -/
theorem PosSemidef.re_det_le_prod_diag (hA : A.PosSemidef) : re A.det ≤ ∏ i, re (A i i) := by
  by_cases h0 : A.det = 0
  · rw [h0, map_zero]; exact Finset.prod_nonneg fun i _ => (RCLike.nonneg_iff.1 hA.diag_nonneg).1
  have pos (i) : 0 < re (A i i) := (RCLike.pos_iff.1 (hA.posDef_iff_det_ne_zero.2 h0).diag_pos).1
  obtain ⟨w, hw⟩ : ∃ w : n → ℝ, ∀ i, w i * re (A i i) * w i = 1 := ⟨fun i => (√(re (A i i)))⁻¹, fun i => by
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (pos i).le, inv_mul_cancel₀ (pos i).ne']⟩
  have h := (hA.conjTranspose_mul_mul_same (diagonal fun i => (w i : 𝕜))).re_det_le_exp
  rw [(isDiagonalization_diagonal w).isHermitian.eq, det_mul, det_mul, det_diagonal, ← RCLike.ofReal_prod] at h
  simp only [trace, diag_apply, mul_diagonal, diagonal_mul, map_sum, RCLike.re_mul_ofReal, RCLike.re_ofReal_mul, hw,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_self, Real.exp_zero] at h
  have e : (∏ i, w i) * (∏ i, re (A i i)) * ∏ i, w i = 1 := by
    simp only [← Finset.prod_mul_distrib, hw, Finset.prod_const_one]
  calc re A.det = ((∏ i, w i) * re A.det * ∏ i, w i) * ∏ i, re (A i i) := by linear_combination (-re A.det) * e
    _ ≤ _ := mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => (pos i).le) h

/-- **Hadamard's inequality**, squared. -/
theorem norm_det_sq_le_prod (X : Matrix n n 𝕜) : ‖X.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖X i j‖ ^ 2 := by
  simpa only [det_mul, det_conjTranspose, mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, map_sum,
    ← RCLike.ofReal_pow, RCLike.ofReal_re] using (posSemidef_self_mul_conjTranspose X).re_det_le_prod_diag

/-- **Hadamard's inequality**: a determinant is at most the product of the lengths of the rows. -/
theorem norm_det_le_prod_l2Norm (X : Matrix n n 𝕜) : ‖X.det‖ ≤ ∏ i, l2Norm (X i) := by
  simp only [l2Norm, EuclideanSpace.norm_eq]
  rw [← Real.sqrt_prod _ fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖X i j‖]
  exact Real.le_sqrt_of_sq_le X.norm_det_sq_le_prod

end Matrix
