import Shared.LinearAlgebra.SpectralTheorem

/-! # What a diagonalization tells

The facts are proved for any diagonalization `h : A.IsDiagonalization U d`. For a Hermitian matrix,
`hA.isDiagonalization` is the one by `hA.eigenvectors` and `hA.eigenvalues`. -/

noncomputable section

open scoped ComplexOrder
open RCLike (re)

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B U V : Matrix n n 𝕜} {d e : n → ℝ}

theorem isDiagonalization_diagonal (d : n → ℝ) : (diagonal fun i => (d i : 𝕜)).IsDiagonalization 1 d :=
  ⟨one_mem _, by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩

theorem isDiagonalization_one (hU : U ∈ unitaryGroup n 𝕜) : IsDiagonalization 1 U fun _ => 1 :=
  .of_cols hU.1 fun i => by rw [one_mulVec, one_smul]

theorem isDiagonalization_zero (hU : U ∈ unitaryGroup n 𝕜) : IsDiagonalization 0 U fun _ => 0 :=
  .of_cols hU.1 fun i => by rw [zero_mulVec, zero_smul]

theorem isDiagonalization_smul_one (hU : U ∈ unitaryGroup n 𝕜) (c : ℝ) : IsDiagonalization (c • 1) U fun _ => c :=
  .of_cols hU.1 fun i => by rw [smul_mulVec, one_mulVec]

namespace IsDiagonalization

theorem eq (h : A.IsDiagonalization U d) : A = U * diagonal (fun i => (d i : 𝕜)) * Uᴴ := h.2

theorem conjTranspose_mul_self (h : A.IsDiagonalization U d) : Uᴴ * U = 1 := h.1.1

theorem mul_conjTranspose_self (h : A.IsDiagonalization U d) : U * Uᴴ = 1 := h.1.2

/-- Matrices with the same eigenvectors and eigenvalues are equal. -/
theorem unique (h : A.IsDiagonalization U d) (h' : B.IsDiagonalization U e) (hde : ∀ i, d i = e i) : A = B := by
  rw [h.eq, h'.eq, funext hde]

theorem congr (h : A.IsDiagonalization U d) (hde : ∀ i, d i = e i) : A.IsDiagonalization U e := funext hde ▸ h

theorem mul_eq (h : A.IsDiagonalization U d) : A * U = U * diagonal fun i => (d i : 𝕜) := by
  rw [h.eq, Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.mul_one]

theorem conjTranspose_mul_eq (h : A.IsDiagonalization U d) : Uᴴ * A = diagonal (fun i => (d i : 𝕜)) * Uᴴ := by
  rw [h.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.one_mul]

theorem conj_eq (h : A.IsDiagonalization U d) : Uᴴ * A * U = diagonal fun i => (d i : 𝕜) := by
  rw [h.conjTranspose_mul_eq, Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.mul_one]

theorem isHermitian (h : A.IsDiagonalization U d) : A.IsHermitian :=
  h.eq ▸ isHermitian_mul_mul_conjTranspose U (isHermitian_diagonal_iff.2 fun _ => RCLike.conj_ofReal _)

/-- The columns of `U` are eigenvectors. -/
theorem mulVec_col (h : A.IsDiagonalization U d) (i : n) : A *ᵥ Uᵀ i = d i • Uᵀ i := funext fun a => by
  have : (A * U) a i = _ := congrFun₂ h.mul_eq a i
  rwa [mul_diagonal, mul_comm (U a i), ← RCLike.real_smul_eq_coe_mul] at this

/-- The columns of `U` are orthonormal. -/
theorem star_col_dotProduct (h : A.IsDiagonalization U d) (i j : n) :
    star (Uᵀ i) ⬝ᵥ Uᵀ j = if i = j then 1 else 0 :=
  conjTranspose_mul_self_eq_one_iff_cols.1 h.conjTranspose_mul_self i j

theorem star_col_dotProduct_self (h : A.IsDiagonalization U d) (i : n) : star (Uᵀ i) ⬝ᵥ Uᵀ i = 1 :=
  (h.star_col_dotProduct i i).trans (ite_eq_left rfl)

theorem sum_norm_sq_col (h : A.IsDiagonalization U d) (i : n) : ∑ a, ‖Uᵀ i a‖ ^ 2 = 1 :=
  RCLike.ofReal_injective (K := 𝕜) <| by
    rw [← star_dotProduct_self_eq_ofReal_sum, h.star_col_dotProduct_self, RCLike.ofReal_one]

theorem col_ne_zero (h : A.IsDiagonalization U d) (i : n) : Uᵀ i ≠ 0 := fun h0 => by
  simpa [h0] using h.star_col_dotProduct_self i

theorem re_col_dotProduct_mulVec (h : A.IsDiagonalization U d) (i : n) : re (star (Uᵀ i) ⬝ᵥ A *ᵥ Uᵀ i) = d i := by
  rw [h.mulVec_col, dotProduct_smul, h.star_col_dotProduct_self, RCLike.smul_re, RCLike.one_re, mul_one]

theorem apply_eq (h : A.IsDiagonalization U d) (a b : n) : A a b = ∑ i, (d i : 𝕜) * (U a i * star (U b i)) := by
  rw [h.eq, mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_diagonal, conjTranspose_apply, mul_comm (U a i), mul_assoc]

/-- `A = ∑ dᵢ uᵢ uᵢᴴ`. -/
theorem eq_sum (h : A.IsDiagonalization U d) : A = ∑ i, d i • vecMulVec (Uᵀ i) (star (Uᵀ i)) := by
  ext a b
  rw [h.apply_eq, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (RCLike.real_smul_eq_coe_mul _ _).symm

/-! ## Arithmetic -/

protected theorem add (h : A.IsDiagonalization U d) (h' : B.IsDiagonalization U e) :
    (A + B).IsDiagonalization U fun i => d i + e i :=
  .of_cols h.1.1 fun i => by rw [add_mulVec, h.mulVec_col, h'.mulVec_col, add_smul]

protected theorem sub (h : A.IsDiagonalization U d) (h' : B.IsDiagonalization U e) :
    (A - B).IsDiagonalization U fun i => d i - e i :=
  .of_cols h.1.1 fun i => by rw [sub_mulVec, h.mulVec_col, h'.mulVec_col, sub_smul]

protected theorem neg (h : A.IsDiagonalization U d) : (-A).IsDiagonalization U fun i => -d i :=
  .of_cols h.1.1 fun i => by rw [neg_mulVec, h.mulVec_col, neg_smul]

protected theorem smul (h : A.IsDiagonalization U d) (c : ℝ) : (c • A).IsDiagonalization U fun i => c * d i :=
  .of_cols h.1.1 fun i => by rw [smul_mulVec, h.mulVec_col, smul_smul]

protected theorem mul (h : A.IsDiagonalization U d) (h' : B.IsDiagonalization U e) :
    (A * B).IsDiagonalization U fun i => d i * e i :=
  .of_cols h.1.1 fun i => by rw [← mulVec_mulVec, h'.mulVec_col, mulVec_smul, h.mulVec_col, smul_smul, mul_comm]

protected theorem pow (h : A.IsDiagonalization U d) (k : ℕ) : (A ^ k).IsDiagonalization U fun i => d i ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using isDiagonalization_one h.1
  | succ k ih => simpa only [pow_succ] using ih.mul h

protected theorem sum {ι : Type*} {A : ι → Matrix n n 𝕜} {d : ι → n → ℝ} (hU : U ∈ unitaryGroup n 𝕜) (s : Finset ι)
    (h : ∀ k ∈ s, (A k).IsDiagonalization U (d k)) : (∑ k ∈ s, A k).IsDiagonalization U fun i => ∑ k ∈ s, d k i :=
  .of_cols hU.1 fun i => by
    rw [sum_mulVec, Finset.sum_smul]; exact Finset.sum_congr rfl fun k hk => (h k hk).mulVec_col i

protected theorem inv (h : A.IsDiagonalization U d) (hd : ∀ i, d i ≠ 0) :
    A⁻¹.IsDiagonalization U fun i => (d i)⁻¹ :=
  ⟨h.1, inv_eq_right_inv <| (h.mul (e := fun i => (d i)⁻¹) ⟨h.1, rfl⟩).unique (isDiagonalization_one h.1)
    fun i => mul_inv_cancel₀ (hd i)⟩

theorem unitary_conj (h : A.IsDiagonalization U d) (hV : V ∈ unitaryGroup n 𝕜) :
    (V * A * Vᴴ).IsDiagonalization (V * U) d :=
  ⟨mul_mem hV h.1, by rw [h.eq]; simp only [conjTranspose_mul, Matrix.mul_assoc]⟩

protected theorem transpose (h : A.IsDiagonalization U d) : Aᵀ.IsDiagonalization Uᴴᵀ d := by
  refine ⟨transpose_mem_unitaryGroup_iff.2 (Unitary.star_mem h.1), ?_⟩
  have : Uᴴᵀᴴ = Uᵀ := Matrix.ext fun _ _ => star_star _
  rw [h.eq, transpose_mul, transpose_mul, diagonal_transpose, this, Matrix.mul_assoc]

protected theorem submatrix [Fintype m] [DecidableEq m] (h : A.IsDiagonalization U d) (σ : m ≃ n) :
    (A.submatrix σ σ).IsDiagonalization (U.submatrix σ σ) fun i => d (σ i) := by
  refine ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, h.conjTranspose_mul_self, submatrix_one_equiv]
  · rw [h.eq, ← submatrix_mul_equiv _ _ _ σ, ← submatrix_mul_equiv _ _ _ σ, submatrix_diagonal_equiv]
    rfl

/-- The eigenvalues may be listed in any order. -/
theorem permute (h : A.IsDiagonalization U d) (σ : n ≃ n) : A.IsDiagonalization (U.submatrix id σ) fun i => d (σ i) :=
  .of_cols (conjTranspose_mul_self_eq_one_iff_cols.2 fun i j =>
    (h.star_col_dotProduct (σ i) (σ j)).trans (by simp only [σ.injective.eq_iff])) fun i => h.mulVec_col (σ i)

open Kronecker in
protected theorem kronecker [Fintype m] [DecidableEq m] {B V : Matrix m m 𝕜} {e : m → ℝ} (h : A.IsDiagonalization U d)
    (h' : B.IsDiagonalization V e) : (A ⊗ₖ B).IsDiagonalization (U ⊗ₖ V) fun p => d p.1 * e p.2 := by
  refine ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, h.conjTranspose_mul_self,
      h'.conjTranspose_mul_self, one_kronecker_one]
  · rw [h.eq, h'.eq, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal, conjTranspose_kronecker]
    simp only [RCLike.ofReal_mul]

protected theorem fromBlocks [Fintype m] [DecidableEq m] {B V : Matrix m m 𝕜} {e : m → ℝ} (h : A.IsDiagonalization U d)
    (h' : B.IsDiagonalization V e) : (fromBlocks A 0 0 B).IsDiagonalization (fromBlocks U 0 0 V) (Sum.elim d e) := by
  have : (fun i => ((Sum.elim d e i : ℝ) : 𝕜)) = Sum.elim (fun i => (d i : 𝕜)) fun i => (e i : 𝕜) :=
    funext fun i => by cases i <;> rfl
  rw [IsDiagonalization, mem_unitaryGroup_iff', star_eq_conjTranspose, this, ← fromBlocks_diagonal]
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, h.conjTranspose_mul_self, h'.conjTranspose_mul_self, fromBlocks_one, ← h.eq, ← h'.eq, and_self]

protected theorem blockDiagonal [Fintype m] [DecidableEq m] {A U : m → Matrix n n 𝕜} {d : m → n → ℝ}
    (h : ∀ k, (A k).IsDiagonalization (U k) (d k)) :
    (blockDiagonal A).IsDiagonalization (blockDiagonal U) fun p => d p.2 p.1 := by
  refine ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun k => (h k).conjTranspose_mul_self)
  · rw [← blockDiagonal_diagonal fun k i => (d k i : 𝕜), blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_mul]
    exact congrArg _ (funext fun k => (h k).eq)

/-! ## Trace, determinant and the quadratic form -/

theorem trace_eq (h : A.IsDiagonalization U d) : A.trace = ∑ i, (d i : 𝕜) := by
  rw [h.eq, trace_mul_cycle, h.conjTranspose_mul_self, Matrix.one_mul, trace_diagonal]

theorem re_trace_eq (h : A.IsDiagonalization U d) : re A.trace = ∑ i, d i := by
  rw [h.trace_eq, ← RCLike.ofReal_sum, RCLike.ofReal_re]

theorem trace_mul_eq (h : A.IsDiagonalization U d) (B : Matrix n n 𝕜) :
    (A * B).trace = ∑ i, (d i : 𝕜) * (Uᴴ * B * U) i i := by
  rw [h.eq, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun i _ => diagonal_mul _ _ _ _

theorem det_eq (h : A.IsDiagonalization U d) : A.det = ∏ i, (d i : 𝕜) := by
  rw [h.eq, det_mul_comm, ← Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.one_mul, det_diagonal]

theorem dotProduct_mulVec_eq (h : A.IsDiagonalization U d) (v : n → 𝕜) :
    star v ⬝ᵥ A *ᵥ v = ((∑ i, d i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 : ℝ) : 𝕜) := by
  have : star v ᵥ* U = star (Uᴴ *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [h.eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, this, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, mul_left_comm, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_mul,
    RCLike.ofReal_pow]

theorem re_dotProduct_mulVec_eq (h : A.IsDiagonalization U d) (v : n → 𝕜) :
    re (star v ⬝ᵥ A *ᵥ v) = ∑ i, d i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  rw [h.dotProduct_mulVec_eq, RCLike.ofReal_re]

/-- Parseval's identity for the eigenvectors. -/
theorem sum_norm_sq (h : A.IsDiagonalization U d) (v : n → 𝕜) : ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  simpa only [re_dotProduct_smul_one_mulVec, one_mul] using
    ((isDiagonalization_smul_one h.1 1).re_dotProduct_mulVec_eq v).symm

theorem posSemidef_iff (h : A.IsDiagonalization U d) : A.PosSemidef ↔ ∀ i, 0 ≤ d i :=
  ⟨fun hA i => h.re_col_dotProduct_mulVec i ▸ hA.re_dotProduct_nonneg _,
    fun hd => .of_re_dotProduct_nonneg h.isHermitian fun v =>
      h.re_dotProduct_mulVec_eq v ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)⟩

theorem exists_coeff_ne_zero (h : A.IsDiagonalization U d) {v : n → 𝕜} (hv : v ≠ 0) : ∃ i, (Uᴴ *ᵥ v) i ≠ 0 :=
  Function.ne_iff.1 fun (h0 : Uᴴ *ᵥ v = 0) => hv <| by
    rw [← one_mulVec v, ← h.mul_conjTranspose_self, ← mulVec_mulVec, h0, mulVec_zero]

theorem posDef_iff (h : A.IsDiagonalization U d) : A.PosDef ↔ ∀ i, 0 < d i := by
  refine ⟨fun hA i => h.re_col_dotProduct_mulVec i ▸ hA.re_dotProduct_pos (h.col_ne_zero i),
    fun hd => .of_re_dotProduct_pos h.isHermitian fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_coeff_ne_zero hv
  rw [h.re_dotProduct_mulVec_eq]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hd i) (pow_pos (norm_pos_iff.2 hi) 2)⟩

/-- The list `d` holds all the eigenvalues. -/
theorem hasEigenvalue_iff (h : A.IsDiagonalization U d) {μ : 𝕜} :
    (∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v) ↔ ∃ i, (d i : 𝕜) = μ := by
  refine ⟨fun ⟨v, hv, e⟩ => (h.exists_coeff_ne_zero hv).imp fun i hi => mul_right_cancel₀ hi ?_,
    fun ⟨i, e⟩ => ⟨_, h.col_ne_zero i, by rw [h.mulVec_col, ← e, RCLike.real_smul_eq_coe_smul (K := 𝕜)]⟩⟩
  rw [← mulVec_diagonal (fun i => (d i : 𝕜)), mulVec_mulVec, ← h.conjTranspose_mul_eq, ← mulVec_mulVec, e, mulVec_smul]
  rfl

end IsDiagonalization

/-! ## The same for `hA.eigenvalues` -/

namespace IsHermitian

theorem sum_eigenvalues (hA : A.IsHermitian) : ∑ i, hA.eigenvalues i = re A.trace := hA.isDiagonalization.re_trace_eq.symm

theorem ofReal_re_trace (hA : A.IsHermitian) : (re A.trace : 𝕜) = A.trace := by
  rw [← hA.sum_eigenvalues, RCLike.ofReal_sum, hA.trace_eq_sum_eigenvalues]

theorem sum_eigenvalues_pow (hA : A.IsHermitian) (k : ℕ) : ∑ i, hA.eigenvalues i ^ k = re (A ^ k).trace :=
  (hA.isDiagonalization.pow k).re_trace_eq.symm

/-- `hA.eigenvalues` lists exactly the eigenvalues. -/
theorem hasEigenvalue_iff (hA : A.IsHermitian) {μ : 𝕜} :
    (∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v) ↔ ∃ i, (hA.eigenvalues i : 𝕜) = μ := hA.isDiagonalization.hasEigenvalue_iff

end IsHermitian

theorem PosSemidef.eigenvalues_le_re_trace (hA : A.PosSemidef) (i : n) : hA.1.eigenvalues i ≤ re A.trace :=
  hA.1.sum_eigenvalues ▸ Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem PosDef.isUnit_det (hA : A.PosDef) : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'

end Matrix
