import Shared.LinearAlgebra.MatrixFunctions
import Shared.LinearAlgebra.OperatorNormBounds
import Shared.LinearAlgebra.Frobenius

/-! # Singular values

The operator and Frobenius norms in terms of eigenvalues and singular values, the trace method, the singular value
decomposition and the polar decomposition. -/

noncomputable section

open Finset RCLike
open scoped ComplexOrder

namespace Matrix

variable {𝕜 l m n ι : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [Fintype ι] [DecidableEq ι] {c : ℝ}

/-- A singular value decomposition `A = U Σ Vᴴ`: the columns of `U` are orthonormal, so are those of `V`, and `Σ` is
the diagonal matrix with the nonnegative entries `σ`. -/
structure IsSVD (A : Matrix m n 𝕜) (U : Matrix m ι 𝕜) (σ : ι → ℝ) (V : Matrix n ι 𝕜) : Prop where
  left : Uᴴ * U = 1
  right : Vᴴ * V = 1
  nonneg : ∀ i, 0 ≤ σ i
  eq : A = U * diagonal (fun i => (σ i : 𝕜)) * Vᴴ

namespace IsSVD

variable {A : Matrix m n 𝕜} {U : Matrix m ι 𝕜} {σ : ι → ℝ} {V : Matrix n ι 𝕜}

theorem conjTranspose (h : A.IsSVD U σ V) : Aᴴ.IsSVD V σ U where
  left := h.right
  right := h.left
  nonneg := h.nonneg
  eq := by
    rw [h.eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isDiagonalization_diagonal σ).isHermitian.eq, Matrix.mul_assoc]

theorem mul_right (h : A.IsSVD U σ V) : A * V = U * diagonal fun i => (σ i : 𝕜) := by
  rw [h.eq, Matrix.mul_assoc, h.right, Matrix.mul_one]

theorem left_mul (h : A.IsSVD U σ V) : Uᴴ * A = diagonal (fun i => (σ i : 𝕜)) * Vᴴ := by
  rw [h.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.left, Matrix.one_mul]

theorem isometry_mul [DecidableEq m] (h : A.IsSVD U σ V) {W : Matrix l m 𝕜} (hW : Wᴴ * W = 1) :
    (W * A).IsSVD (W * U) σ V where
  left := by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, h.left]
  right := h.right
  nonneg := h.nonneg
  eq := by rw [h.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem apply_eq (h : A.IsSVD U σ V) (a : m) (b : n) : A a b = ∑ i, (σ i : 𝕜) * (U a i * star (V b i)) := by
  rw [h.eq, mul_apply]
  exact sum_congr rfl fun i _ => by rw [mul_diagonal, conjTranspose_apply]; ring

/-- The decomposition as a sum of matrices of rank one. -/
theorem eq_sum (h : A.IsSVD U σ V) : A = ∑ i, σ i • vecMulVec (Uᵀ i) (star (Vᵀ i)) := by
  ext a b
  rw [h.apply_eq, Matrix.sum_apply]
  exact sum_congr rfl fun i _ => (real_smul_eq_coe_mul _ _).symm

theorem conjTranspose_mul_self (h : A.IsSVD U σ V) : Aᴴ * A = V * diagonal (fun i => ((σ i ^ 2 : ℝ) : 𝕜)) * Vᴴ := by
  rw [h.conjTranspose.eq, Matrix.mul_assoc, h.left_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V, diagonal_mul_diagonal]
  simp only [sq, ofReal_mul]

theorem opNorm_le_iff (h : A.IsSVD U σ V) (hc : 0 ≤ c) : A.opNorm ≤ c ↔ ∀ i, σ i ≤ c := by
  rw [h.eq, opNorm_mul_coisometry _ (by rw [conjTranspose_conjTranspose, h.right]), opNorm_isometry_mul h.left,
    opNorm_diagonal_le_iff hc]
  simp only [norm_ofReal, abs_of_nonneg (h.nonneg _)]

theorem frobeniusNorm_sq (h : A.IsSVD U σ V) : A.frobeniusNorm ^ 2 = ∑ i, σ i ^ 2 := by
  rw [h.eq, frobeniusNorm_mul_coisometry _ (by rw [conjTranspose_conjTranspose, h.right]),
    frobeniusNorm_isometry_mul h.left, frobeniusNorm_diagonal, l2Norm_ofReal, l2Norm_sq_real]

theorem opNorm_mul_le_one (h : A.IsSVD U σ V) : (U * Vᴴ).opNorm ≤ 1 := by
  rw [opNorm_isometry_mul h.left, opNorm_conjTranspose]
  exact opNorm_le_one_of_isometry h.right

variable [DecidableEq n]

theorem cfc_eq (h : A.IsSVD U σ V) {f : ℝ → ℝ} (hf : f 0 = 0) :
    cfc (fun x => f (√x)) (Aᴴ * A) = V * diagonal (fun i => (f (σ i) : 𝕜)) * Vᴴ := by
  rw [h.conjTranspose_mul_self, (isDiagonalization_diagonal _).isHermitian.cfc_isometry_conj h.right
    (by rw [Real.sqrt_zero, hf]), cfc_diagonal]
  simp only [Real.sqrt_sq (h.nonneg _)]

theorem sqrt_eq (h : A.IsSVD U σ V) : (Aᴴ * A).sqrt = V * diagonal (fun i => (σ i : 𝕜)) * Vᴴ :=
  (posSemidef_conjTranspose_mul_self A).sqrt_eq_cfc.trans (h.cfc_eq (f := fun x => x) rfl)

/-- Every singular value decomposition lists the singular values, apart from zeros. -/
theorem sum_singularValues (h : A.IsSVD U σ V) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ j, f (A.singularValues j) = ∑ i, f (σ i) := by
  refine ((isHermitian_conjTranspose_mul_self A).re_trace_cfc fun x => f (√x)).symm.trans ?_
  rw [h.cfc_eq hf, trace_mul_cycle, h.right, Matrix.one_mul, trace_diagonal, ← ofReal_sum, ofReal_re]

end IsSVD

variable [DecidableEq n]

/-! ## Norms of Hermitian matrices -/

section Hermitian

variable {A U : Matrix n n 𝕜} {d : n → ℝ}

theorem IsDiagonalization.opNorm_le_iff (h : A.IsDiagonalization U d) (hc : 0 ≤ c) : A.opNorm ≤ c ↔ ∀ i, |d i| ≤ c := by
  rw [h.eq, opNorm_isometry_conj h.conjTranspose_mul_self, opNorm_diagonal_le_iff hc]
  simp only [norm_ofReal]

theorem IsDiagonalization.abs_le_opNorm (h : A.IsDiagonalization U d) (i : n) : |d i| ≤ A.opNorm :=
  (h.opNorm_le_iff (opNorm_nonneg A)).1 le_rfl i

theorem IsDiagonalization.exists_abs_eq_opNorm [Nonempty n] (h : A.IsDiagonalization U d) : ∃ i, |d i| = A.opNorm := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |d i|) univ_nonempty
  exact ⟨i, le_antisymm (h.abs_le_opNorm i) ((h.opNorm_le_iff (abs_nonneg _)).2 fun j => hi j (mem_univ j))⟩

theorem IsDiagonalization.frobeniusNorm_sq (h : A.IsDiagonalization U d) : A.frobeniusNorm ^ 2 = ∑ i, d i ^ 2 := by
  rw [h.eq, frobeniusNorm_isometry_conj h.conjTranspose_mul_self, frobeniusNorm_diagonal, l2Norm_ofReal, l2Norm_sq_real]

/-- The singular values of a Hermitian matrix are the absolute values of its eigenvalues. -/
theorem IsDiagonalization.sum_singularValues (h : A.IsDiagonalization U d) (f : ℝ → ℝ) :
    ∑ j, f (A.singularValues j) = ∑ i, f |d i| := by
  have h' : (Aᴴ * A).IsDiagonalization U fun i => d i * d i := by rw [h.isHermitian.eq]; exact h.mul h
  simpa only [singularValues, Real.sqrt_mul_self_eq_abs] using h'.sum_eigenvalues fun x => f (√x)

/-- The norm of a Hermitian matrix is the largest absolute value of an eigenvalue. -/
theorem IsHermitian.opNorm_le_iff_abs_eigenvalues_le (hA : A.IsHermitian) (hc : 0 ≤ c) :
    A.opNorm ≤ c ↔ ∀ i, |hA.eigenvalues i| ≤ c :=
  hA.isDiagonalization.opNorm_le_iff hc

theorem IsHermitian.abs_eigenvalues_le_opNorm (hA : A.IsHermitian) (i : n) : |hA.eigenvalues i| ≤ A.opNorm :=
  hA.isDiagonalization.abs_le_opNorm i

theorem IsHermitian.exists_abs_eigenvalues_eq_opNorm [Nonempty n] (hA : A.IsHermitian) :
    ∃ i, |hA.eigenvalues i| = A.opNorm :=
  hA.isDiagonalization.exists_abs_eq_opNorm

theorem IsHermitian.opNorm_cfc_le (hA : A.IsHermitian) {f : ℝ → ℝ} (hc : 0 ≤ c) (h : ∀ i, |f (hA.eigenvalues i)| ≤ c) :
    (cfc f A).opNorm ≤ c :=
  ((hA.isDiagonalization_cfc f).opNorm_le_iff hc).2 h

theorem IsHermitian.opNorm_pow (hA : A.IsHermitian) {k : ℕ} (hk : k ≠ 0) : (A ^ k).opNorm = A.opNorm ^ k := by
  refine le_antisymm (opNorm_pow_le A k) ?_
  obtain _ | _ := isEmpty_or_nonempty n
  · rw [Subsingleton.elim A 0, opNorm_zero, zero_pow hk]; positivity
  obtain ⟨i, hi⟩ := hA.exists_abs_eigenvalues_eq_opNorm
  rw [← hi, ← abs_pow]
  exact (hA.isDiagonalization.pow k).abs_le_opNorm i

theorem PosSemidef.opNorm_le_re_trace (hA : A.PosSemidef) : A.opNorm ≤ re A.trace :=
  (hA.isHermitian.opNorm_le_iff_abs_eigenvalues_le (RCLike.nonneg_iff.1 hA.trace_nonneg).1).2 fun i =>
    (abs_of_nonneg (hA.eigenvalues_nonneg i)).trans_le (hA.eigenvalues_le_re_trace i)

theorem PosSemidef.opNorm_pow_le_re_trace (hA : A.PosSemidef) {k : ℕ} (hk : k ≠ 0) : A.opNorm ^ k ≤ re (A ^ k).trace :=
  hA.isHermitian.opNorm_pow hk ▸ (hA.pow k).opNorm_le_re_trace

/-- The trace method. -/
theorem opNorm_pow_le_re_trace (A : Matrix m n 𝕜) {k : ℕ} (hk : k ≠ 0) : A.opNorm ^ (2 * k) ≤ re ((Aᴴ * A) ^ k).trace := by
  rw [pow_mul, ← opNorm_conjTranspose_mul_self]
  exact (posSemidef_conjTranspose_mul_self A).opNorm_pow_le_re_trace hk

theorem IsHermitian.opNorm_pow_le_re_trace (hA : A.IsHermitian) {k : ℕ} (hk : k ≠ 0) :
    A.opNorm ^ (2 * k) ≤ re (A ^ (2 * k)).trace := by
  rw [pow_mul A, sq A]
  simpa only [hA.eq] using Matrix.opNorm_pow_le_re_trace A hk

end Hermitian

/-! ## Singular values and norms -/

section

variable (A : Matrix m n 𝕜)

@[simp] theorem singularValues_nonneg (j : n) : 0 ≤ A.singularValues j := Real.sqrt_nonneg _

positivity_lemma singularValues_nonneg

theorem singularValues_sq (j : n) : A.singularValues j ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues j :=
  Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg A j)

theorem isDiagonalization_singularValues_sq :
    (Aᴴ * A).IsDiagonalization (isHermitian_conjTranspose_mul_self A).eigenvectors fun j => A.singularValues j ^ 2 :=
  (isHermitian_conjTranspose_mul_self A).isDiagonalization.congr fun j => (singularValues_sq A j).symm

/-- Each singular value is the factor by which some unit vector is stretched. -/
theorem exists_l2Norm_mulVec_eq_singularValues (j : n) : ∃ v, l2Norm v = 1 ∧ l2Norm (A *ᵥ v) = A.singularValues j := by
  have h := isDiagonalization_singularValues_sq A
  refine ⟨_, l2Norm_eq_one_iff.2 (h.star_col_dotProduct_self j), ?_⟩
  rw [← sq_eq_sq₀ (l2Norm_nonneg _) (singularValues_nonneg A j), l2Norm_mulVec_sq, h.re_col_dotProduct_mulVec]

/-- The operator norm is the largest singular value. -/
theorem opNorm_le_iff_singularValues_le {A : Matrix m n 𝕜} (hc : 0 ≤ c) : A.opNorm ≤ c ↔ ∀ j, A.singularValues j ≤ c := by
  rw [← sq_le_sq₀ (opNorm_nonneg A) hc, ← opNorm_conjTranspose_mul_self,
    (isDiagonalization_singularValues_sq A).opNorm_le_iff (sq_nonneg c)]
  exact forall_congr' fun j => by rw [abs_of_nonneg (sq_nonneg _), sq_le_sq₀ (singularValues_nonneg A j) hc]

theorem singularValues_le_opNorm (j : n) : A.singularValues j ≤ A.opNorm :=
  (opNorm_le_iff_singularValues_le (opNorm_nonneg A)).1 le_rfl j

theorem exists_singularValues_eq_opNorm [Nonempty n] : ∃ j, A.singularValues j = A.opNorm := by
  obtain ⟨j, -, hj⟩ := exists_max_image univ A.singularValues univ_nonempty
  exact ⟨j, le_antisymm (singularValues_le_opNorm A j)
    ((opNorm_le_iff_singularValues_le (singularValues_nonneg A j)).2 fun i => hj i (mem_univ i))⟩

/-- The operator norm is attained. -/
theorem exists_l2Norm_mulVec_eq_opNorm [Nonempty n] : ∃ v, l2Norm v = 1 ∧ l2Norm (A *ᵥ v) = A.opNorm := by
  obtain ⟨j, hj⟩ := exists_singularValues_eq_opNorm A
  exact hj ▸ exists_l2Norm_mulVec_eq_singularValues A j

theorem sum_singularValues_pow (k : ℕ) : ∑ j, A.singularValues j ^ (2 * k) = re ((Aᴴ * A) ^ k).trace := by
  simp only [pow_mul, ((isDiagonalization_singularValues_sq A).pow k).re_trace_eq]

theorem sum_singularValues_sq : ∑ j, A.singularValues j ^ 2 = A.frobeniusNorm ^ 2 := by
  rw [frobeniusNorm_sq_eq_re_trace, (isDiagonalization_singularValues_sq A).re_trace_eq]

/-- `A` and `Aᴴ` have the same singular values, apart from zeros. -/
theorem sum_singularValues_conjTranspose [DecidableEq m] (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (Aᴴ.singularValues i) = ∑ j, f (A.singularValues j) := by
  simp only [singularValues, conjTranspose_conjTranspose]
  exact sum_eigenvalues_mul_conjTranspose_comm (f := fun x => f (√x)) A (by rw [Real.sqrt_zero, hf])

theorem singularValues_isometry_mul [DecidableEq m] {V : Matrix l m 𝕜} (hV : Vᴴ * V = 1) (A : Matrix m n 𝕜) :
    (V * A).singularValues = A.singularValues := by
  have e : (V * A)ᴴ * (V * A) = Aᴴ * A := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  unfold singularValues
  simp only [e]

/-! ## Existence of the singular value decomposition -/

/-- The left singular vectors: the images of the eigenvectors of `Aᴴ A`, normalized unless they vanish. -/
private theorem exists_left : ∃ u : n → m → 𝕜,
    (∀ i, A.singularValues i ≠ 0 → ∀ j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
    ∀ a b, A a b =
      ∑ j, u j a * (A.singularValues j : 𝕜) * star ((isHermitian_conjTranspose_mul_self A).eigenvectors b j) := by
  have h := isDiagonalization_singularValues_sq A
  generalize (isHermitian_conjTranspose_mul_self A).eigenvectors = E at h ⊢
  generalize A.singularValues = σ at h ⊢
  have gram (i j : n) : star ((A * E)ᵀ i) ⬝ᵥ (A * E)ᵀ j = if i = j then ((σ i ^ 2 : ℝ) : 𝕜) else 0 := by
    have : (A * E)ᴴ * (A * E) = diagonal fun i => ((σ i ^ 2 : ℝ) : 𝕜) := by
      rw [← h.conj_eq]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    exact congrFun (congrFun this i) j
  refine ⟨fun j => (σ j : 𝕜)⁻¹ • (A * E)ᵀ j, fun i hi j => ?_, fun a b => ?_⟩
  · have : (σ i : 𝕜) ≠ 0 := ofReal_ne_zero.2 hi
    rw [star_smul, smul_dotProduct, dotProduct_smul, gram, star_def, RCLike.conj_inv, conj_ofReal]
    split_ifs with e
    · subst e; simp only [smul_eq_mul, ofReal_pow]; field_simp
    · rw [smul_zero, smul_zero]
  · have e : A = A * E * Eᴴ := by rw [Matrix.mul_assoc, h.mul_conjTranspose_self, Matrix.mul_one]
    refine (congrFun (congrFun e a) b).trans (sum_congr rfl fun j _ => congrArg (· * star (E b j)) ?_)
    by_cases hj : σ j = 0
    · have : (A * E)ᵀ j = 0 := dotProduct_star_self_eq_zero.1 (by rw [gram, hj]; simp)
      rw [hj, ofReal_zero, mul_zero]
      exact congrFun this a
    · show (A * E) a j = (σ j : 𝕜)⁻¹ * (A * E) a j * σ j
      rw [mul_right_comm, inv_mul_cancel₀ (ofReal_ne_zero.2 hj), one_mul]

/-- The singular value decomposition, indexed by the nonzero singular values. -/
theorem exists_isSVD : ∃ U V, A.IsSVD U (fun j : {j // A.singularValues j ≠ 0} => A.singularValues j) V := by
  obtain ⟨u, hu, hA⟩ := exists_left A
  refine ⟨of fun a j => u j a, of fun b j => (isHermitian_conjTranspose_mul_self A).eigenvectors b j, ?_, ?_,
    fun _ => singularValues_nonneg A _, ?_⟩
  · exact conjTranspose_mul_self_eq_one_iff_cols.2 fun i j => (hu i i.2 j).trans (if_congr Subtype.ext_iff.symm rfl rfl)
  · exact conjTranspose_mul_self_eq_one_iff_cols.2 fun i j =>
      ((isDiagonalization_singularValues_sq A).star_col_dotProduct i j).trans (if_congr Subtype.ext_iff.symm rfl rfl)
  · ext a b
    rw [hA, mul_apply, ← sum_filter_of_ne (p := fun j => A.singularValues j ≠ 0) fun j _ h h0 => h (by simp [h0]),
      sum_subtype (p := fun j => A.singularValues j ≠ 0) _ (by simp)]
    exact sum_congr rfl fun j _ => by rw [mul_diagonal]; rfl

/-- The singular value decomposition of a matrix with at least as many rows as columns. -/
theorem exists_isSVD_of_card_le (h : Fintype.card n ≤ Fintype.card m) :
    ∃ U, A.IsSVD U A.singularValues (isHermitian_conjTranspose_mul_self A).eigenvectors := by
  obtain ⟨u, hu, hA⟩ := exists_left A
  obtain ⟨U, hU, e⟩ := exists_isometry_extension h {j | A.singularValues j ≠ 0} u
    fun i hi j _ => hu i (mem_filter.1 hi).2 j
  refine ⟨U, hU, (isDiagonalization_singularValues_sq A).conjTranspose_mul_self, singularValues_nonneg A, ?_⟩
  ext a b
  rw [hA, mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply]
  by_cases hj : A.singularValues j = 0
  · rw [hj, ofReal_zero, mul_zero, mul_zero]
  · rw [← e j (mem_filter.2 ⟨mem_univ j, hj⟩), transpose_apply]

/-! ## The polar decomposition -/

theorem IsSVD.polar {A : Matrix m n 𝕜} {U : Matrix m ι 𝕜} {σ : ι → ℝ} {V : Matrix n ι 𝕜} (h : A.IsSVD U σ V) :
    A = U * Vᴴ * (Aᴴ * A).sqrt ∧ (U * Vᴴ)ᴴ * A = (Aᴴ * A).sqrt := by
  rw [h.sqrt_eq, Matrix.mul_assoc V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc V, h.left_mul,
    Matrix.mul_assoc U, ← Matrix.mul_assoc Vᴴ, h.right, Matrix.one_mul, ← Matrix.mul_assoc U]
  exact ⟨h.eq, rfl⟩

/-- The polar decomposition of any matrix, with a contraction. -/
theorem exists_polar_contraction :
    ∃ W : Matrix m n 𝕜, W.opNorm ≤ 1 ∧ A = W * (Aᴴ * A).sqrt ∧ Wᴴ * A = (Aᴴ * A).sqrt := by
  obtain ⟨U, V, h⟩ := exists_isSVD A
  exact ⟨_, h.opNorm_mul_le_one, h.polar⟩

/-- The polar decomposition of a matrix with at least as many rows as columns, with an isometry. -/
theorem exists_polar_isometry (h : Fintype.card n ≤ Fintype.card m) :
    ∃ W : Matrix m n 𝕜, Wᴴ * W = 1 ∧ A = W * (Aᴴ * A).sqrt := by
  obtain ⟨U, h⟩ := exists_isSVD_of_card_le A h
  refine ⟨_, ?_, h.polar.1⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h.left, Matrix.one_mul,
    (isDiagonalization_singularValues_sq A).mul_conjTranspose_self]

end

/-- The polar decomposition of a square matrix. -/
theorem exists_polar_unitary (A : Matrix n n 𝕜) : ∃ U ∈ unitaryGroup n 𝕜, A = U * (Aᴴ * A).sqrt :=
  (exists_polar_isometry A le_rfl).imp fun _ h => ⟨mem_unitaryGroup_iff'.2 h.1, h.2⟩

/-- The singular value decomposition of a square matrix. -/
theorem exists_svd_unitary (A : Matrix n n 𝕜) : ∃ U ∈ unitaryGroup n 𝕜, ∃ V ∈ unitaryGroup n 𝕜,
    A = U * diagonal (fun i => (A.singularValues i : 𝕜)) * Vᴴ := by
  obtain ⟨U, h⟩ := exists_isSVD_of_card_le A le_rfl
  exact ⟨U, mem_unitaryGroup_iff'.2 h.left, _, mem_unitaryGroup_iff'.2 h.right, h.eq⟩

/-- Two lists of vectors with the same Gram matrix differ by an isometry. -/
theorem exists_isometry_mul_eq_of_gram_eq {A : Matrix m l 𝕜} {B : Matrix n l 𝕜} (hcard : Fintype.card n ≤ Fintype.card m)
    (h : Aᴴ * A = Bᴴ * B) : ∃ W : Matrix m n 𝕜, Wᴴ * W = 1 ∧ W * B = A := by
  obtain ⟨W, hW, e⟩ := exists_polar_isometry (A * Bᴴ) hcard
  rw [(posSemidef_self_mul_conjTranspose B).sqrt_eq_of_mul_self_eq (by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc B Aᴴ, ← Matrix.mul_assoc Aᴴ, h]
    simp only [Matrix.mul_assoc])] at e
  refine ⟨W, hW, sub_eq_zero.1 (frobeniusNorm_eq_zero.1 (sq_eq_zero_iff.1 ?_))⟩
  have cross : ((W * B)ᴴ * A).trace = (Bᴴ * B).trace := by
    rw [conjTranspose_mul, trace_mul_cycle, e, trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, trace_mul_comm]
  rw [frobeniusNorm_sub_sq, frobeniusNorm_isometry_mul hW, cross, frobeniusNorm_sq_eq_re_trace,
    frobeniusNorm_sq_eq_re_trace, h]
  ring

end Matrix
