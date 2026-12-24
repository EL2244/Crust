import Shared.LinearAlgebra.SingularValues

/-! # The trace norm

The trace norm is dual to the operator norm: `‖A‖₁` is the largest value of `tr (B A)` with `‖B‖ ≤ 1`. Most of its
properties follow from this. -/

noncomputable section

open Finset RCLike
open scoped ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {𝕜 l m n m' n' ι : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {c : ℝ}

@[simp] theorem traceNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.traceNorm :=
  sum_nonneg fun j _ => singularValues_nonneg A j

positivity_lemma traceNorm_nonneg

theorem trace_sqrt_eq_traceNorm (A : Matrix m n 𝕜) : (Aᴴ * A).sqrt.trace = (A.traceNorm : 𝕜) := by
  rw [(posSemidef_conjTranspose_mul_self A).sqrt_eq_cfc]
  exact ((isHermitian_conjTranspose_mul_self A).trace_cfc _).trans (ofReal_sum _ _).symm

theorem traceNorm_eq_re_trace_sqrt (A : Matrix m n 𝕜) : A.traceNorm = re (Aᴴ * A).sqrt.trace := by
  rw [trace_sqrt_eq_traceNorm, ofReal_re]

theorem traceNorm_eq_sum_sqrt {A : Matrix m n 𝕜} {U : Matrix n n 𝕜} {d : n → ℝ} (h : (Aᴴ * A).IsDiagonalization U d) :
    A.traceNorm = ∑ j, √(d j) :=
  h.sum_eigenvalues _

theorem IsSVD.traceNorm_eq [Fintype ι] [DecidableEq ι] {A : Matrix m n 𝕜} {U : Matrix m ι 𝕜} {σ : ι → ℝ}
    {V : Matrix n ι 𝕜} (h : A.IsSVD U σ V) : A.traceNorm = ∑ i, σ i :=
  h.sum_singularValues (fun x => x) rfl

/-! ## Duality with the operator norm -/

theorem norm_trace_mul_le_opNorm_mul_traceNorm (B : Matrix n m 𝕜) (A : Matrix m n 𝕜) :
    ‖(B * A).trace‖ ≤ B.opNorm * A.traceNorm := by
  obtain ⟨U, V, h⟩ := exists_isSVD A
  have hB : (Vᴴ * (B * U)).opNorm ≤ B.opNorm :=
    (opNorm_mul_le_right ((opNorm_conjTranspose V).trans_le (opNorm_le_one_of_isometry h.right)) _).trans
      (opNorm_mul_le_left B (opNorm_le_one_of_isometry h.left))
  rw [h.traceNorm_eq, Finset.mul_sum, congrArg (B * ·) h.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [diag_apply, mul_diagonal, norm_mul, norm_ofReal, abs_of_nonneg (h.nonneg i)]
  exact mul_le_mul_of_nonneg_right ((norm_apply_le_opNorm _ i i).trans hB) (h.nonneg i)

theorem norm_trace_mul_le_traceNorm {B : Matrix n m 𝕜} (hB : B.opNorm ≤ 1) (A : Matrix m n 𝕜) :
    ‖(B * A).trace‖ ≤ A.traceNorm :=
  (norm_trace_mul_le_opNorm_mul_traceNorm B A).trans (mul_le_of_le_one_left (traceNorm_nonneg A) hB)

theorem re_trace_mul_le_traceNorm {B : Matrix n m 𝕜} (hB : B.opNorm ≤ 1) (A : Matrix m n 𝕜) :
    re (B * A).trace ≤ A.traceNorm :=
  (re_le_norm _).trans (norm_trace_mul_le_traceNorm hB A)

theorem norm_trace_le_traceNorm (A : Matrix n n 𝕜) : ‖A.trace‖ ≤ A.traceNorm := by
  simpa only [Matrix.one_mul] using norm_trace_mul_le_traceNorm opNorm_one_le A

/-- The trace norm is attained by a contraction. -/
theorem exists_trace_mul_eq_traceNorm (A : Matrix m n 𝕜) :
    ∃ B : Matrix n m 𝕜, B.opNorm ≤ 1 ∧ (B * A).trace = (A.traceNorm : 𝕜) := by
  obtain ⟨W, hW, -, e⟩ := exists_polar_contraction A
  exact ⟨Wᴴ, (opNorm_conjTranspose W).trans_le hW, by rw [e, trace_sqrt_eq_traceNorm]⟩

/-- For a square matrix, it is attained by a unitary. -/
theorem exists_unitary_trace_mul_eq_traceNorm (A : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜, (U * A).trace = (A.traceNorm : 𝕜) := by
  obtain ⟨W, hW, e⟩ := exists_polar_isometry A le_rfl
  refine ⟨Wᴴ, mem_unitaryGroup_iff.2 (by rwa [star_eq_conjTranspose, conjTranspose_conjTranspose]), ?_⟩
  rw [congrArg (Wᴴ * ·) e, ← Matrix.mul_assoc, hW, Matrix.one_mul, trace_sqrt_eq_traceNorm]

theorem traceNorm_le_iff {A : Matrix m n 𝕜} :
    A.traceNorm ≤ c ↔ ∀ B : Matrix n m 𝕜, B.opNorm ≤ 1 → re (B * A).trace ≤ c := by
  refine ⟨fun h B hB => (re_trace_mul_le_traceNorm hB A).trans h, fun h => ?_⟩
  obtain ⟨B, hB, e⟩ := exists_trace_mul_eq_traceNorm A
  simpa only [e, ofReal_re] using h B hB

/-! ## It is a norm -/

theorem frobeniusNorm_le_traceNorm (A : Matrix m n 𝕜) : A.frobeniusNorm ≤ A.traceNorm :=
  le_of_sq_le_sq (sum_singularValues_sq A ▸ sum_sq_le_sq_sum_of_nonneg fun j _ => singularValues_nonneg A j)
    (traceNorm_nonneg A)

theorem opNorm_le_traceNorm (A : Matrix m n 𝕜) : A.opNorm ≤ A.traceNorm :=
  (opNorm_le_frobeniusNorm A).trans (frobeniusNorm_le_traceNorm A)

@[simp] theorem traceNorm_zero : (0 : Matrix m n 𝕜).traceNorm = 0 :=
  le_antisymm (traceNorm_le_iff.2 fun B _ => by simp) (traceNorm_nonneg _)

@[simp] theorem traceNorm_eq_zero {A : Matrix m n 𝕜} : A.traceNorm = 0 ↔ A = 0 :=
  ⟨fun h => opNorm_eq_zero.1 (le_antisymm (h ▸ opNorm_le_traceNorm A) (opNorm_nonneg A)), fun h => h ▸ traceNorm_zero⟩

@[simp] theorem traceNorm_neg (A : Matrix m n 𝕜) : (-A).traceNorm = A.traceNorm := by
  simp only [traceNorm_eq_re_trace_sqrt, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

@[simp] theorem traceNorm_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) : Aᴴ.traceNorm = A.traceNorm :=
  sum_singularValues_conjTranspose A (fun x => x) rfl

private theorem traceNorm_transpose_le [DecidableEq m] (A : Matrix m n 𝕜) : Aᵀ.traceNorm ≤ A.traceNorm :=
  traceNorm_le_iff.2 fun B hB => by
    rw [← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]
    exact re_trace_mul_le_traceNorm ((opNorm_transpose B).trans_le hB) A

@[simp] theorem traceNorm_transpose [DecidableEq m] (A : Matrix m n 𝕜) : Aᵀ.traceNorm = A.traceNorm :=
  le_antisymm (traceNorm_transpose_le A) (traceNorm_transpose_le Aᵀ)

theorem traceNorm_sub_comm (A B : Matrix m n 𝕜) : (A - B).traceNorm = (B - A).traceNorm := by
  rw [← neg_sub, traceNorm_neg]

/-- The triangle inequality. -/
theorem traceNorm_add_le (A B : Matrix m n 𝕜) : (A + B).traceNorm ≤ A.traceNorm + B.traceNorm :=
  traceNorm_le_iff.2 fun C hC => by
    rw [Matrix.mul_add, trace_add, _root_.map_add]
    exact add_le_add (re_trace_mul_le_traceNorm hC A) (re_trace_mul_le_traceNorm hC B)

theorem traceNorm_sub_le (A B : Matrix m n 𝕜) : (A - B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  simpa only [traceNorm_neg, sub_eq_add_neg] using traceNorm_add_le A (-B)

theorem traceNorm_sub_le_add_sub (A B C : Matrix m n 𝕜) : (A - C).traceNorm ≤ (A - B).traceNorm + (B - C).traceNorm :=
  sub_add_sub_cancel A B C ▸ traceNorm_add_le _ _

theorem traceNorm_sum_le (s : Finset ι) (A : ι → Matrix m n 𝕜) :
    (∑ k ∈ s, A k).traceNorm ≤ ∑ k ∈ s, (A k).traceNorm :=
  traceNorm_le_iff.2 fun C hC => by
    rw [Matrix.mul_sum, trace_sum, map_sum]
    exact sum_le_sum fun k _ => re_trace_mul_le_traceNorm hC (A k)

theorem traceNorm_smul (a : 𝕜) (A : Matrix m n 𝕜) : (a • A).traceNorm = ‖a‖ * A.traceNorm := by
  have e : (a • A)ᴴ * (a • A) = ‖a‖ ^ 2 • (Aᴴ * A) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_def, RCLike.conj_mul, ← ofReal_pow,
      real_smul_eq_coe_smul (K := 𝕜)]
  rw [traceNorm_eq_sum_sqrt (e ▸ (isDiagonalization_singularValues_sq A).smul _), traceNorm, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_pow, Real.sqrt_sq (by positivity)]

theorem traceNorm_real_smul (a : ℝ) (A : Matrix m n 𝕜) : (a • A).traceNorm = |a| * A.traceNorm := by
  rw [real_smul_eq_coe_smul (K := 𝕜), traceNorm_smul, norm_ofReal]

/-! ## Products -/

theorem traceNorm_mul_le_opNorm_mul (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) : (A * B).traceNorm ≤ A.opNorm * B.traceNorm :=
  traceNorm_le_iff.2 fun C hC => by
    rw [← Matrix.mul_assoc]
    exact ((re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_traceNorm _ B)).trans
      (mul_le_mul_of_nonneg_right (opNorm_mul_le_right hC A) (traceNorm_nonneg B))

theorem traceNorm_mul_le_mul_opNorm (A : Matrix m n 𝕜) (B : Matrix n n' 𝕜) : (A * B).traceNorm ≤ A.traceNorm * B.opNorm :=
  traceNorm_le_iff.2 fun C hC => by
    rw [← Matrix.mul_assoc, trace_mul_cycle, mul_comm A.traceNorm]
    exact ((re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_traceNorm _ A)).trans
      (mul_le_mul_of_nonneg_right (opNorm_mul_le_left B hC) (traceNorm_nonneg A))

theorem traceNorm_mul_le_frobeniusNorm (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).traceNorm ≤ A.frobeniusNorm * B.frobeniusNorm :=
  traceNorm_le_iff.2 fun C hC => by
    rw [← Matrix.mul_assoc]
    refine ((re_le_norm _).trans (norm_trace_mul_le_frobeniusNorm _ B)).trans
      (mul_le_mul_of_nonneg_right ?_ (frobeniusNorm_nonneg B))
    exact (frobeniusNorm_mul_le_opNorm_mul C A).trans (mul_le_of_le_one_left (frobeniusNorm_nonneg A) hC)

theorem traceNorm_le_sqrt_card_mul_frobeniusNorm (A : Matrix m n 𝕜) :
    A.traceNorm ≤ √(Fintype.card n) * A.frobeniusNorm := by
  have h := traceNorm_mul_le_frobeniusNorm A (1 : Matrix n n 𝕜)
  rwa [Matrix.mul_one, frobeniusNorm_one, mul_comm] at h

theorem frobeniusNorm_sq_le_opNorm_mul_traceNorm (A : Matrix m n 𝕜) : A.frobeniusNorm ^ 2 ≤ A.opNorm * A.traceNorm := by
  rw [frobeniusNorm_sq_eq_re_trace, ← opNorm_conjTranspose]
  exact (re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_traceNorm _ A)

theorem traceNorm_isometry_mul [DecidableEq m] {V : Matrix l m 𝕜} (hV : Vᴴ * V = 1) (A : Matrix m n 𝕜) :
    (V * A).traceNorm = A.traceNorm := by
  rw [traceNorm, singularValues_isometry_mul hV, traceNorm]

theorem traceNorm_mul_coisometry (A : Matrix m n 𝕜) {V : Matrix n n' 𝕜} (hV : V * Vᴴ = 1) :
    (A * V).traceNorm = A.traceNorm := by
  have := Classical.decEq m
  rw [← traceNorm_conjTranspose, conjTranspose_mul, traceNorm_isometry_mul (by rwa [conjTranspose_conjTranspose]),
    traceNorm_conjTranspose]

theorem traceNorm_isometry_conj {V : Matrix n' n 𝕜} (hV : Vᴴ * V = 1) (A : Matrix n n 𝕜) :
    (V * A * Vᴴ).traceNorm = A.traceNorm := by
  rw [traceNorm_mul_coisometry _ (by rwa [conjTranspose_conjTranspose]), traceNorm_isometry_mul hV]

/-! ## Structured matrices -/

theorem traceNorm_vecMulVec (u : m → 𝕜) (v : n → 𝕜) : (vecMulVec u v).traceNorm = l2Norm u * l2Norm v := by
  refine le_antisymm (traceNorm_le_iff.2 fun B hB => ?_) (opNorm_vecMulVec u v ▸ opNorm_le_traceNorm _)
  rw [mul_vecMulVec, trace_vecMulVec]
  exact ((re_le_norm _).trans (norm_dotProduct_le _ v)).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_one_iff.1 hB u) (l2Norm_nonneg v))

/-- Close vectors have close outer products. -/
theorem traceNorm_vecMulVec_sub_le (u v : n → 𝕜) :
    (vecMulVec u (star u) - vecMulVec v (star v)).traceNorm ≤ l2Norm (u - v) * l2Norm (u + v) := by
  have e : (2 : 𝕜) • (vecMulVec u (star u) - vecMulVec v (star v)) =
      vecMulVec (u - v) (star (u + v)) + vecMulVec (u + v) (star (u - v)) := by
    ext i j
    simp only [smul_apply, sub_apply, add_apply, vecMulVec_apply, Pi.star_apply, Pi.add_apply, Pi.sub_apply, star_add,
      star_sub, smul_eq_mul]
    ring
  have h := traceNorm_add_le (vecMulVec (u - v) (star (u + v))) (vecMulVec (u + v) (star (u - v)))
  rw [← e, traceNorm_smul, RCLike.norm_two, traceNorm_vecMulVec, traceNorm_vecMulVec, l2Norm_star, l2Norm_star] at h
  linarith

theorem traceNorm_diagonal (d : n → 𝕜) : (diagonal d).traceNorm = ∑ i, ‖d i‖ := by
  have e : (diagonal d)ᴴ * diagonal d = diagonal fun i => ((‖d i‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [diagonal_conjTranspose, diagonal_mul_diagonal, Pi.star_apply, star_def, RCLike.conj_mul, ofReal_pow]
  rw [traceNorm_eq_sum_sqrt (e ▸ isDiagonalization_diagonal _)]
  simp only [Real.sqrt_sq (norm_nonneg _)]

theorem traceNorm_kronecker (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) : (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  have h := (isDiagonalization_singularValues_sq A).kronecker (isDiagonalization_singularValues_sq B)
  rw [mul_kronecker_mul, ← conjTranspose_kronecker] at h
  rw [traceNorm_eq_sum_sqrt h, traceNorm, traceNorm, sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← mul_pow, Real.sqrt_sq (by positivity)]

theorem traceNorm_blockDiagonal [DecidableEq l] (A : l → Matrix m n 𝕜) :
    (blockDiagonal A).traceNorm = ∑ k, (A k).traceNorm := by
  have h := IsDiagonalization.blockDiagonal fun k => (isHermitian_conjTranspose_mul_self (A k)).isDiagonalization
  rw [blockDiagonal_mul, ← blockDiagonal_conjTranspose] at h
  exact (traceNorm_eq_sum_sqrt h).trans (Fintype.sum_prod_type_right _)

theorem traceNorm_fromBlocks_zero (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) :
    (fromBlocks A 0 0 B).traceNorm = A.traceNorm + B.traceNorm := by
  have e : (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B = fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have h := (isHermitian_conjTranspose_mul_self A).isDiagonalization.fromBlocks
    (isHermitian_conjTranspose_mul_self B).isDiagonalization
  exact (traceNorm_eq_sum_sqrt (e ▸ h)).trans (Fintype.sum_sum_type _)

theorem traceNorm_submatrix_equiv (A : Matrix m n 𝕜) (e : m' ≃ m) (f : n' ≃ n) :
    (A.submatrix e f).traceNorm = A.traceNorm := by
  have h := (isHermitian_conjTranspose_mul_self A).isDiagonalization.submatrix f
  rw [← submatrix_mul_equiv Aᴴ A f e f, ← conjTranspose_submatrix] at h
  exact (traceNorm_eq_sum_sqrt h).trans (f.sum_comp A.singularValues)

theorem traceNorm_le_sum_norm_apply (A : Matrix m n 𝕜) : A.traceNorm ≤ ∑ i, ∑ j, ‖A i j‖ :=
  traceNorm_le_iff.2 fun B hB => by
    rw [trace_mul_comm]
    refine ((re_le_norm _).trans (norm_sum_le _ _)).trans
      (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) ((norm_apply_le_opNorm B j i).trans hB))

/-! ## Hermitian matrices -/

variable {A U P : Matrix n n 𝕜} {d : n → ℝ}

theorem IsDiagonalization.traceNorm_eq (h : A.IsDiagonalization U d) : A.traceNorm = ∑ i, |d i| :=
  h.sum_singularValues fun x => x

theorem IsHermitian.traceNorm_eq_sum_abs (hA : A.IsHermitian) : A.traceNorm = ∑ i, |hA.eigenvalues i| :=
  hA.isDiagonalization.traceNorm_eq

theorem PosSemidef.traceNorm_eq (hA : A.PosSemidef) : A.traceNorm = re A.trace := by
  rw [hA.isHermitian.traceNorm_eq_sum_abs, ← hA.isHermitian.sum_eigenvalues]
  exact sum_congr rfl fun i _ => abs_of_nonneg (hA.eigenvalues_nonneg i)

/-- If `0 ⪯ P ⪯ 1`, then `tr (P A)` is within `‖A‖₁ / 2` of `tr A / 2`. -/
theorem norm_two_mul_trace_sub_le_traceNorm (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef) (A : Matrix n n 𝕜) :
    ‖2 * (P * A).trace - A.trace‖ ≤ A.traceNorm := by
  have hR : (P - (1 - P)).opNorm ≤ 1 := by
    rw [(hP.isHermitian.sub hP'.isHermitian).opNorm_le_iff_le_smul_one zero_le_one, one_smul]
    exact ⟨(by abel : 1 - P + (1 - P) = 1 - (P - (1 - P))).subst (motive := PosSemidef) (hP'.add hP'),
      (by abel : P + P = 1 - -(P - (1 - P))).subst (motive := PosSemidef) (hP.add hP)⟩
  refine le_of_eq_of_le (congrArg _ ?_) (norm_trace_mul_le_traceNorm hR A)
  simp only [Matrix.sub_mul, trace_sub, Matrix.one_mul]
  ring

/-- For Hermitian `A`, the projection on its positive part attains that bound. -/
theorem IsHermitian.exists_projection_traceNorm (hA : A.IsHermitian) :
    ∃ P : Matrix n n 𝕜, IsStarProjection P ∧ 2 * re (P * A).trace - re A.trace = A.traceNorm := by
  have h := hA.isDiagonalization_cfc fun x => if 0 ≤ x then 1 else 0
  refine ⟨_, .of_isHermitian h.isHermitian ((h.mul h).unique h fun i => by split_ifs <;> simp), ?_⟩
  rw [(h.mul hA.isDiagonalization).re_trace_eq, ← hA.sum_eigenvalues, hA.traceNorm_eq_sum_abs, Finset.mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [abs_of_nonneg hi]; ring
  · rw [abs_of_neg (not_le.1 hi)]; ring

end Matrix
