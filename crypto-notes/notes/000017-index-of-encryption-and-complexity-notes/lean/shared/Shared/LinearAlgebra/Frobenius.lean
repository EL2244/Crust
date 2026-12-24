import Shared.LinearAlgebra.OperatorNorm

/-! # The Frobenius norm

It is the Euclidean length of the list of entries, and its inner product is `trace (Aᴴ * B)`. -/

noncomputable section

open Finset RCLike
open scoped Kronecker

namespace Matrix

variable {𝕜 l m n m' n' ι : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

theorem frobeniusNorm_eq_l2Norm (A : Matrix m n 𝕜) : A.frobeniusNorm = l2Norm fun p : m × n => A p.1 p.2 := by
  rw [l2Norm_def, Fintype.sum_prod_type, frobeniusNorm_def]

private theorem trace_eq_dotProduct (A B : Matrix m n 𝕜) :
    (Aᴴ * B).trace = star (fun p : m × n => A p.1 p.2) ⬝ᵥ fun p => B p.1 p.2 := by
  rw [dotProduct, Fintype.sum_prod_type_right]
  rfl

theorem frobeniusNorm_sq (A : Matrix m n 𝕜) : A.frobeniusNorm ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobeniusNorm_def, Real.sq_sqrt (by positivity)]

theorem frobeniusNorm_sq_real (A : Matrix m n ℝ) : A.frobeniusNorm ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobeniusNorm_sq, Real.norm_eq_abs, sq_abs]

theorem frobeniusNorm_sq_eq_sum_rows (A : Matrix m n 𝕜) : A.frobeniusNorm ^ 2 = ∑ i, l2Norm (A i) ^ 2 := by
  simp only [frobeniusNorm_sq, l2Norm_sq]

theorem frobeniusNorm_sq_eq_sum_cols (A : Matrix m n 𝕜) : A.frobeniusNorm ^ 2 = ∑ j, l2Norm (fun i => A i j) ^ 2 := by
  simp only [frobeniusNorm_sq, l2Norm_sq]
  exact sum_comm

theorem trace_conjTranspose_mul_self_eq_frobeniusNorm_sq (A : Matrix m n 𝕜) :
    (Aᴴ * A).trace = ((A.frobeniusNorm ^ 2 : ℝ) : 𝕜) := by
  rw [trace_eq_dotProduct, star_dotProduct_self_eq_l2Norm_sq, frobeniusNorm_eq_l2Norm]

theorem frobeniusNorm_sq_eq_re_trace (A : Matrix m n 𝕜) : A.frobeniusNorm ^ 2 = re (Aᴴ * A).trace := by
  rw [trace_conjTranspose_mul_self_eq_frobeniusNorm_sq, ofReal_re]

/-! ## It is a norm -/

theorem norm_apply_le_frobeniusNorm (A : Matrix m n 𝕜) (i : m) (j : n) : ‖A i j‖ ≤ A.frobeniusNorm :=
  (norm_apply_le_opNorm A i j).trans (opNorm_le_frobeniusNorm A)

@[simp] theorem frobeniusNorm_zero : (0 : Matrix m n 𝕜).frobeniusNorm = 0 := by simp [frobeniusNorm_def]

@[simp] theorem frobeniusNorm_eq_zero {A : Matrix m n 𝕜} : A.frobeniusNorm = 0 ↔ A = 0 :=
  ⟨fun h => Matrix.ext fun i j => norm_le_zero_iff.1 (h ▸ norm_apply_le_frobeniusNorm A i j),
    fun h => h ▸ frobeniusNorm_zero⟩

@[simp] theorem frobeniusNorm_neg (A : Matrix m n 𝕜) : (-A).frobeniusNorm = A.frobeniusNorm := by
  simp only [frobeniusNorm_def, neg_apply, norm_neg]

@[simp] theorem frobeniusNorm_transpose (A : Matrix m n 𝕜) : Aᵀ.frobeniusNorm = A.frobeniusNorm := by
  rw [frobeniusNorm_def, frobeniusNorm_def]
  exact congrArg Real.sqrt sum_comm

@[simp] theorem frobeniusNorm_conjTranspose (A : Matrix m n 𝕜) : Aᴴ.frobeniusNorm = A.frobeniusNorm := by
  rw [← frobeniusNorm_transpose A]
  simp only [frobeniusNorm_def, conjTranspose_apply, transpose_apply, star_def, norm_conj]

theorem frobeniusNorm_sub_comm (A B : Matrix m n 𝕜) : (A - B).frobeniusNorm = (B - A).frobeniusNorm := by
  rw [← neg_sub, frobeniusNorm_neg]

theorem frobeniusNorm_smul (a : 𝕜) (A : Matrix m n 𝕜) : (a • A).frobeniusNorm = ‖a‖ * A.frobeniusNorm := by
  simp only [frobeniusNorm_eq_l2Norm]
  exact l2Norm_smul a fun p : m × n => A p.1 p.2

theorem frobeniusNorm_real_smul (a : ℝ) (A : Matrix m n 𝕜) : (a • A).frobeniusNorm = |a| * A.frobeniusNorm := by
  rw [real_smul_eq_coe_smul (K := 𝕜), frobeniusNorm_smul, norm_ofReal]

theorem frobeniusNorm_add_le (A B : Matrix m n 𝕜) : (A + B).frobeniusNorm ≤ A.frobeniusNorm + B.frobeniusNorm := by
  simp only [frobeniusNorm_eq_l2Norm]
  exact l2Norm_add_le (fun p : m × n => A p.1 p.2) fun p => B p.1 p.2

theorem frobeniusNorm_sub_le (A B : Matrix m n 𝕜) : (A - B).frobeniusNorm ≤ A.frobeniusNorm + B.frobeniusNorm := by
  simpa only [frobeniusNorm_neg, sub_eq_add_neg] using frobeniusNorm_add_le A (-B)

theorem frobeniusNorm_sub_le_add_sub (A B C : Matrix m n 𝕜) :
    (A - C).frobeniusNorm ≤ (A - B).frobeniusNorm + (B - C).frobeniusNorm :=
  sub_add_sub_cancel A B C ▸ frobeniusNorm_add_le _ _

theorem frobeniusNorm_sum_le (s : Finset ι) (A : ι → Matrix m n 𝕜) :
    (∑ k ∈ s, A k).frobeniusNorm ≤ ∑ k ∈ s, (A k).frobeniusNorm := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons]; exact (frobeniusNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-! ## The inner product -/

theorem frobeniusNorm_add_sq (A B : Matrix m n 𝕜) :
    (A + B).frobeniusNorm ^ 2 = A.frobeniusNorm ^ 2 + 2 * re (Aᴴ * B).trace + B.frobeniusNorm ^ 2 := by
  simp only [frobeniusNorm_eq_l2Norm, trace_eq_dotProduct]
  exact l2Norm_add_sq (fun p : m × n => A p.1 p.2) fun p => B p.1 p.2

theorem frobeniusNorm_sub_sq (A B : Matrix m n 𝕜) :
    (A - B).frobeniusNorm ^ 2 = A.frobeniusNorm ^ 2 - 2 * re (Aᴴ * B).trace + B.frobeniusNorm ^ 2 := by
  simp only [frobeniusNorm_eq_l2Norm, trace_eq_dotProduct]
  exact l2Norm_sub_sq (fun p : m × n => A p.1 p.2) fun p => B p.1 p.2

/-- The inequality of Cauchy and Schwarz for the trace. -/
theorem norm_trace_mul_le_frobeniusNorm (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖(A * B).trace‖ ≤ A.frobeniusNorm * B.frobeniusNorm := by
  have h := norm_star_dotProduct_le (fun p : n × m => Aᴴ p.1 p.2) fun p => B p.1 p.2
  rwa [← trace_eq_dotProduct, ← frobeniusNorm_eq_l2Norm, ← frobeniusNorm_eq_l2Norm, conjTranspose_conjTranspose,
    frobeniusNorm_conjTranspose] at h

/-! ## Products -/

theorem frobeniusNorm_mul_le_opNorm_mul (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).frobeniusNorm ≤ A.opNorm * B.frobeniusNorm := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, frobeniusNorm_sq_eq_sum_cols, frobeniusNorm_sq_eq_sum_cols, Finset.mul_sum]
  exact sum_le_sum fun j _ => l2Norm_mulVec_sq_le A fun i => B i j

theorem frobeniusNorm_mul_le_mul_opNorm (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).frobeniusNorm ≤ A.frobeniusNorm * B.opNorm := by
  have h := frobeniusNorm_mul_le_opNorm_mul Bᴴ Aᴴ
  rwa [← conjTranspose_mul, frobeniusNorm_conjTranspose, frobeniusNorm_conjTranspose, opNorm_conjTranspose,
    mul_comm] at h

theorem frobeniusNorm_mul_le (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).frobeniusNorm ≤ A.frobeniusNorm * B.frobeniusNorm :=
  (frobeniusNorm_mul_le_opNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_frobeniusNorm A) (frobeniusNorm_nonneg B))

theorem frobeniusNorm_isometry_mul [DecidableEq m] {V : Matrix l m 𝕜} (hV : Vᴴ * V = 1) (A : Matrix m n 𝕜) :
    (V * A).frobeniusNorm = A.frobeniusNorm := by
  rw [← sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _), frobeniusNorm_sq_eq_re_trace,
    frobeniusNorm_sq_eq_re_trace, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

theorem frobeniusNorm_mul_coisometry [DecidableEq m] (A : Matrix l m 𝕜) {V : Matrix m n 𝕜} (hV : V * Vᴴ = 1) :
    (A * V).frobeniusNorm = A.frobeniusNorm := by
  rw [← frobeniusNorm_conjTranspose, conjTranspose_mul,
    frobeniusNorm_isometry_mul (by rwa [conjTranspose_conjTranspose]), frobeniusNorm_conjTranspose]

theorem frobeniusNorm_isometry_conj [DecidableEq n] {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) (A : Matrix n n 𝕜) :
    (V * A * Vᴴ).frobeniusNorm = A.frobeniusNorm := by
  rw [frobeniusNorm_mul_coisometry _ (by rwa [conjTranspose_conjTranspose]), frobeniusNorm_isometry_mul hV]

theorem frobeniusNorm_kronecker (A : Matrix m n 𝕜) (B : Matrix m' n' 𝕜) :
    (A ⊗ₖ B).frobeniusNorm = A.frobeniusNorm * B.frobeniusNorm := by
  rw [← sq_eq_sq₀ (frobeniusNorm_nonneg _) (by positivity), frobeniusNorm_sq_eq_re_trace, conjTranspose_kronecker,
    ← mul_kronecker_mul, trace_kronecker, trace_conjTranspose_mul_self_eq_frobeniusNorm_sq, re_ofReal_mul,
    ← frobeniusNorm_sq_eq_re_trace, mul_pow]

/-! ## Examples and comparisons -/

theorem frobeniusNorm_vecMulVec (u : m → 𝕜) (v : n → 𝕜) : (vecMulVec u v).frobeniusNorm = l2Norm u * l2Norm v :=
  (frobeniusNorm_eq_l2Norm _).trans (l2Norm_tensor u v)

theorem frobeniusNorm_diagonal [DecidableEq n] (d : n → 𝕜) : (diagonal d).frobeniusNorm = l2Norm d := by
  rw [frobeniusNorm_def, l2Norm_def]
  refine congrArg Real.sqrt (sum_congr rfl fun i _ => ?_)
  rw [sum_eq_single_of_mem i (mem_univ i) fun j _ h => by simp [h.symm], diagonal_apply_eq]

theorem frobeniusNorm_one [DecidableEq n] : (1 : Matrix n n 𝕜).frobeniusNorm = √(Fintype.card n) := by
  rw [← diagonal_one, frobeniusNorm_diagonal, l2Norm_const, norm_one, mul_one]

theorem _root_.IsStarProjection.frobeniusNorm_sq {P : Matrix n n 𝕜} (hP : IsStarProjection P) :
    P.frobeniusNorm ^ 2 = re P.trace := by
  rw [frobeniusNorm_sq_eq_re_trace, hP.isHermitian.eq, hP.mul_self]

theorem frobeniusNorm_le_opNorm_mul_sqrt_card (A : Matrix m n 𝕜) : A.frobeniusNorm ≤ A.opNorm * √(Fintype.card n) := by
  classical
  simpa only [Matrix.mul_one, frobeniusNorm_one] using frobeniusNorm_mul_le_opNorm_mul A (1 : Matrix n n 𝕜)

theorem frobeniusNorm_le_of_norm_apply_le {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    A.frobeniusNorm ≤ √(Fintype.card m * Fintype.card n) * c := by
  rw [frobeniusNorm_eq_l2Norm, ← Nat.cast_mul, ← Fintype.card_prod]
  exact l2Norm_le_sqrt_card_mul hc fun p => h p.1 p.2

theorem frobeniusNorm_submatrix_le (A : Matrix m n 𝕜) {f : m' → m} {g : n' → n} (hf : f.Injective) (hg : g.Injective) :
    (A.submatrix f g).frobeniusNorm ≤ A.frobeniusNorm := by
  simp only [frobeniusNorm_eq_l2Norm]
  exact l2Norm_comp_le (fun p : m × n => A p.1 p.2) (hf.prodMap hg)

theorem frobeniusNorm_submatrix_equiv (A : Matrix m n 𝕜) (e : m' ≃ m) (f : n' ≃ n) :
    (A.submatrix e f).frobeniusNorm = A.frobeniusNorm := by
  rw [frobeniusNorm_def, frobeniusNorm_def]
  exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ fun i => f.sum_comp fun j => ‖A (e i) j‖ ^ 2)

theorem norm_trace_le_card_mul_opNorm (A : Matrix n n 𝕜) : ‖A.trace‖ ≤ Fintype.card n * A.opNorm :=
  (norm_sum_le _ _).trans <| (sum_le_sum fun i _ => norm_apply_le_opNorm A i i).trans_eq <| by
    rw [sum_const, nsmul_eq_mul, card_univ]

end Matrix
