import Shared.LinearAlgebra.VectorNorm

/-! # The operator norm

The properties of `opNorm` that do not need the spectral theorem. Nearly all follow from two facts:
`l2Norm_mulVec_le`, that `‖A v‖ ≤ ‖A‖ ‖v‖`, and `opNorm_le_bound`, that `‖A‖` is the least such constant. -/

noncomputable section

open Finset RCLike
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 l m n ι : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] {c : ℝ}

/-! ## The defining inequality -/

open scoped Norms.Frobenius in
theorem frobeniusNorm_def (A : Matrix m n 𝕜) : A.frobeniusNorm = √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  simp only [frobeniusNorm, frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two]

@[simp] theorem frobeniusNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.frobeniusNorm :=
  frobeniusNorm_def A ▸ Real.sqrt_nonneg _

theorem l2Norm_mulVec_le_frobeniusNorm (A : Matrix m n 𝕜) (v : n → 𝕜) :
    l2Norm (A *ᵥ v) ≤ A.frobeniusNorm * l2Norm v := by
  have h := l2Norm_le_mul_of_forall (u := A *ᵥ v) (v := fun i => l2Norm (A i)) (l2Norm_nonneg v) fun i => by
    rw [Real.norm_of_nonneg (l2Norm_nonneg _), mul_comm]; exact norm_dotProduct_le (A i) v
  simpa only [l2Norm_real fun i => l2Norm (A i), l2Norm_sq, frobeniusNorm_def, mul_comm] using h

open scoped Norms.L2Operator

theorem opNorm_eq_norm [DecidableEq n] (A : Matrix m n 𝕜) : A.opNorm = ‖A‖ := by
  obtain rfl : ‹DecidableEq n› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [opNorm]

@[simp] theorem opNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.opNorm := by
  classical exact opNorm_eq_norm A ▸ norm_nonneg A

positivity_lemma opNorm_nonneg frobeniusNorm_nonneg

/-- A matrix that stretches no vector by more than `c` has norm at most `c`. -/
theorem opNorm_le_bound {A : Matrix m n 𝕜} (hc : 0 ≤ c) (h : ∀ v, l2Norm (A *ᵥ v) ≤ c * l2Norm v) : A.opNorm ≤ c := by
  classical
  rw [opNorm_eq_norm, l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun v =>
    (l2Norm_eq_norm_toLp (A *ᵥ v.ofLp)).ge.trans ((h v.ofLp).trans_eq (by rw [l2Norm]))

/-- A matrix stretches no vector by more than its norm. -/
theorem l2Norm_mulVec_le (A : Matrix m n 𝕜) (v : n → 𝕜) : l2Norm (A *ᵥ v) ≤ A.opNorm * l2Norm v := by
  classical
  rw [opNorm_eq_norm, l2Norm, l2Norm]
  exact l2_opNorm_mulVec A (WithLp.toLp 2 v)

theorem opNorm_def (A : Matrix m n 𝕜) : A.opNorm = sInf {c | 0 ≤ c ∧ ∀ v, l2Norm (A *ᵥ v) ≤ c * l2Norm v} :=
  .symm <| IsLeast.csInf_eq ⟨⟨opNorm_nonneg A, l2Norm_mulVec_le A⟩, fun _ h => opNorm_le_bound h.1 h.2⟩

theorem l2Norm_mulVec_le_of_opNorm_le {A : Matrix m n 𝕜} (h : A.opNorm ≤ c) (v : n → 𝕜) :
    l2Norm (A *ᵥ v) ≤ c * l2Norm v :=
  (l2Norm_mulVec_le A v).trans (mul_le_mul_of_nonneg_right h (l2Norm_nonneg v))

theorem opNorm_le_iff {A : Matrix m n 𝕜} (hc : 0 ≤ c) : A.opNorm ≤ c ↔ ∀ v, l2Norm (A *ᵥ v) ≤ c * l2Norm v :=
  ⟨l2Norm_mulVec_le_of_opNorm_le, opNorm_le_bound hc⟩

theorem opNorm_le_one_iff {A : Matrix m n 𝕜} : A.opNorm ≤ 1 ↔ ∀ v, l2Norm (A *ᵥ v) ≤ l2Norm v := by
  simp only [opNorm_le_iff zero_le_one, one_mul]

theorem opNorm_le_iff_sq {A : Matrix m n 𝕜} (hc : 0 ≤ c) :
    A.opNorm ≤ c ↔ ∀ v, l2Norm (A *ᵥ v) ^ 2 ≤ c ^ 2 * l2Norm v ^ 2 :=
  (opNorm_le_iff hc).trans <| forall_congr' fun v => by
    rw [← mul_pow, sq_le_sq₀ (l2Norm_nonneg _) (mul_nonneg hc (l2Norm_nonneg v))]

theorem opNorm_sq_le_iff {A : Matrix m n 𝕜} (hc : 0 ≤ c) :
    A.opNorm ^ 2 ≤ c ↔ ∀ v, l2Norm (A *ᵥ v) ^ 2 ≤ c * l2Norm v ^ 2 := by
  rw [← Real.le_sqrt (opNorm_nonneg A) hc, opNorm_le_iff_sq (Real.sqrt_nonneg c), Real.sq_sqrt hc]

theorem l2Norm_mulVec_sq_le (A : Matrix m n 𝕜) (v : n → 𝕜) : l2Norm (A *ᵥ v) ^ 2 ≤ A.opNorm ^ 2 * l2Norm v ^ 2 :=
  (opNorm_le_iff_sq (opNorm_nonneg A)).1 le_rfl v

/-- It suffices to test unit vectors. -/
theorem opNorm_le_of_unit {A : Matrix m n 𝕜} (hc : 0 ≤ c) (h : ∀ v, l2Norm v = 1 → l2Norm (A *ᵥ v) ≤ c) :
    A.opNorm ≤ c := by
  refine opNorm_le_bound hc fun v => ?_
  obtain rfl | hv := eq_or_ne v 0
  · simp
  have := h _ (l2Norm_normalize hv)
  rwa [mulVec_smul, l2Norm_smul, norm_ofReal, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (l2Norm_pos.2 hv),
    mul_comm] at this

theorem opNorm_le_frobeniusNorm (A : Matrix m n 𝕜) : A.opNorm ≤ A.frobeniusNorm :=
  opNorm_le_bound (frobeniusNorm_nonneg A) (l2Norm_mulVec_le_frobeniusNorm A)

theorem l2Norm_col_le_opNorm (A : Matrix m n 𝕜) (j : n) : l2Norm (fun i => A i j) ≤ A.opNorm := by
  classical
  have h := l2Norm_mulVec_le A (Pi.single j 1)
  rwa [mulVec_single_one, l2Norm_single, norm_one, mul_one] at h

theorem norm_apply_le_opNorm (A : Matrix m n 𝕜) (i : m) (j : n) : ‖A i j‖ ≤ A.opNorm :=
  (norm_apply_le_l2Norm (fun i => A i j) i).trans (l2Norm_col_le_opNorm A j)

/-- No eigenvalue exceeds the norm. -/
theorem norm_le_opNorm_of_mulVec_eq_smul {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜} (hv : v ≠ 0) (h : A *ᵥ v = μ • v) :
    ‖μ‖ ≤ A.opNorm :=
  le_of_mul_le_mul_right (by rw [← l2Norm_smul, ← h]; exact l2Norm_mulVec_le A v) (l2Norm_pos.2 hv)

/-! ## It is a submultiplicative norm -/

@[simp] theorem opNorm_zero : (0 : Matrix m n 𝕜).opNorm = 0 :=
  le_antisymm (opNorm_le_bound le_rfl fun v => by simp) (opNorm_nonneg _)

@[simp] theorem opNorm_eq_zero {A : Matrix m n 𝕜} : A.opNorm = 0 ↔ A = 0 :=
  ⟨fun h => Matrix.ext fun i j => norm_le_zero_iff.1 (h ▸ norm_apply_le_opNorm A i j), fun h => h ▸ opNorm_zero⟩

theorem opNorm_pos {A : Matrix m n 𝕜} : 0 < A.opNorm ↔ A ≠ 0 := by
  rw [(opNorm_nonneg A).lt_iff_ne', Ne, opNorm_eq_zero]

@[simp] theorem opNorm_neg (A : Matrix m n 𝕜) : (-A).opNorm = A.opNorm := by
  classical simp only [opNorm_eq_norm, norm_neg]

theorem opNorm_sub_comm (A B : Matrix m n 𝕜) : (A - B).opNorm = (B - A).opNorm := by rw [← neg_sub, opNorm_neg]

theorem opNorm_add_le (A B : Matrix m n 𝕜) : (A + B).opNorm ≤ A.opNorm + B.opNorm := by
  classical simpa only [opNorm_eq_norm] using norm_add_le A B

theorem opNorm_sub_le (A B : Matrix m n 𝕜) : (A - B).opNorm ≤ A.opNorm + B.opNorm := by
  simpa only [opNorm_neg, sub_eq_add_neg] using opNorm_add_le A (-B)

theorem opNorm_sub_le_add_sub (A B C : Matrix m n 𝕜) : (A - C).opNorm ≤ (A - B).opNorm + (B - C).opNorm :=
  sub_add_sub_cancel A B C ▸ opNorm_add_le _ _

theorem opNorm_sub_opNorm_le (A B : Matrix m n 𝕜) : A.opNorm - B.opNorm ≤ (A - B).opNorm := by
  simpa only [sub_add_cancel, sub_le_iff_le_add] using opNorm_add_le (A - B) B

theorem opNorm_sum_le (s : Finset ι) (A : ι → Matrix m n 𝕜) : (∑ k ∈ s, A k).opNorm ≤ ∑ k ∈ s, (A k).opNorm := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons]; exact (opNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem opNorm_smul (a : 𝕜) (A : Matrix m n 𝕜) : (a • A).opNorm = ‖a‖ * A.opNorm := by
  classical simp only [opNorm_eq_norm, norm_smul]

theorem opNorm_real_smul (a : ℝ) (A : Matrix m n 𝕜) : (a • A).opNorm = |a| * A.opNorm := by
  rw [real_smul_eq_coe_smul (K := 𝕜), opNorm_smul, norm_ofReal]

/-- An average of matrices of norm at most `c` has norm at most `c`. -/
theorem opNorm_sum_smul_le {s : Finset ι} {w : ι → ℝ} {A : ι → Matrix m n 𝕜} (h₀ : ∀ k ∈ s, 0 ≤ w k)
    (h₁ : ∑ k ∈ s, w k = 1) (h : ∀ k ∈ s, (A k).opNorm ≤ c) : (∑ k ∈ s, w k • A k).opNorm ≤ c := by
  rw [← one_mul c, ← h₁, Finset.sum_mul]
  refine (opNorm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [opNorm_real_smul, abs_of_nonneg (h₀ k hk)]
  exact mul_le_mul_of_nonneg_left (h k hk) (h₀ k hk)

theorem opNorm_mul_le (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) : (A * B).opNorm ≤ A.opNorm * B.opNorm := by
  classical simpa only [opNorm_eq_norm] using l2_opNorm_mul A B

theorem opNorm_mul_le_of_le {A : Matrix l m 𝕜} {B : Matrix m n 𝕜} {a b : ℝ} (hA : A.opNorm ≤ a) (hB : B.opNorm ≤ b) :
    (A * B).opNorm ≤ a * b :=
  (opNorm_mul_le A B).trans (mul_le_mul hA hB (opNorm_nonneg B) ((opNorm_nonneg A).trans hA))

theorem opNorm_mul_le_right {A : Matrix l m 𝕜} (hA : A.opNorm ≤ 1) (B : Matrix m n 𝕜) : (A * B).opNorm ≤ B.opNorm :=
  (opNorm_mul_le_of_le hA le_rfl).trans_eq (one_mul _)

theorem opNorm_mul_le_left (A : Matrix l m 𝕜) {B : Matrix m n 𝕜} (hB : B.opNorm ≤ 1) : (A * B).opNorm ≤ A.opNorm :=
  (opNorm_mul_le_of_le le_rfl hB).trans_eq (mul_one _)

theorem opNorm_mul_le_one {A : Matrix l m 𝕜} {B : Matrix m n 𝕜} (hA : A.opNorm ≤ 1) (hB : B.opNorm ≤ 1) :
    (A * B).opNorm ≤ 1 :=
  (opNorm_mul_le_right hA B).trans hB

theorem opNorm_one_le [DecidableEq n] : (1 : Matrix n n 𝕜).opNorm ≤ 1 :=
  opNorm_le_one_iff.2 fun v => by rw [one_mulVec]

@[simp] theorem opNorm_one [DecidableEq n] [Nonempty n] : (1 : Matrix n n 𝕜).opNorm = 1 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact le_antisymm opNorm_one_le (by simpa using norm_apply_le_opNorm (1 : Matrix n n 𝕜) i i)

theorem opNorm_pow_le [DecidableEq n] (A : Matrix n n 𝕜) (k : ℕ) : (A ^ k).opNorm ≤ A.opNorm ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact opNorm_one_le
  | succ k ih => rw [pow_succ, pow_succ]; exact opNorm_mul_le_of_le ih le_rfl

theorem opNorm_list_prod_le [DecidableEq n] (L : List (Matrix n n 𝕜)) : L.prod.opNorm ≤ (L.map opNorm).prod := by
  induction L with
  | nil => exact opNorm_one_le
  | cons A L ih => rw [List.map_cons, List.prod_cons, List.prod_cons]; exact opNorm_mul_le_of_le le_rfl ih

/-- Errors add along a product of contractions. -/
theorem opNorm_mul_sub_mul_le {A A' : Matrix l m 𝕜} {B B' : Matrix m n 𝕜} (hA' : A'.opNorm ≤ 1) (hB : B.opNorm ≤ 1) :
    (A * B - A' * B').opNorm ≤ (A - A').opNorm + (B - B').opNorm := by
  refine (opNorm_sub_le_add_sub _ (A' * B) _).trans ?_
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact add_le_add (opNorm_mul_le_left _ hB) (opNorm_mul_le_right hA' _)

/-! ## The bilinear form, and the adjoint -/

theorem norm_dotProduct_mulVec_le (u : m → 𝕜) (A : Matrix m n 𝕜) (v : n → 𝕜) :
    ‖u ⬝ᵥ A *ᵥ v‖ ≤ A.opNorm * l2Norm u * l2Norm v :=
  ((norm_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left (l2Norm_mulVec_le A v) (l2Norm_nonneg u))).trans_eq
    (by ring)

theorem norm_star_dotProduct_mulVec_le (u : m → 𝕜) (A : Matrix m n 𝕜) (v : n → 𝕜) :
    ‖star u ⬝ᵥ A *ᵥ v‖ ≤ A.opNorm * l2Norm u * l2Norm v :=
  l2Norm_star u ▸ norm_dotProduct_mulVec_le (star u) A v

theorem abs_re_star_dotProduct_mulVec_le (A : Matrix n n 𝕜) (v : n → 𝕜) :
    |re (star v ⬝ᵥ A *ᵥ v)| ≤ A.opNorm * l2Norm v ^ 2 :=
  ((abs_re_le_norm _).trans (norm_star_dotProduct_mulVec_le v A v)).trans_eq (by ring)

theorem abs_dotProduct_mulVec_le (u : m → ℝ) (A : Matrix m n ℝ) (v : n → ℝ) :
    |u ⬝ᵥ A *ᵥ v| ≤ A.opNorm * l2Norm u * l2Norm v :=
  norm_dotProduct_mulVec_le u A v

/-- A bound on the bilinear form is a bound on the norm. -/
theorem opNorm_le_of_forall_re_le {A : Matrix m n 𝕜} (hc : 0 ≤ c)
    (h : ∀ u v, re (star u ⬝ᵥ A *ᵥ v) ≤ c * l2Norm u * l2Norm v) : A.opNorm ≤ c :=
  opNorm_le_bound hc fun v => l2Norm_le_of_forall_re_le (by positivity) fun u => (h u v).trans_eq (by ring)

theorem opNorm_le_of_forall_dotProduct_le {A : Matrix m n ℝ} (hc : 0 ≤ c)
    (h : ∀ u v, u ⬝ᵥ A *ᵥ v ≤ c * l2Norm u * l2Norm v) : A.opNorm ≤ c :=
  opNorm_le_of_forall_re_le hc h

private theorem opNorm_transpose_le (A : Matrix m n 𝕜) : Aᵀ.opNorm ≤ A.opNorm :=
  opNorm_le_of_forall_re_le (opNorm_nonneg A) fun u v => by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, mul_right_comm, ← l2Norm_star u]
    exact (re_le_norm _).trans (norm_dotProduct_mulVec_le _ _ _)

@[simp] theorem opNorm_transpose (A : Matrix m n 𝕜) : Aᵀ.opNorm = A.opNorm :=
  le_antisymm (opNorm_transpose_le A) (opNorm_transpose_le Aᵀ)

@[simp] theorem opNorm_conjTranspose (A : Matrix m n 𝕜) : Aᴴ.opNorm = A.opNorm := by
  classical simpa only [opNorm_eq_norm] using l2_opNorm_conjTranspose A

theorem l2Norm_vecMul_le (v : m → 𝕜) (A : Matrix m n 𝕜) : l2Norm (v ᵥ* A) ≤ A.opNorm * l2Norm v := by
  rw [← mulVec_transpose, ← opNorm_transpose]
  exact l2Norm_mulVec_le _ _

/-- The C* identity. -/
theorem opNorm_conjTranspose_mul_self (A : Matrix m n 𝕜) : (Aᴴ * A).opNorm = A.opNorm ^ 2 := by
  classical simpa only [opNorm_eq_norm, sq] using l2_opNorm_conjTranspose_mul_self A

theorem opNorm_self_mul_conjTranspose (A : Matrix m n 𝕜) : (A * Aᴴ).opNorm = A.opNorm ^ 2 := by
  simpa only [conjTranspose_conjTranspose, opNorm_conjTranspose] using opNorm_conjTranspose_mul_self Aᴴ

/-! ## Isometries and projections -/

theorem opNorm_le_one_of_isometry [DecidableEq n] {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) : V.opNorm ≤ 1 :=
  opNorm_le_one_iff.2 fun v => (l2Norm_isometry_mulVec hV v).le

theorem opNorm_le_one_of_unitary [DecidableEq n] {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) : U.opNorm ≤ 1 :=
  opNorm_le_one_of_isometry (mem_unitaryGroup_iff'.1 hU)

theorem opNorm_isometry_mul [DecidableEq m] {V : Matrix l m 𝕜} (hV : Vᴴ * V = 1) (A : Matrix m n 𝕜) :
    (V * A).opNorm = A.opNorm := by
  simp only [opNorm_def, ← mulVec_mulVec, l2Norm_isometry_mulVec hV]

theorem opNorm_mul_coisometry [DecidableEq m] (A : Matrix l m 𝕜) {V : Matrix m n 𝕜} (hV : V * Vᴴ = 1) :
    (A * V).opNorm = A.opNorm := by
  rw [← opNorm_conjTranspose, conjTranspose_mul, opNorm_isometry_mul (by rwa [conjTranspose_conjTranspose]),
    opNorm_conjTranspose]

theorem opNorm_unitary_mul [DecidableEq m] {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    (U * A).opNorm = A.opNorm :=
  opNorm_isometry_mul (mem_unitaryGroup_iff'.1 hU) A

theorem opNorm_mul_unitary [DecidableEq n] (A : Matrix m n 𝕜) {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    (A * U).opNorm = A.opNorm :=
  opNorm_mul_coisometry A (mem_unitaryGroup_iff.1 hU)

theorem opNorm_isometry_conj [DecidableEq n] {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) (A : Matrix n n 𝕜) :
    (V * A * Vᴴ).opNorm = A.opNorm := by
  rw [opNorm_mul_coisometry _ (by rwa [conjTranspose_conjTranspose]), opNorm_isometry_mul hV]

theorem _root_.IsStarProjection.opNorm_le_one {P : Matrix n n 𝕜} (hP : IsStarProjection P) : P.opNorm ≤ 1 :=
  opNorm_le_one_iff.2 hP.l2Norm_mulVec_le

/-! ## Hermitian matrices and the Loewner order -/

/-- The norm of a Hermitian matrix is determined by its quadratic form. -/
theorem IsHermitian.opNorm_le_iff_abs_re_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hc : 0 ≤ c) :
    A.opNorm ≤ c ↔ ∀ v, |re (star v ⬝ᵥ A *ᵥ v)| ≤ c * l2Norm v ^ 2 := by
  refine ⟨fun h v => (abs_re_star_dotProduct_mulVec_le A v).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)),
    fun h => opNorm_le_of_unit hc fun v hv => ?_⟩
  obtain h0 | h0 := eq_or_ne (A *ᵥ v) 0
  · rwa [h0, l2Norm_zero]
  -- Polarization bounds the bilinear form on unit vectors.
  have key (u : n → 𝕜) (hu : l2Norm u = 1) : re (star u ⬝ᵥ A *ᵥ v) ≤ c := by
    have symm : re (star v ⬝ᵥ A *ᵥ u) = re (star u ⬝ᵥ A *ᵥ v) := by
      rw [star_dotProduct, star_def, conj_re, star_mulVec, hA.eq, ← dotProduct_mulVec]
    have h₁ := (abs_le.1 (h (u + v))).2
    have h₂ := (abs_le.1 (h (u - v))).1
    rw [l2Norm_add_sq, hu, hv] at h₁
    rw [l2Norm_sub_sq, hu, hv] at h₂
    simp only [star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, _root_.map_add, _root_.map_sub, symm] at h₁ h₂
    linarith
  have := key _ (l2Norm_normalize h0)
  rwa [star_smul, smul_dotProduct, star_def, conj_ofReal, smul_eq_mul, re_ofReal_mul, ← l2Norm_sq_eq_re, sq,
    inv_mul_cancel_left₀ (l2Norm_pos.2 h0).ne'] at this

variable [DecidableEq n]

private theorem le_smul_one_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A ≤ c • (1 : Matrix n n 𝕜) ↔ ∀ v, re (star v ⬝ᵥ A *ᵥ v) ≤ c * l2Norm v ^ 2 := by
  have hB : (c • (1 : Matrix n n 𝕜) - A).IsHermitian := (isHermitian_one.smul (star_trivial c)).sub hA
  refine (posSemidef_iff_dotProduct_mulVec.trans (and_iff_right hB)).trans (forall_congr' fun v => ?_)
  have him : im (star v ⬝ᵥ (c • (1 : Matrix n n 𝕜) - A) *ᵥ v) = 0 := by
    rw [← conj_eq_iff_im, ← star_def, ← star_dotProduct, star_mulVec, hB.eq, ← dotProduct_mulVec]
  rw [RCLike.nonneg_iff, and_iff_left him, sub_mulVec, dotProduct_sub, _root_.map_sub, sub_nonneg, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_re, l2Norm_sq_eq_re]

/-- For Hermitian `A`, the bound `‖A‖ ≤ c` says that `-c ⪯ A ⪯ c`. -/
theorem IsHermitian.opNorm_le_iff_le_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hc : 0 ≤ c) :
    A.opNorm ≤ c ↔ A ≤ c • (1 : Matrix n n 𝕜) ∧ -A ≤ c • (1 : Matrix n n 𝕜) := by
  rw [hA.opNorm_le_iff_abs_re_le hc, le_smul_one_iff hA, le_smul_one_iff hA.neg, ← forall_and]
  simp only [neg_mulVec, dotProduct_neg, _root_.map_neg, abs_le']

theorem IsHermitian.le_opNorm_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) : A ≤ A.opNorm • (1 : Matrix n n 𝕜) :=
  ((hA.opNorm_le_iff_le_smul_one (opNorm_nonneg A)).1 le_rfl).1

omit [DecidableEq n] in
theorem PosSemidef.opNorm_le_iff_re_le {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hc : 0 ≤ c) :
    A.opNorm ≤ c ↔ ∀ v, re (star v ⬝ᵥ A *ᵥ v) ≤ c * l2Norm v ^ 2 :=
  (hA.isHermitian.opNorm_le_iff_abs_re_le hc).trans <| forall_congr' fun v => by
    rw [abs_of_nonneg (RCLike.nonneg_iff.1 (hA.dotProduct_mulVec_nonneg v)).1]

theorem PosSemidef.opNorm_le_iff_le_smul_one {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hc : 0 ≤ c) :
    A.opNorm ≤ c ↔ A ≤ c • (1 : Matrix n n 𝕜) :=
  (hA.opNorm_le_iff_re_le hc).trans (le_smul_one_iff hA.isHermitian).symm

theorem opNorm_le_iff_conjTranspose_mul_self_le {A : Matrix m n 𝕜} (hc : 0 ≤ c) :
    A.opNorm ≤ c ↔ Aᴴ * A ≤ c ^ 2 • (1 : Matrix n n 𝕜) := by
  rw [← (posSemidef_conjTranspose_mul_self A).opNorm_le_iff_le_smul_one (sq_nonneg c), opNorm_conjTranspose_mul_self,
    sq_le_sq₀ (opNorm_nonneg A) hc]

omit [DecidableEq n] in
/-- The norm is monotone on positive semidefinite matrices. -/
theorem PosSemidef.opNorm_le_opNorm {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (h : A ≤ B) : A.opNorm ≤ B.opNorm := by
  classical
  have hB : B.PosSemidef := sub_add_cancel B A ▸ PosSemidef.add h hA
  exact (hA.opNorm_le_iff_le_smul_one (opNorm_nonneg B)).2 (le_trans h hB.isHermitian.le_opNorm_smul_one)

theorem PosSemidef.opNorm_le_one {A : Matrix n n 𝕜} (hA : A.PosSemidef) (h : (1 - A).PosSemidef) : A.opNorm ≤ 1 :=
  (hA.opNorm_le_opNorm h).trans opNorm_one_le

end Matrix
