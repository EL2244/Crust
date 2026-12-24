import Shared.LinearAlgebra.MatrixFunctions

/-! # Positive semidefinite matrices and the Loewner order

After `open scoped MatrixOrder`, square matrices over `ℝ` or `ℂ` form an ordered vector space over `ℝ`, so that
`add_le_add`, `Finset.sum_le_sum`, `smul_le_smul_of_nonneg_left` and the like apply to them. -/

noncomputable section

open scoped ComplexOrder MatrixOrder
open RCLike (re)
open Kronecker

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] {A B C : Matrix n n 𝕜}

/-! ## Positive semidefinite matrices -/

namespace PosSemidef

variable [Fintype n]

theorem exists_eq_conjTranspose_mul_self (hA : A.PosSemidef) : ∃ X : Matrix n n 𝕜, A = Xᴴ * X := by
  classical exact posSemidef_iff_eq_conjTranspose_mul_self.1 hA

theorem re_trace_nonneg (hA : A.PosSemidef) : 0 ≤ re A.trace := (RCLike.nonneg_iff.1 hA.trace_nonneg).1

private theorem gram (X : Matrix n n 𝕜) (u v : n → 𝕜) : star u ⬝ᵥ (Xᴴ * X) *ᵥ v = star (X *ᵥ u) ⬝ᵥ X *ᵥ v := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- The Cauchy-Schwarz inequality for a positive semidefinite form. -/
theorem norm_dotProduct_mulVec_sq_le (hA : A.PosSemidef) (u v : n → 𝕜) :
    ‖star u ⬝ᵥ A *ᵥ v‖ ^ 2 ≤ re (star u ⬝ᵥ A *ᵥ u) * re (star v ⬝ᵥ A *ᵥ v) := by
  obtain ⟨X, rfl⟩ := hA.exists_eq_conjTranspose_mul_self
  simp only [gram, star_dotProduct_self_eq_ofReal_sum, RCLike.ofReal_re]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2) (Finset.sum_mul_sq_le_sq_mul_sq ..)
  simp only [norm_mul, Pi.star_apply, norm_star]

theorem norm_apply_sq_le (hA : A.PosSemidef) (i j : n) : ‖A i j‖ ^ 2 ≤ re (A i i) * re (A j j) := by
  classical
  have e (i j : n) : star (Pi.single i (1 : 𝕜)) ⬝ᵥ A *ᵥ Pi.single j 1 = A i j := by
    rw [star_dotProduct, dotProduct_single_one, Pi.star_apply, star_star, mulVec_single_one]; rfl
  simpa only [e] using hA.norm_dotProduct_mulVec_sq_le (Pi.single i 1) (Pi.single j 1)

theorem trace_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨X, rfl⟩ := hA.exists_eq_conjTranspose_mul_self
  rw [Matrix.mul_assoc, trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same X).trace_nonneg

theorem re_trace_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ re (A * B).trace :=
  (RCLike.nonneg_iff.1 (hA.trace_mul_nonneg hB)).1

theorem trace_mul_eq_zero_iff (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace = 0 ↔ A * B = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, trace_zero]⟩
  obtain ⟨X, rfl⟩ := hA.exists_eq_conjTranspose_mul_self
  obtain ⟨Y, rfl⟩ := hB.exists_eq_conjTranspose_mul_self
  rw [← Matrix.mul_assoc, trace_mul_comm] at h
  have : X * Yᴴ = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, this, Matrix.zero_mul, Matrix.mul_zero]

end PosSemidef

/-! ## The order -/

theorem PosSemidef.eq_zero_of_neg (h : A.PosSemidef) (h' : (-A).PosSemidef) : A = 0 :=
  le_antisymm (neg_nonneg.1 h'.nonneg) h.nonneg

theorem PosSemidef.of_le (hA : A.PosSemidef) (h : A ≤ B) : B.PosSemidef :=
  nonneg_iff_posSemidef.1 (hA.nonneg.trans h)

theorem PosDef.of_le (hA : A.PosDef) (h : A ≤ B) : B.PosDef := add_sub_cancel A B ▸ hA.add_posSemidef h

theorem IsHermitian.of_le (hA : A.IsHermitian) (h : A ≤ B) : B.IsHermitian := add_sub_cancel A B ▸ hA.add h.1

theorem IsHermitian.of_ge (hB : B.IsHermitian) (h : A ≤ B) : A.IsHermitian := sub_sub_cancel B A ▸ hB.sub h.1

theorem submatrix_le_submatrix (h : A ≤ B) (e : m → n) : A.submatrix e e ≤ B.submatrix e e := PosSemidef.submatrix h e

theorem transpose_le_transpose (h : A ≤ B) : Aᵀ ≤ Bᵀ := PosSemidef.transpose h

theorem re_diag_le_of_le (h : A ≤ B) (i : n) : re (A i i) ≤ re (B i i) :=
  RCLike.re_le_re (sub_nonneg.1 (PosSemidef.diag_nonneg h (i := i)))

theorem diagonal_le_diagonal_iff [DecidableEq n] {d e : n → 𝕜} : diagonal d ≤ diagonal e ↔ ∀ i, d i ≤ e i := by
  simp only [le_iff, diagonal_sub, posSemidef_diagonal_iff, sub_nonneg]

variable [Fintype m] [Fintype n]

theorem re_dotProduct_le_of_le (h : A ≤ B) (v : n → 𝕜) : re (star v ⬝ᵥ A *ᵥ v) ≤ re (star v ⬝ᵥ B *ᵥ v) := by
  simpa only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] using PosSemidef.re_dotProduct_nonneg h v

theorem IsHermitian.le_iff_re_dotProduct (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ v, re (star v ⬝ᵥ A *ᵥ v) ≤ re (star v ⬝ᵥ B *ᵥ v) :=
  ⟨re_dotProduct_le_of_le, fun h => PosSemidef.of_re_dotProduct_nonneg (hB.sub hA) fun v => by
    simpa only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] using h v⟩

theorem conjTranspose_mul_mul_le (h : A ≤ B) (X : Matrix n m 𝕜) : Xᴴ * A * X ≤ Xᴴ * B * X := by
  rw [le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]; exact PosSemidef.conjTranspose_mul_mul_same h X

theorem mul_mul_conjTranspose_le (h : A ≤ B) (X : Matrix m n 𝕜) : X * A * Xᴴ ≤ X * B * Xᴴ := by
  simpa only [conjTranspose_conjTranspose] using conjTranspose_mul_mul_le h Xᴴ

theorem IsHermitian.conj_le_conj (hC : C.IsHermitian) (h : A ≤ B) : C * A * C ≤ C * B * C := by
  simpa only [hC.eq] using conjTranspose_mul_mul_le h C

theorem trace_le_trace (h : A ≤ B) : A.trace ≤ B.trace := sub_nonneg.1 (trace_sub B A ▸ PosSemidef.trace_nonneg h)

theorem re_trace_le_re_trace (h : A ≤ B) : re A.trace ≤ re B.trace := RCLike.re_le_re (trace_le_trace h)

theorem PosSemidef.re_trace_mul_le_of_le (hC : C.PosSemidef) (h : A ≤ B) : re (C * A).trace ≤ re (C * B).trace := by
  simpa only [Matrix.mul_sub, trace_sub, map_sub, sub_nonneg] using hC.re_trace_mul_nonneg h

theorem kronecker_le_kronecker_left {C : Matrix m m 𝕜} (hC : C.PosSemidef) (h : A ≤ B) : C ⊗ₖ A ≤ C ⊗ₖ B := by
  rw [← sub_add_cancel B A, kronecker_add]; exact le_add_of_nonneg_left (hC.kronecker h).nonneg

theorem kronecker_le_kronecker_right {C : Matrix m m 𝕜} (h : A ≤ B) (hC : C.PosSemidef) : A ⊗ₖ C ≤ B ⊗ₖ C := by
  rw [← sub_add_cancel B A, add_kronecker]; exact le_add_of_nonneg_left (PosSemidef.kronecker h hC).nonneg

/-- The matrix form of `2 x y ≤ t x² + y² / t`. -/
theorem conjTranspose_mul_add_le (X Y : Matrix m n 𝕜) {t : ℝ} (ht : 0 < t) :
    Xᴴ * Y + Yᴴ * X ≤ t • (Xᴴ * X) + t⁻¹ • (Yᴴ * Y) := by
  have h := (posSemidef_conjTranspose_mul_self (t • X - Y)).smul (inv_pos.2 ht).le
  refine le_iff.2 (Eq.subst (motive := PosSemidef) ?_ h)
  simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub, inv_smul_smul₀ ht.ne']
  abel

/-- The matrix form of `(∑ xᵢ)² ≤ k ∑ xᵢ²`. -/
theorem conjTranspose_sum_mul_sum_le {ι : Type*} (s : Finset ι) (X : ι → Matrix m n 𝕜) :
    (∑ i ∈ s, X i)ᴴ * ∑ i ∈ s, X i ≤ (s.card : ℝ) • ∑ i ∈ s, (X i)ᴴ * X i := by
  have h := Finset.sum_le_sum (s := s) fun i _ => Finset.sum_le_sum (s := s) fun j _ =>
    conjTranspose_mul_add_le (X i) (X j) one_pos
  simp only [inv_one, one_smul, Finset.sum_add_distrib, Finset.sum_const, ← Finset.smul_sum] at h
  simp only [← Matrix.mul_sum, ← Matrix.sum_mul, ← conjTranspose_sum, ← two_smul ℝ] at h
  simpa only [inv_smul_smul₀ (two_ne_zero' ℝ), Nat.cast_smul_eq_nsmul] using
    smul_le_smul_of_nonneg_left h (inv_pos.2 (two_pos : (0 : ℝ) < 2)).le

/-! ## The order and eigenvalues -/

variable [DecidableEq m] [DecidableEq n] {U : Matrix n n 𝕜} {d e : n → ℝ} {c : ℝ} {f g : ℝ → ℝ}

protected theorem IsDiagonalization.le_iff (h : A.IsDiagonalization U d) (h' : B.IsDiagonalization U e) :
    A ≤ B ↔ ∀ i, d i ≤ e i := by simp only [le_iff, (h'.sub h).posSemidef_iff, sub_nonneg]

theorem IsDiagonalization.le_smul_one_iff (h : A.IsDiagonalization U d) : A ≤ c • 1 ↔ ∀ i, d i ≤ c :=
  h.le_iff (isDiagonalization_smul_one h.1 c)

theorem IsDiagonalization.smul_one_le_iff (h : A.IsDiagonalization U d) : c • 1 ≤ A ↔ ∀ i, c ≤ d i :=
  (isDiagonalization_smul_one h.1 c).le_iff h

namespace IsHermitian

variable (hA : A.IsHermitian)
include hA

theorem le_smul_one_iff : A ≤ c • 1 ↔ ∀ i, hA.eigenvalues i ≤ c := hA.isDiagonalization.le_smul_one_iff

theorem smul_one_le_iff : c • 1 ≤ A ↔ ∀ i, c ≤ hA.eigenvalues i := hA.isDiagonalization.smul_one_le_iff

theorem le_one_iff : A ≤ 1 ↔ ∀ i, hA.eigenvalues i ≤ 1 := by rw [← hA.le_smul_one_iff, one_smul]

theorem le_smul_one_iff_re_dotProduct : A ≤ c • 1 ↔ ∀ v, re (star v ⬝ᵥ A *ᵥ v) ≤ c * ∑ i, ‖v i‖ ^ 2 :=
  hA.posSemidef_smul_one_sub_iff

theorem smul_one_le_iff_re_dotProduct : c • 1 ≤ A ↔ ∀ v, c * ∑ i, ‖v i‖ ^ 2 ≤ re (star v ⬝ᵥ A *ᵥ v) := by
  simp only [(isHermitian_one.real_smul c).le_iff_re_dotProduct hA, re_dotProduct_smul_one_mulVec]

/-- An inequality between functions on the eigenvalues gives one between matrices, and conversely. -/
theorem cfc_le_cfc_iff : cfc f A ≤ cfc g A ↔ ∀ i, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i) :=
  (hA.isDiagonalization_cfc f).le_iff (hA.isDiagonalization_cfc g)

theorem le_cfc_abs : A ≤ cfc (fun x : ℝ => |x|) A :=
  (hA.isDiagonalization.le_iff (hA.isDiagonalization_cfc _)).2 fun _ => le_abs_self _

theorem neg_le_cfc_abs : -A ≤ cfc (fun x : ℝ => |x|) A :=
  (hA.isDiagonalization.neg.le_iff (hA.isDiagonalization_cfc _)).2 fun _ => neg_le_abs _

end IsHermitian

namespace PosSemidef

variable (hA : A.PosSemidef)
include hA

theorem le_re_trace_smul_one : A ≤ re A.trace • 1 := hA.1.le_smul_one_iff.2 hA.eigenvalues_le_re_trace

theorem re_trace_mul_le_of_le_smul_one (h : B ≤ c • 1) : re (A * B).trace ≤ c * re A.trace := by
  simpa only [Matrix.mul_smul, Matrix.mul_one, trace_smul, RCLike.smul_re] using hA.re_trace_mul_le_of_le h

theorem re_trace_mul_le_mul (hB : B.PosSemidef) : re (A * B).trace ≤ re A.trace * re B.trace :=
  (hA.re_trace_mul_le_of_le_smul_one hB.le_re_trace_smul_one).trans_eq (mul_comm _ _)

theorem mul_self_le_smul_iff (hc : 0 ≤ c) : A * A ≤ c • A ↔ A ≤ c • 1 := by
  have h := hA.1.isDiagonalization
  rw [(h.mul h).le_iff (h.smul c), h.le_smul_one_iff]
  refine forall_congr' fun i => ⟨fun k => ?_, fun k => mul_le_mul_of_nonneg_right k (hA.eigenvalues_nonneg i)⟩
  exact not_lt.1 fun l => (mul_lt_mul_of_pos_right l (hc.trans_lt l)).not_ge k

theorem mul_self_le (h : A ≤ 1) : A * A ≤ A := by
  simpa only [one_smul] using (hA.mul_self_le_smul_iff zero_le_one).2 (by rwa [one_smul])

/-- `A² ≥ c A` says that the nonzero eigenvalues are at least `c`. -/
theorem smul_le_mul_self_iff : c • A ≤ A * A ↔ ∀ i, hA.1.eigenvalues i ≠ 0 → c ≤ hA.1.eigenvalues i := by
  have h := hA.1.isDiagonalization
  rw [(h.smul c).le_iff (h.mul h)]
  refine forall_congr' fun i => ?_
  obtain k | k := (hA.eigenvalues_nonneg i).eq_or_lt
  · simp [← k]
  · exact ⟨fun l _ => le_of_mul_le_mul_right l k, fun l => mul_le_mul_of_nonneg_right (l k.ne') k.le⟩

end PosSemidef

theorem mul_conjTranspose_le_smul_one {X : Matrix m n 𝕜} (hc : 0 ≤ c) (h : Xᴴ * X ≤ c • 1) : X * Xᴴ ≤ c • 1 :=
  ((posSemidef_self_mul_conjTranspose X).mul_self_le_smul_iff hc).1 <| by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc] using mul_mul_conjTranspose_le h X

theorem mul_conjTranspose_le_one {X : Matrix m n 𝕜} (h : Xᴴ * X ≤ 1) : X * Xᴴ ≤ 1 := by
  simpa only [one_smul] using mul_conjTranspose_le_smul_one (X := X) zero_le_one (by rwa [one_smul])

end Matrix
