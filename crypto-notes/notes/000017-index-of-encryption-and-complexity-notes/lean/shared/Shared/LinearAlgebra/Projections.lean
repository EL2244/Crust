import Shared.LinearAlgebra.Loewner
import Shared.LinearAlgebra.Rank

/-! # Orthogonal projections

Their algebra and order, the projection on a subspace, and the spectral projections of a Hermitian matrix. -/

noncomputable section

open scoped ComplexOrder MatrixOrder
open RCLike (re)
open Kronecker

variable {𝕜 m n ι : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {A P Q U : Matrix n n 𝕜} {d : n → ℝ}

namespace Matrix

/-! ## Examples -/

theorem isProjection_mul_conjTranspose [DecidableEq m] {V : Matrix n m 𝕜} (h : Vᴴ * V = 1) : IsStarProjection (V * Vᴴ) :=
  .of_isHermitian (isHermitian_mul_conjTranspose_self V) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, h, Matrix.one_mul])

theorem isProjection_vecMulVec {v : n → 𝕜} (h : star v ⬝ᵥ v = 1) : IsStarProjection (vecMulVec v (star v)) :=
  .of_isHermitian (posSemidef_vecMulVec_self_star v).1 (by rw [vecMulVec_mul_vecMulVec, h, one_smul])

theorem isProjection_diagonal [DecidableEq n] (p : n → Prop) [DecidablePred p] :
    IsStarProjection (diagonal fun i => if p i then (1 : 𝕜) else 0) :=
  .of_isHermitian (isHermitian_diagonal_iff.2 fun i => by split <;> simp) <| by
    rw [diagonal_mul_diagonal]; exact congrArg _ (funext fun i => by split <;> simp)

/-- A sum of pairwise orthogonal projections is a projection. -/
theorem isProjection_sum (s : Finset ι) {P : ι → Matrix n n 𝕜} (h : ∀ i ∈ s, IsStarProjection (P i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) : IsStarProjection (∑ i ∈ s, P i) := by
  refine .of_isHermitian (isSelfAdjoint_sum s fun i hi => (h i hi).isSelfAdjoint) ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i hi fun j hj e => ho i hi j hj e.symm, (h i hi).mul_self]

end Matrix

namespace IsStarProjection

open Matrix

variable (hP : IsStarProjection P)
include hP

/-! ## Algebra -/

theorem conjTranspose_eq : Pᴴ = P := hP.isHermitian

theorem conjTranspose_mul_self : Pᴴ * P = P := by rw [hP.isHermitian.eq, hP.mul_self]

theorem mul_self_mul {l : Type*} (X : Matrix n l 𝕜) : P * (P * X) = P * X := by rw [← Matrix.mul_assoc, hP.mul_self]

theorem mulVec_mulVec_self (v : n → 𝕜) : P *ᵥ P *ᵥ v = P *ᵥ v := by rw [mulVec_mulVec, hP.mul_self]

theorem posSemidef : P.PosSemidef := hP.conjTranspose_mul_self ▸ posSemidef_conjTranspose_mul_self P

theorem isometry_conj [DecidableEq n] {V : Matrix m n 𝕜} (h : Vᴴ * V = 1) : IsStarProjection (V * P * Vᴴ) :=
  .of_isHermitian (isHermitian_mul_mul_conjTranspose V hP.isHermitian) <| by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ, h, Matrix.one_mul, hP.mul_self_mul]

protected theorem kronecker {Q : Matrix m m 𝕜} (hQ : IsStarProjection Q) : IsStarProjection (P ⊗ₖ Q) :=
  .of_isHermitian (hP.posSemidef.kronecker hQ.posSemidef).1 (by rw [← mul_kronecker_mul, hP.mul_self, hQ.mul_self])

protected theorem submatrix (σ : m ≃ n) : IsStarProjection (P.submatrix σ σ) :=
  .of_isHermitian (hP.isHermitian.submatrix _) (by rw [submatrix_mul_equiv, hP.mul_self])

protected theorem transpose : IsStarProjection Pᵀ :=
  .of_isHermitian hP.isHermitian.transpose (by rw [← transpose_mul, hP.mul_self])

theorem mul_eq_zero_symm (hQ : IsStarProjection Q) (h : P * Q = 0) : Q * P = 0 := by
  rw [← hP.isHermitian.eq, ← hQ.isHermitian.eq, ← conjTranspose_mul, h, conjTranspose_zero]

/-! ## Order -/

/-- A positive semidefinite matrix below a multiple of `P` lives on the range of `P`. -/
theorem mul_eq_of_le_smul (hA : A.PosSemidef) {c : ℝ} (h : A ≤ c • P) : P * A = A := by
  classical
  have hQ := hP.one_sub.posSemidef
  have k := hQ.trace_mul_nonneg h
  rw [Matrix.mul_sub, Matrix.mul_smul, hP.one_sub_mul_self, smul_zero, zero_sub, trace_neg, neg_nonneg] at k
  have := (hQ.trace_mul_eq_zero_iff hA).1 (k.antisymm (hQ.trace_mul_nonneg hA))
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at this

/-- Mathlib's `le_iff_mul_eq_right` is for C⋆-algebras, which are complex. This form covers real matrices too. -/
theorem le_iff_mul_eq_right' (hQ : IsStarProjection Q) : P ≤ Q ↔ Q * P = P :=
  ⟨fun h => hQ.mul_eq_of_le_smul hP.posSemidef (c := 1) (by rwa [one_smul]), hP.le_of_mul_eq_right hQ⟩

theorem le_iff_mul_eq_left' (hQ : IsStarProjection Q) : P ≤ Q ↔ P * Q = P := by
  rw [hP.le_iff_mul_eq_right' hQ, ← conjTranspose_inj, conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq]

theorem add_le_one_iff [DecidableEq n] (hQ : IsStarProjection Q) : P + Q ≤ 1 ↔ P * Q = 0 := by
  rw [← le_sub_iff_add_le, hP.le_iff_mul_eq_left' hQ.one_sub, Matrix.mul_sub, Matrix.mul_one, sub_eq_self]

/-! ## The range -/

theorem mem_range_iff {v : n → 𝕜} : v ∈ LinearMap.range P.mulVecLin ↔ P *ᵥ v = v :=
  ⟨fun ⟨u, hu⟩ => hu ▸ hP.mulVec_mulVec_self u, fun h => ⟨v, h⟩⟩

theorem mulVec_eq_zero_iff {v : n → 𝕜} : P *ᵥ v = 0 ↔ ∀ u ∈ LinearMap.range P.mulVecLin, star u ⬝ᵥ v = 0 := by
  refine ⟨fun h u hu => ?_, fun h => hP.posSemidef.dotProduct_mulVec_zero_iff.1 ?_⟩
  · rw [← hP.mem_range_iff.1 hu, hP.isHermitian.star_mulVec_dotProduct, h, dotProduct_zero]
  · rw [← hP.isHermitian.star_mulVec_dotProduct]; exact h _ ⟨v, rfl⟩

theorem le_iff_range_le (hQ : IsStarProjection Q) : P ≤ Q ↔ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
  rw [hP.le_iff_mul_eq_right' hQ]
  exact ⟨fun h => h ▸ range_mulVecLin_mul_le Q P, fun h => ext_iff_mulVec.2 fun v =>
    (mulVec_mulVec v Q P).symm.trans (hQ.mem_range_iff.1 (h ⟨v, rfl⟩))⟩

theorem eq_of_range_eq (hQ : IsStarProjection Q) (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q :=
  le_antisymm ((hP.le_iff_range_le hQ).2 h.le) ((hQ.le_iff_range_le hP).2 h.ge)

/-- The projection on a subspace that both `A` and `Aᴴ` preserve commutes with `A`. -/
theorem commute_of_invariant (h : ∀ v, P *ᵥ v = v → P *ᵥ A *ᵥ v = A *ᵥ v) (h' : ∀ v, P *ᵥ v = v → P *ᵥ Aᴴ *ᵥ v = Aᴴ *ᵥ v) :
    P * A = A * P := by
  have k {A : Matrix n n 𝕜} (h : ∀ v, P *ᵥ v = v → P *ᵥ A *ᵥ v = A *ᵥ v) : P * (A * P) = A * P :=
    ext_iff_mulVec.2 fun v => by simpa only [mulVec_mulVec] using h _ (hP.mulVec_mulVec_self v)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hP.isHermitian.eq, Matrix.mul_assoc, k h] using
    congrArg conjTranspose (k h').symm

end IsStarProjection

namespace Matrix

/-- Every subspace has an orthogonal projection. -/
theorem exists_isProjection_range_eq (V : Submodule 𝕜 (n → 𝕜)) :
    ∃ P : Matrix n n 𝕜, IsStarProjection P ∧ LinearMap.range P.mulVecLin = V := by
  obtain ⟨W, hW, hr⟩ := exists_isometry_range_eq V (Fintype.card_fin _)
  refine ⟨W * Wᴴ, isProjection_mul_conjTranspose hW, Eq.trans ((range_mulVecLin_mul_le _ _).antisymm ?_) hr⟩
  simpa only [Matrix.mul_assoc, hW, Matrix.mul_one] using range_mulVecLin_mul_le (W * Wᴴ) W

variable [DecidableEq n]

/-- Projections whose sum is at most the identity are pairwise orthogonal. -/
theorem mul_eq_zero_of_sum_isProjection_le_one {s : Finset ι} {P : ι → Matrix n n 𝕜} (h : ∀ i ∈ s, IsStarProjection (P i))
    (hs : ∑ i ∈ s, P i ≤ 1) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : P i * P j = 0 := by
  classical
  refine ((h i hi).add_le_one_iff (h j hj)).1 (le_trans ?_ hs)
  rw [← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj))
    fun k hk _ => (h k hk).nonneg

/-! ## Eigenvalues and rank -/

theorem IsDiagonalization.isProjection_iff (h : A.IsDiagonalization U d) : IsStarProjection A ↔ ∀ i, d i = 0 ∨ d i = 1 := by
  refine ⟨fun hP i => or_iff_not_imp_left.2 fun h0 => mul_left_cancel₀ h0 ?_, fun k =>
    .of_isHermitian h.isHermitian ((h.mul h).unique h fun i => by obtain e | e := k i <;> simp [e])⟩
  rw [← (h.mul h).re_col_dotProduct_mulVec i, hP.mul_self, h.re_col_dotProduct_mulVec, mul_one]

/-- The rank is the number of nonzero eigenvalues. -/
theorem IsDiagonalization.rank_eq (h : A.IsDiagonalization U d) : A.rank = (Finset.univ.filter fun i => d i ≠ 0).card := by
  classical
  rw [h.eq, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse h.mul_conjTranspose_self),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_left_inverse h.conjTranspose_mul_self), rank_diagonal,
    Fintype.card_subtype]
  simp only [RCLike.ofReal_ne_zero]

theorem IsHermitian.rank_eq_card_eigenvalues_ne_zero (hA : A.IsHermitian) :
    A.rank = (Finset.univ.filter fun i => hA.eigenvalues i ≠ 0).card := hA.isDiagonalization.rank_eq

theorem _root_.IsStarProjection.eigenvalues_eq (hP : IsStarProjection P) (i : n) :
    hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 :=
  hP.isHermitian.isDiagonalization.isProjection_iff.1 hP i

theorem _root_.IsStarProjection.trace_eq_rank (hP : IsStarProjection P) : P.trace = P.rank := by
  rw [hP.isHermitian.trace_eq_sum_eigenvalues, hP.isHermitian.rank_eq_card_eigenvalues_ne_zero, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by obtain e | e := hP.eigenvalues_eq i <;> simp [e]

theorem _root_.IsStarProjection.cfc_eq (hP : IsStarProjection P) (f : ℝ → ℝ) : cfc f P = f 1 • P + f 0 • (1 - P) :=
  have h := hP.isHermitian.isDiagonalization
  (h.cfc f).unique ((h.smul _).add (((isDiagonalization_one h.1).sub h).smul _)) fun i => by
    obtain e | e := hP.eigenvalues_eq i <;> simp [e]

/-- A projection is `W Wᴴ`, where the columns of `W` are an orthonormal basis of its range. -/
theorem _root_.IsStarProjection.exists_isometry (hP : IsStarProjection P) : ∃ W : Matrix n (Fin P.rank) 𝕜, Wᴴ * W = 1 ∧ W * Wᴴ = P := by
  obtain ⟨W, hW, hr⟩ := exists_isometry_range_eq (LinearMap.range P.mulVecLin) (Fintype.card_fin P.rank)
  refine ⟨W, hW, (isProjection_mul_conjTranspose hW).eq_of_range_eq hP
    (Eq.trans ((range_mulVecLin_mul_le _ _).antisymm ?_) hr)⟩
  simpa only [Matrix.mul_assoc, hW, Matrix.mul_one] using range_mulVecLin_mul_le (W * Wᴴ) W

/-- The range of `P` has an orthonormal basis `wᵢ` in which the form of a given Hermitian `A` is diagonal. When `A` is a
second projection this is **Jordan's lemma**: the spaces spanned by `wᵢ` and `A wᵢ` are pairwise orthogonal and preserved
by both projections, and `cᵢ` is the squared cosine of the `i`-th principal angle. -/
theorem _root_.IsStarProjection.exists_isometry_diagonal (hP : IsStarProjection P) (hA : A.IsHermitian) :
    ∃ (W : Matrix n (Fin P.rank) 𝕜) (c : Fin P.rank → ℝ), Wᴴ * W = 1 ∧ W * Wᴴ = P ∧
      Wᴴ * A * W = diagonal (fun i => (c i : 𝕜)) ∧ P * A * W = W * diagonal fun i => (c i : 𝕜) := by
  obtain ⟨W, hW, hWP⟩ := hP.exists_isometry
  obtain ⟨U, c, h⟩ : ∃ U c, (Wᴴ * A * W).IsDiagonalization U c :=
    ⟨_, _, (isHermitian_conjTranspose_mul_mul W hA).isDiagonalization⟩
  have h₁ : W * U * (W * U)ᴴ = P := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, h.mul_conjTranspose_self, Matrix.one_mul, hWP]
  have h₂ : (W * U)ᴴ * A * (W * U) = diagonal fun i => (c i : 𝕜) := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using h.conj_eq
  refine ⟨W * U, c, ?_, h₁, h₂, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, h.conjTranspose_mul_self]
  · rw [← h₂]
    simpa only [Matrix.mul_assoc] using congrArg (· * A * (W * U)) h₁.symm

/-! ## Spectral projections -/

/-- The projection on the eigenvectors whose eigenvalues have the property `p`. -/
theorem IsHermitian.isProjection_cfc (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    IsStarProjection (cfc (fun x : ℝ => if p x then 1 else 0) A) :=
  (hA.isDiagonalization_cfc _).isProjection_iff.2 fun i => by by_cases h : p (hA.eigenvalues i) <;> simp [h]

/-- The spectral decomposition `f(A) = ∑ f(c) P_c`, over the distinct eigenvalues `c`. -/
theorem IsHermitian.cfc_eq_sum_projections (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = ∑ c ∈ Finset.univ.image hA.eigenvalues, f c • cfc (fun x : ℝ => if x = c then 1 else 0) A := by
  simp only [← hA.cfc_const_mul, ← hA.cfc_sum]
  exact hA.cfc_congr fun i => by simp

/-- The support of a Hermitian matrix and its pseudoinverse `cfc (·⁻¹) A`. -/
theorem IsHermitian.support_spec (hA : A.IsHermitian) :
    IsStarProjection (A * cfc (fun x : ℝ => x⁻¹) A) ∧ A * cfc (fun x : ℝ => x⁻¹) A * A = A :=
  have h := hA.isDiagonalization.mul (hA.isDiagonalization_cfc fun x => x⁻¹)
  ⟨h.isProjection_iff.2 fun i => by by_cases e : hA.eigenvalues i = 0 <;> simp [e],
    (h.mul hA.isDiagonalization).unique hA.isDiagonalization fun i => by by_cases e : hA.eigenvalues i = 0 <;> simp [e]⟩

end Matrix
