import Shared.LinearAlgebra.Frobenius
import Shared.LinearAlgebra.Projections

/-!
# The span of the directions found

We represent a subspace by the orthogonal projection `P` onto it, so its dimension is the trace of `P`. A matrix with a
bounded sum of squares can be large only on a subspace of bounded dimension, and only a bounded number of well-separated
vectors can lie near such a subspace.
-/

namespace ThreeQueryLCC.FixedVectors

open Matrix Finset

variable {X m : Type} [Fintype m] {R P : Matrix m m ℝ} {β : ℝ}

/-- The invariant (10.2), added up over an orthonormal basis of the range of `P`: on average over these directions, `R`
or its transpose has size `β`. -/
def IsLargeOn (β : ℝ) (R P : Matrix m m ℝ) : Prop :=
  β ^ 2 * P.trace ≤ (R * P).frobeniusNorm ^ 2 + (Rᵀ * P).frobeniusNorm ^ 2

/-- A matrix is large in only a bounded number of orthogonal directions. -/
theorem IsLargeOn.dimension_le (h : IsLargeOn β R P) (hP : IsStarProjection P) :
    β ^ 2 * P.trace ≤ 2 * R.frobeniusNorm ^ 2 := by
  have part (A : Matrix m m ℝ) : (A * P).frobeniusNorm ^ 2 ≤ A.frobeniusNorm ^ 2 := by
    gcongr
    exact (frobeniusNorm_mul_le_mul_opNorm _ _).trans (mul_le_of_le_one_right (by positivity) hP.opNorm_le_one)
  exact le_trans h (by linarith [part R, frobeniusNorm_transpose R ▸ part Rᵀ])

variable [DecidableEq m]

/-- The span can be extended by the part of `w` that is orthogonal to it. -/
theorem exists_larger_projection (hP : IsStarProjection P) {w : m → ℝ} (hw : l2Norm w ≤ 1) (new : (1 - P) *ᵥ w ≠ 0) :
    ∃ P' : Matrix m m ℝ, IsStarProjection P' ∧ P'.trace = P.trace + 1 ∧ ∀ A : Matrix m m ℝ,
      (A * P).frobeniusNorm ^ 2 + l2Norm ((A * (1 - P)) *ᵥ w) ^ 2 ≤ (A * P').frobeniusNorm ^ 2 := by
  set u := (l2Norm ((1 - P) *ᵥ w))⁻¹ • (1 - P) *ᵥ w with hu
  have unit : l2Norm u = 1 := l2Norm_normalize new
  have line : IsStarProjection (vecMulVec u u) := isProjection_vecMulVec (l2Norm_eq_one_iff.1 unit)
  have orthogonal : P * vecMulVec u u = 0 := by
    rw [mul_vecMulVec, hu, mulVec_smul, mulVec_mulVec, hP.mul_one_sub_self, zero_mulVec, smul_zero, zero_vecMulVec]
  refine ⟨P + vecMulVec u u, hP.add line orthogonal, ?_, fun A => ?_⟩
  · rw [trace_add, trace_vecMulVec, dotProduct_self_eq_l2Norm_sq, unit, one_pow]
  have cross : ((A * P)ᴴ * (A * vecMulVec u u)).trace = 0 := by
    rw [trace_mul_comm, conjTranspose_mul, hP.conjTranspose_eq, mul_assoc, ← mul_assoc _ P,
      hP.mul_eq_zero_symm line orthogonal, zero_mul, mul_zero, trace_zero]
  rw [mul_add, frobeniusNorm_add_sq, cross, map_zero, mul_zero, add_zero, mul_vecMulVec, frobeniusNorm_vecMulVec, unit,
    mul_one, hu, mulVec_smul, mulVec_mulVec, l2Norm_real_smul]
  gcongr
  exact le_mul_of_one_le_left (l2Norm_nonneg _) <| (le_abs_self _).trans' <|
    (one_le_inv₀ (l2Norm_pos.2 new)).2 ((hP.one_sub.l2Norm_mulVec_le w).trans hw)

/-- **Case 1** of Section 10.3. Few well-separated vectors of the unit ball lie near a subspace of small dimension,
because a grid of mesh `1 / t` in the subspace puts them in different cells. -/
theorem card_le_of_near_subspace (hP : IsStarProjection P) {S : Finset X} {f : X → m → ℝ} {γ t : ℝ} (ht : 0 ≤ t)
    (fine : P.trace < (t * (γ / 2)) ^ 2) (short : ∀ x, l2Norm (f x) ≤ 1)
    (separated : ∀ x y, x ≠ y → γ ≤ l2Norm (f x - f y)) (near : ∀ x ∈ S, l2Norm ((1 - P) *ᵥ f x) < γ / 4) :
    #S ≤ Real.exp (P.trace * (2 * t)) := by
  obtain ⟨W, isometry, range_eq⟩ := hP.exists_isometry
  have coordinate (x j) : |(Wᴴ *ᵥ f x) j| ≤ 1 := by
    refine (abs_apply_le_l2Norm _ j).trans ?_
    rw [← l2Norm_isometry_mulVec isometry, mulVec_mulVec, range_eq]
    exact (hP.l2Norm_mulVec_le _).trans (short x)
  let cell (x : X) (j : Fin P.rank) : ℕ := ⌊((Wᴴ *ᵥ f x) j + 1) * t⌋₊
  have close {x y} (same : cell x = cell y) (j) : t * ((Wᴴ *ᵥ f x) j - (Wᴴ *ᵥ f y) j) ≤ 1 := by
    have upper : _ < (cell x j : ℝ) + 1 := Nat.lt_floor_add_one _
    have lower : (cell y j : ℝ) ≤ _ := Nat.floor_le (mul_nonneg (by linarith [(abs_le.1 (coordinate y j)).1]) ht)
    rw [same] at upper
    linarith
  have injective : Set.InjOn cell S := fun x hx y hy same => by
    by_contra ne
    have γ_pos := (l2Norm_nonneg _).trans_lt (near x hx)
    have far : γ / 2 ≤ l2Norm (Wᴴ *ᵥ (f x - f y)) := by
      rw [← l2Norm_isometry_mulVec isometry, mulVec_mulVec, range_eq]
      have rest := l2Norm_sub_le ((1 - P) *ᵥ f x) ((1 - P) *ᵥ f y)
      rw [← mulVec_sub, sub_mulVec _ _ (f x - f y), one_mulVec] at rest
      linarith [l2Norm_sub_l2Norm_le (f x - f y) (P *ᵥ (f x - f y)), separated x y ne, near x hx, near y hy]
    refine fine.not_ge ?_
    calc _ ≤ (t * l2Norm (Wᴴ *ᵥ (f x - f y))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg ht (by linarith)) (mul_le_mul_of_nonneg_left far ht) 2
      _ = ∑ j, (t * ((Wᴴ *ᵥ f x) j - (Wᴴ *ᵥ f y) j)) ^ 2 := by
          simp only [mul_pow, l2Norm_sq_real, Finset.mul_sum, mulVec_sub, Pi.sub_apply]
      _ ≤ ∑ _ : Fin P.rank, 1 := sum_le_sum fun j _ => by nlinarith only [close same j, close same.symm j]
      _ = P.trace := by simp [hP.trace_eq_rank]
  have count := card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (⌊2 * t⌋₊ + 1)) cell
    (fun x _ => Fintype.mem_piFinset.2 fun j => mem_range.2 <| Nat.lt_succ_of_le <| Nat.floor_le_floor <|
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (coordinate x j)).2]) ht) injective
  simp only [Fintype.card_piFinset, card_range, prod_const, card_univ, Fintype.card_fin] at count
  rw [hP.trace_eq_rank, Real.exp_nat_mul]
  calc (#S : ℝ) ≤ (⌊2 * t⌋₊ + 1) ^ P.rank := by exact_mod_cast count
    _ ≤ _ := by gcongr; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * t), Real.add_one_le_exp (2 * t)]

end ThreeQueryLCC.FixedVectors
