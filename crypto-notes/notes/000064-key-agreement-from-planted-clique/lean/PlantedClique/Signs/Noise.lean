import PlantedClique.Signs.Definitions
import Shared.Probability.Concentration.Moments
import Shared.LinearAlgebra.OperatorNorm

/-!
# First facts on noise and noisy copies

Noise is the noisy copy of 0. Like Gaussians, its entries are independent and symmetric, and have variance 1. Unlike
Gaussians, they are bounded.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

variable {I J : Type} {K : ℕ}

/-! ## Arrays as matrices -/

theorem mat_zero : mat (0 : I × J → ℝ) = 0 := rfl

theorem mat_add (G G' : I × J → ℝ) : mat (G + G') = mat G + mat G' := rfl

theorem mat_outer (c : I → ℝ) (φ : J → ℝ) : mat (outer c φ) = vecMulVec c φ := rfl

theorem mat_outer_mulVec [Fintype J] (c : I → ℝ) (φ ψ : J → ℝ) : mat (outer c φ) *ᵥ ψ = (φ ⬝ᵥ ψ) • c := by
  rw [mat_outer, vecMulVec_mulVec, op_smul_eq_smul]

theorem mat_smul_outer_mulVec [Fintype J] (ρ : ℝ) (c : I → ℝ) (φ ψ : J → ℝ) :
    mat (ρ • outer c φ) *ᵥ ψ = (ρ * φ ⬝ᵥ ψ) • c := by
  rw [mul_smul, ← mat_outer_mulVec]
  exact smul_mulVec ρ (mat (outer c φ)) ψ

variable [Fintype I] [Fintype J] {u : I → ℝ}

theorem outer_dotProduct (x : I → ℝ) (y : J → ℝ) (G : I × J → ℝ) : outer x y ⬝ᵥ G = x ⬝ᵥ mat G *ᵥ y := by
  simp only [dotProduct, mulVec, outer, mat, of_apply, Fintype.sum_prod_type, mul_sum, mul_assoc, mul_comm (y _)]

theorem outer_dotProduct_outer (x x' : I → ℝ) (y y' : J → ℝ) : outer x y ⬝ᵥ outer x' y' = x ⬝ᵥ x' * y ⬝ᵥ y' := by
  simp only [dotProduct, outer, Fintype.sum_prod_type, sum_mul_sum, mul_mul_mul_comm]

/-! ## Spreading -/

theorem spread_zero : spread K (0 : I → ℝ) = unif _ := by simp only [spread, Pi.zero_apply, zero_div, signs_zero]

theorem noisyCopy_zero : noisyCopy K (0 : I → ℝ) = noise K I := by rw [noisyCopy, spread_zero, noise]

/-- The means of the signs Sg_K(u) form a vector of the same length as `u`. -/
theorem l2Norm_spread (hK : 0 < K) (u : I → ℝ) : (l2Norm fun q : I × Fin K => u q.1 / √K) = l2Norm u := by
  simp [l2Norm_real, Fintype.sum_prod_type, div_pow, mul_div_cancel₀, hK.ne']

/-- They are not clipped if the entries of `u` are at most √K. -/
theorem abs_div_sqrt_le {x : ℝ} (h : |x| ≤ √K) : |x / √K| ≤ 1 := by
  grw [abs_div, h, abs_of_nonneg (Real.sqrt_nonneg _), div_self_le_one]

/-- The signs that make up noise may be numbered by any finite set. -/
theorem noise_card (R : Type) [Fintype R] : noise (Fintype.card R) I = (signs (0 : I × R → ℝ)).map rowSum := by
  rw [noise, ← signs_zero, ← signs_map_comp (fun _ : I × R => 0)
    ((Equiv.refl I).prodCongr (Fintype.equivFin R).symm).injective, Law.map_map]
  refine Law.map_congr _ fun y => funext fun i => ?_
  rw [rowSum, Fintype.card_fin]
  exact congrArg (· / _) ((Fintype.equivFin R).symm.sum_comp fun r => sgn (y (i, r)))

/-! ## The entries are bounded -/

omit [Fintype I] in
theorem abs_rowSum_le (y : I × Fin K → Bool) (i : I) : |rowSum y i| ≤ √K := by
  grw [rowSum, abs_div, abs_sum_le_sum_abs]
  simp [abs_of_nonneg]

theorem abs_le_of_mem_noisyCopy {x : I → ℝ} (mem : x ∈ (noisyCopy K u).support) (i : I) : |x i| ≤ √K := by
  obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 mem
  exact abs_rowSum_le y i

theorem abs_le_of_mem_noise {x : I → ℝ} (mem : x ∈ (noise K I).support) (i : I) : |x i| ≤ √K :=
  abs_le_of_mem_noisyCopy (u := 0) (by rwa [noisyCopy_zero]) i

/-! ## The entries are independent -/

/-- A noisy copy of one number. -/
def noisyNumber (K : ℕ) (x : ℝ) : Law ℝ := (signs fun _ : Fin K => x / √K).map fun y => (∑ r, sgn (y r)) / √K

theorem noisyCopy_eq_pi (K : ℕ) (u : I → ℝ) : noisyCopy K u = Law.pi fun i => noisyNumber K (u i) := by
  simp only [noisyCopy, spread, signs, noisyNumber, Law.pi_map, Law.pi_uncurry (ι := I), Law.map_map]
  exact Law.map_congr _ fun y => funext fun i => by rw [rowSum, Fintype.card_fin]

/-- So two vectors can be copied together or one after the other. -/
theorem noisyCopy_sumElim (K : ℕ) (u : I → ℝ) (w : J → ℝ) :
    noisyCopy K (Sum.elim u w) = (noisyCopy K u).bind fun x => (noisyCopy K w).map (Sum.elim x) := by
  simp only [noisyCopy_eq_pi]
  exact Law.pi_sumElim _

theorem noise_sum (K : ℕ) : noise K (I ⊕ J) = (noise K I).bind fun x => (noise K J).map (Sum.elim x) := by
  simp only [← noisyCopy_zero, ← noisyCopy_sumElim, Sum.elim_zero_zero]

/-! ## One entry -/

/-- Negating a number negates its noisy copy. -/
theorem noisyNumber_neg (K : ℕ) (x : ℝ) : noisyNumber K (-x) = (noisyNumber K x).map fun y => -y := by
  have flipped (a : ℝ) : randomSign (-a) = (randomSign a).map not := Law.ext' fun f => by
    simp only [Law.ex_map, ex_randomSign, clip_neg, Bool.not_true, Bool.not_false]
    ring
  simp only [noisyNumber, signs, neg_div, flipped, Law.pi_map, Law.map_map, sgn_not, sum_neg_distrib]

/-- An entry of noise has variance 1. -/
theorem ex_rowSum_sq (hK : 0 < K) (i : I) : ((unif (I × Fin K → Bool)).ex fun y => rowSum y i ^ 2) = 1 := by
  have sums := Law.ex_pi_sum_sq (fun _ : I × Fin K => unif Bool) ({i} ×ˢ univ) (fun _ => sgn) (by simp [ex_unif_bool])
  simp only [sum_product, sum_singleton] at sums
  simp [rowSum, div_pow, Law.ex_div_const, unif_fun, sums, hK.ne']

end PlantedClique
