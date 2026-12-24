import PlantedClique.Gaussians.Frames
import PlantedClique.Signs.OperatorNorm
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Numerical

/-!
# The singular values of a Gaussian matrix

A Gaussian matrix sends each unit vector to a Gaussian vector, whose length is concentrated. A union bound over a net
extends this to all unit vectors at once.

The matrices whose polar factors the parties take are `n` times as long as they are wide. So most bounds are stated for
large `n`, with a chance of failure of `n ^ (-C)` for any given `C`.
-/

noncomputable section

namespace PlantedClique

open Filter Finset Matrix MeasureTheory Real

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-! ## The length of a Gaussian vector -/

/-- The squared length is close to the dimension, except with exponentially small probability. -/
theorem exists_chiSquare_rate {ε : ℝ} (pos : 0 < ε) : ∃ κ > 0, ∀ (I : Type) [Fintype I],
    ((gaussian I).pr fun g => ε * Fintype.card I < |g ⬝ᵥ g - Fintype.card I|)
      ≤ 2 * exp (-(Fintype.card I * κ) / 2) := by
  obtain ⟨δ, hδ, below⟩ := _root_.exists_between (lt_min pos one_pos)
  obtain ⟨smaller, small⟩ := lt_min_iff.1 below
  -- Chernoff's rate for a squared length of `r` times the dimension is positive, unless `r = 1`.
  let rate (r : ℝ) : ℝ := r - 1 - log r
  have long : 0 < rate (1 + δ) := sub_pos.2 (log_lt_sub_one_of_pos (by linarith) (by linarith))
  have short : 0 < rate (1 - δ) := sub_pos.2 (log_lt_sub_one_of_pos (by linarith) (by linarith))
  refine ⟨_, lt_min long short, fun I _ => ?_⟩
  have less := mul_le_mul_of_nonneg_right smaller.le (Fintype.card I).cast_nonneg
  calc _ ≤ (gaussian I).pr fun g => (1 + δ) * Fintype.card I ≤ g ⬝ᵥ g ∨ g ⬝ᵥ g ≤ (1 - δ) * Fintype.card I :=
        Random.pr_mono _ fun g far => (lt_abs.1 far).imp (fun _ => by linarith) fun _ => by linarith
    _ ≤ exp (-(Fintype.card I * rate (1 + δ)) / 2) + exp (-(Fintype.card I * rate (1 - δ)) / 2) :=
        (Random.pr_or_le _ _ _).trans
          (add_le_add (stdGaussian_sq_ge_le (by linarith)) (stdGaussian_sq_le_le (by linarith) (by linarith)))
    _ ≤ _ := by
        rw [two_mul]
        gcongr
        exacts [min_le_left _ _, min_le_right _ _]

/-- The same event, for the vector divided by the root of its dimension. -/
theorem lt_abs_scaled_length_iff [Nonempty I] (ε : ℝ) (g : I → ℝ) :
    ε < |((√(Fintype.card I))⁻¹ • g) ⬝ᵥ (√(Fintype.card I))⁻¹ • g - 1| ↔
      ε * Fintype.card I < |g ⬝ᵥ g - Fintype.card I| := by
  have pos : (0 : ℝ) < Fintype.card I := by positivity
  rw [smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, mul_self_sqrt pos.le, smul_eq_mul, inv_mul_eq_div,
    div_sub_one pos.ne', abs_div, abs_of_pos pos, lt_div_iff₀ pos]

/-- In dimension `n` or more, the exception is negligible. -/
theorem eventually_gaussian_length {ε : ℝ} (pos : 0 < ε) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I], n ≤ Fintype.card I →
      ((gaussian I).pr fun g => ε * Fintype.card I < |g ⬝ᵥ g - Fintype.card I|) ≤ 1 / (n : ℝ) ^ C := by
  obtain ⟨κ, hκ, tail⟩ := exists_chiSquare_rate pos
  filter_upwards [show ∀ᶠ n : ℕ in atTop, 2 * exp (-(n * κ) / 2) ≤ 1 / (n : ℝ) ^ C by growth] with n small I _ large
  grw [tail I, ← large, small]

/-- Even in low dimension, the squared length is hardly ever many times the dimension. -/
theorem eventually_gaussian_short {ε : ℝ} (pos : 0 < ε) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Type) [Fintype J] [Nonempty J],
      ((gaussian J).pr fun g => ε * √(n * Fintype.card J) < l2Norm g) ≤ 1 / (n : ℝ) ^ C := by
  obtain ⟨c, hc, square⟩ : ∃ c > 0, ε ^ 2 = c := ⟨_, by positivity, rfl⟩
  have estimates : ∀ᶠ n : ℕ in atTop,
      1 ≤ c * n ∧ √n ≤ c * n - 1 - log (c * n) ∧ exp (-√n / 2) ≤ 1 / (n : ℝ) ^ C := by growth
  filter_upwards [estimates] with n ⟨large, rate, small⟩ J _ _
  have dimension : (1 : ℝ) ≤ Fintype.card J := Nat.one_le_cast.2 Fintype.card_pos
  calc _ ≤ (gaussian J).pr fun g => c * n * Fintype.card J ≤ g ⬝ᵥ g := Random.pr_mono _ fun g long => by
        have long := pow_le_pow_left₀ (by positivity) long.le 2
        rwa [mul_pow, square, sq_sqrt (by positivity), ← mul_assoc, ← dotProduct_self_eq_l2Norm_sq] at long
    _ ≤ exp (-(Fintype.card J * (c * n - 1 - log (c * n))) / 2) := stdGaussian_sq_ge_le large
    _ ≤ _ := by grw [← rate, ← dimension, one_mul, small]

/-- So a fixed vector is nearly orthogonal to all the scaled columns of a tall Gaussian matrix together. -/
theorem eventually_image_short {ε : ℝ} (pos : 0 < ε) (C : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty J], n * Fintype.card J ≤ Fintype.card I → ∀ v, l2Norm v ≤ 1 →
      ((gaussianMatrix I J).pr fun G => ε < l2Norm (((√(Fintype.card I))⁻¹ • G)ᵀ *ᵥ v)) ≤ 1 / (n : ℝ) ^ C := by
  classical
  filter_upwards [eventually_gaussian_short pos C] with n short I J _ _ _ tall v hv
  obtain rfl | nonzero := eq_or_ne v 0
  · simp [Random.pr, pos.le.not_gt]
  have : Nonempty I := nonempty_of_unit (l2Norm_unit nonzero)
  have root : 0 < √(Fintype.card I) := by positivity
  have longer (G : Matrix I J ℝ) (long : ε < l2Norm (((√(Fintype.card I))⁻¹ • G)ᵀ *ᵥ v)) :
      ε * √(n * Fintype.card J) < l2Norm (Gᵀ *ᵥ unit v) :=
    calc _ ≤ ε * √(Fintype.card I) := by gcongr; exact_mod_cast tall
      _ < l2Norm (Gᵀ *ᵥ v) := by
          rwa [transpose_smul, smul_mulVec, l2Norm_smul_of_nonneg (by positivity), lt_inv_mul_iff₀' root] at long
      _ = l2Norm v * l2Norm (Gᵀ *ᵥ unit v) := by
          rw [← l2Norm_smul_of_nonneg (l2Norm_nonneg v), ← mulVec_smul, l2Norm_smul_unit]
      _ ≤ _ := mul_le_of_le_one_left (l2Norm_nonneg _) hv
  -- The image of a unit vector under `Gᵀ` is a Gaussian vector.
  have rare := short J
  rw [← gaussianMatrix_map_mulVec (l2Norm_unit nonzero), ← gaussianMatrix_map_transpose, Random.map_map,
    Random.pr_map] at rare
  exact (Random.pr_mono _ longer).trans rare

/-! ## All directions at once -/

/-- A symmetric matrix shows half of its norm on one of exponentially many fixed unit vectors. -/
theorem exists_test_vectors (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] : ∃ net : Finset (J → ℝ),
    #net ≤ exp (6 * Fintype.card J) ∧ (∀ u ∈ net, l2Norm u = 1) ∧
      ∀ E : Matrix J J ℝ, E.IsHermitian → ∃ u ∈ net, E.opNorm / 2 ≤ |u ⬝ᵥ E *ᵥ u| := by
  classical
  obtain ⟨net, few, short, covers⟩ := exists_quarter_net J
  refine ⟨(net.erase 0).image unit, by grw [card_image_le, card_erase_le, few],
    forall_mem_image.2 fun z hz => l2Norm_unit (ne_of_mem_erase hz), fun E symmetric => ?_⟩
  -- The norm is attained at an eigenvector `x`. Moving to a nearby point `z` of the net loses a quarter of it twice.
  obtain ⟨x, hx, top⟩ : ∃ x, l2Norm x = 1 ∧ |x ⬝ᵥ E *ᵥ x| = E.opNorm :=
    have ⟨j, top⟩ := symmetric.exists_abs_eigenvalues_eq_opNorm
    ⟨_, l2Norm_eq_one_iff.2 (symmetric.isDiagonalization.star_col_dotProduct_self j),
      (congrArg _ (symmetric.isDiagonalization.re_col_dotProduct_mulVec j)).trans top⟩
  obtain ⟨z, hz, near⟩ := covers x hx.le
  refine ⟨unit z, mem_image_of_mem _ (mem_erase.2 ⟨fun zero => by norm_num [zero, hx] at near, hz⟩), ?_⟩
  have short := short z hz
  have left : |(x - z) ⬝ᵥ E *ᵥ x| ≤ E.opNorm * (1 / 4) * 1 := by grw [abs_dotProduct_mulVec_le, near, hx]
  have right : |z ⬝ᵥ E *ᵥ (x - z)| ≤ E.opNorm * 1 * (1 / 4) := by grw [abs_dotProduct_mulVec_le, short, near]
  have scaled : |z ⬝ᵥ E *ᵥ z| ≤ 1 * (1 * |unit z ⬝ᵥ E *ᵥ unit z|) := by
    conv_lhs => rw [← l2Norm_smul_unit z]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (l2Norm_nonneg z)]
    gcongr
  have split : x ⬝ᵥ E *ᵥ x = (x - z) ⬝ᵥ E *ᵥ x + z ⬝ᵥ E *ᵥ (x - z) + z ⬝ᵥ E *ᵥ z := by simp [mulVec_sub]
  rw [split] at top
  linarith [abs_add_three ((x - z) ⬝ᵥ E *ᵥ x) (z ⬝ᵥ E *ᵥ (x - z)) (z ⬝ᵥ E *ᵥ z)]

/-- The union bound over the net. -/
theorem pr_not_nearlyOrthonormal_le [Nonempty I] [Nonempty J] (ε : ℝ) :
    ((gaussianMatrix I J).pr fun G => ¬NearlyOrthonormal ε ((√(Fintype.card I))⁻¹ • G))
      ≤ exp (6 * Fintype.card J) * (gaussian I).pr fun g => ε / 2 * Fintype.card I < |g ⬝ᵥ g - Fintype.card I| := by
  classical
  obtain ⟨net, few, units, tests⟩ := exists_test_vectors J
  calc _ ≤ (gaussianMatrix I J).pr fun G =>
        ∃ u : net, ε / 2 * Fintype.card I < |(G *ᵥ u.1) ⬝ᵥ G *ᵥ u.1 - Fintype.card I| := by
        refine Random.pr_mono _ fun G far => ?_
        obtain ⟨u, hu, shows⟩ := tests _ ((isHermitian_gram ((√(Fintype.card I))⁻¹ • G)).sub isHermitian_one)
        rw [sub_mulVec, dotProduct_sub, one_mulVec, dotProduct_self_of_unit (units u hu), ← mulVec_mulVec,
          dotProduct_comm, adjoint_dotProduct, smul_mulVec] at shows
        exact ⟨⟨u, hu⟩, (lt_abs_scaled_length_iff _ _).1 (by linarith [not_le.1 far])⟩
    _ ≤ ∑ _u : net, (gaussian I).pr fun g => ε / 2 * Fintype.card I < |g ⬝ᵥ g - Fintype.card I| :=
        (Random.pr_exists_le _ _).trans <| sum_le_sum fun u _ => by
          rw [← gaussianMatrix_map_mulVec (I := I) (units u.1 u.2), Random.pr_map]
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right few (Random.pr_nonneg _ _)

/-- A Gaussian matrix that is much taller than wide has nearly orthonormal columns, once they are scaled. -/
theorem eventually_nearlyOrthonormal {ε : ℝ} (pos : 0 < ε) (C : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J], n * Fintype.card J ≤ 2 * Fintype.card I →
      ((gaussianMatrix I J).pr fun G => ¬NearlyOrthonormal ε ((√(Fintype.card I))⁻¹ • G)) ≤ 1 / (n : ℝ) ^ C := by
  obtain ⟨κ, hκ, tail⟩ := exists_chiSquare_rate (half_pos pos)
  have estimates : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ √n + 6 ≤ n * κ / 4 ∧ 2 * exp (-√n) ≤ 1 / (n : ℝ) ^ C := by growth
  filter_upwards [estimates] with n ⟨hn, rate, small⟩ I J _ _ _ _ tall
  have : Nonempty I := Fintype.card_pos_iff.1 (by have := Nat.mul_pos hn (Fintype.card_pos (α := J)); omega)
  have tall : (n * Fintype.card J : ℝ) ≤ 2 * Fintype.card I := by exact_mod_cast tall
  -- The net is exponential in the width, but the tail is exponential in the height.
  have exponent : 6 * Fintype.card J + -(Fintype.card I * κ) / 2 ≤ -√n := by
    linarith [mul_le_mul_of_nonneg_right tall hκ.le, mul_le_mul_of_nonneg_right rate (Fintype.card J).cast_nonneg,
      le_mul_of_one_le_right (sqrt_nonneg n) (Nat.one_le_cast.2 (Fintype.card_pos (α := J)))]
  calc _ ≤ exp (6 * Fintype.card J) * (2 * exp (-(Fintype.card I * κ) / 2)) := by
        grw [pr_not_nearlyOrthonormal_le, tail I]
    _ ≤ 2 * exp (-√n) := by rw [mul_left_comm, ← exp_add]; gcongr
    _ ≤ _ := small

/-- A Gaussian matrix with `d` rows and at most as many columns rarely has a norm above `20 √d`. -/
theorem pr_opNorm_gaussianMatrix_le (I J : Type) [Fintype I] [Fintype J] (tall : Fintype.card J ≤ Fintype.card I) :
    ((gaussianMatrix I J).pr fun G => 20 * √(Fintype.card I) < G.opNorm) ≤ exp (-Fintype.card I) := by
  classical
  cases isEmpty_or_nonempty J
  · simp [Random.pr, Subsingleton.elim _ (0 : Matrix I J ℝ), not_lt.2, exp_nonneg]
  have : Nonempty I := Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le tall)
  have pos : (0 : ℝ) < Fintype.card I := by positivity
  have rate : log 20 ≤ 5 := by numerical
  -- Such a norm shows on the net as a squared length above `20 d`, and that is rare enough to pay for the net.
  have long (g : I → ℝ) (far : 38 / 2 * Fintype.card I < |g ⬝ᵥ g - Fintype.card I|) : 20 * Fintype.card I ≤ g ⬝ᵥ g := by
    rcases lt_abs.1 far with _ | _ <;> linarith [dotProduct_self_eq_l2Norm_sq g, sq_nonneg (l2Norm g)]
  calc _ ≤ (gaussianMatrix I J).pr fun G => ¬NearlyOrthonormal 38 ((√(Fintype.card I))⁻¹ • G) := by
        refine Random.pr_mono _ fun G large near => large.not_ge ?_
        have bound := near.opNorm_le
        rw [opNorm_real_smul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at bound
        linarith
    _ ≤ exp (6 * Fintype.card J) * exp (-(Fintype.card I * (20 - 1 - log 20)) / 2) := by
        grw [pr_not_nearlyOrthonormal_le, Random.pr_mono _ long]
        gcongr
        exact stdGaussian_sq_ge_le (by norm_num)
    _ ≤ exp (-Fintype.card I) := by
        rw [← exp_add, exp_le_exp]
        grw [tall, rate]
        linarith

end PlantedClique
