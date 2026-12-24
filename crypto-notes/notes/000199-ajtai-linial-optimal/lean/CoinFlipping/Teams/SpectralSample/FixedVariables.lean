import CoinFlipping.Teams.SpectralSample.Weights
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Fourier.Hypercontractivity

/-!
# Averaging over the fixed variables

Each restriction of `f` to a set `J` of variables has weights of its own. Hypercontractivity shows that their average
serves for all of them, at a cost that does not grow with `j`.
-/

namespace CoinFlipping

open Finset Real

variable {n j : ℕ}

/-- `f` with the variables outside `J` fixed to their values in `z`. -/
def restriction (f : (Fin n → Bool) → Bool) (J : Finset (Fin n)) (z x : Fin n → Bool) : Bool := f (J.piecewise x z)

/-- The noise rate `σ = (r - 1) / (r + 1)`, for `r = 3j`, is at least `2 ^ (-1 / j)`. -/
private theorem le_noise_rate (hj : 1 ≤ j) : (2 : ℝ) ^ (-(j : ℝ)⁻¹) ≤ (3 * j - 1) / (3 * j + 1) := by
  rcases hj.eq_or_lt with rfl | hj
  · norm_num [rpow_neg_one]
  have two : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have t0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
  have t1 : 0 ≤ 2⁻¹ - (j : ℝ)⁻¹ := sub_nonneg.2 (inv_anti₀ two_pos two)
  rw [show (3 * j - 1) / (3 * j + 1) = (3 - (j : ℝ)⁻¹) / (3 + (j : ℝ)⁻¹) by field_simp]
  generalize (j : ℝ)⁻¹ = t at t0 t1
  have quadratic : 1 + 0.693 * t + (0.693 * t) ^ 2 / 2 ≤ (2 : ℝ) ^ t := by
    rw [rpow_def_of_pos two_pos]
    exact (quadratic_le_exp_of_nonneg (by positivity)).trans
      (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9]) t0))
  rw [rpow_neg two_pos.le, ← one_div, div_le_div_iff₀ (by positivity) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left quadratic (by linarith : 0 ≤ 3 - t), mul_nonneg t0 t1,
    mul_nonneg (sq_nonneg t) t1, sq_nonneg t]

/-- Equation (7.2), a weighted form of Bonami's inequality. -/
theorem weighted_bonami (hj : 1 ≤ j) (c : (Fin n → Bool) → ℝ) {v : (Fin n → Bool) → ℝ} (hv : ∀ z, 0 < v z) :
    ∑ T : Finset (Fin n), 2 ^ (-(#T / j : ℝ)) * Cube.coeff c T ^ 2 ≤
      (unif _).ex v ^ (3 * j : ℝ)⁻¹ * (unif _).ex fun z => c z ^ 2 * v z ^ (-(3 * j : ℝ)⁻¹) := by
  have rate := le_noise_rate hj
  have r1 : 1 ≤ (3 * j : ℝ) := by linarith [(Nat.one_le_cast (α := ℝ)).2 hj]
  generalize (3 * j : ℝ) = r at rate r1
  have r0 : 0 < r := by linarith
  have term (z) : 0 ≤ c z ^ 2 * v z ^ (-r⁻¹) := mul_nonneg (sq_nonneg _) (rpow_nonneg (hv z).le _)
  have holder : ((unif _).ex fun z => |c z| ^ (1 + (r - 1) / (r + 1))) ≤
      (unif _).ex v ^ (1 / (r + 1)) * ((unif _).ex fun z => c z ^ 2 * v z ^ (-r⁻¹)) ^ (r / (r + 1)) := by
    refine (Law.ex_congr _ fun z => ?_).trans_le (Law.holder_rpow _ (by positivity) (by positivity)
      (by field_simp; ring) (fun z _ => (hv z).le) fun z _ => term z)
    rw [mul_rpow (sq_nonneg _) (rpow_nonneg (hv z).le _), ← rpow_mul (hv z).le, mul_left_comm, ← rpow_add (hv z),
      show 1 / (r + 1) + -r⁻¹ * (r / (r + 1)) = 0 by field_simp; ring, rpow_zero, mul_one, ← sq_abs, ← rpow_two,
      ← rpow_mul (abs_nonneg _)]
    congr 1; field_simp; ring
  have mean := (Law.ex_pos (unif _) hv).le
  have mean' := Law.ex_nonneg (unif _) _ term
  calc _ ≤ ∑ T : Finset (Fin n), ((r - 1) / (r + 1)) ^ #T * Cube.coeff c T ^ 2 := by
        refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [show -(#T / j : ℝ) = -(j : ℝ)⁻¹ * #T by ring, rpow_mul two_pos.le, rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) rate _
    _ ≤ _ := Cube.sum_pow_mul_coeff_sq_le (le_trans (by positivity) rate) ((div_le_one (by linarith)).2 (by linarith)) c
    _ ≤ _ := rpow_le_rpow (Law.ex_nonneg _ _ fun _ => by positivity) holder
        (div_nonneg two_pos.le (add_nonneg zero_le_one (le_trans (by positivity) rate)))
    _ = _ := by
        rw [mul_rpow (rpow_nonneg mean _) (rpow_nonneg mean' _), ← rpow_mul mean, ← rpow_mul mean',
          show 1 + (r - 1) / (r + 1) = 2 * r / (r + 1) by field_simp; ring,
          show r / (r + 1) * (2 / (2 * r / (r + 1))) = 1 by field_simp, rpow_one]
        congr 2; field_simp

/-- As a function of the fixed variables, the coefficient of a restriction at `S ∩ J` has the coefficient `F̂(S)` at
`S \ J`. -/
private theorem coeff_coeff_restrict (F : (Fin n → Bool) → ℝ) (J S : Finset (Fin n)) :
    Cube.coeff (fun z => Cube.coeff (fun x => F (J.piecewise x z)) (S ∩ J)) (S \ J) = Cube.coeff F S := by
  simp only [Cube.coeff_restrict, Cube.coeff_sum, Cube.coeff_const_mul, Cube.coeff_chi]
  rw [sum_eq_single_of_mem S (by simp), ite_eq_left rfl, mul_one]
  intro T hT ne
  rw [ite_eq_right fun h => ne (by rw [← sdiff_union_inter T J, h, (mem_filter.1 hT).2, sdiff_union_inter]), mul_zero]

namespace TupleWeights

/-- The contribution of the sets `S` whose free part is `V`. -/
private theorem rarity_average_le (hj : 1 ≤ j) (F : (Fin n → Bool) → ℝ) (J V : Finset (Fin n))
    (w : (Fin n → Bool) → TupleWeights n j) :
    (∑ S with S ∩ J = V, 2 ^ (-(#(S \ J) / j : ℝ)) * Cube.coeff F S ^ 2) * (average (unif _) w).rarity V ≤
      (unif _).ex fun z => Cube.coeff (fun x => F (J.piecewise x z)) V ^ 2 * (w z).rarity V := by
  obtain h | ⟨U, hU, h⟩ := (average (unif _) w).rarity_cases V <;> rw [h]
  · exact (mul_zero _).trans_le (Law.ex_nonneg _ _ fun z => mul_nonneg (sq_nonneg _) (rarity_nonneg _ _))
  have pos := (average (unif _) w).pos U
  rw [rpow_neg pos.le, ← div_eq_mul_inv, div_le_iff₀' (rpow_pos_of_pos pos _)]
  let c (z : Fin n → Bool) := Cube.coeff (fun x => F (J.piecewise x z)) V
  calc _ = ∑ T ∈ image (· \ J) {S | S ∩ J = V}, 2 ^ (-(#T / j : ℝ)) * Cube.coeff c T ^ 2 := by
        rw [sum_image fun S hS T hT (h : S \ J = T \ J) => by
          rw [← sdiff_union_inter S J, h, (mem_filter.1 hS).2, ← (mem_filter.1 hT).2, sdiff_union_inter]]
        exact sum_congr rfl fun S hS => by rw [← coeff_coeff_restrict F J S, (mem_filter.1 hS).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun T _ _ =>
        mul_nonneg (rpow_nonneg two_pos.le _) (sq_nonneg _)
    _ ≤ _ := weighted_bonami hj c fun z => (w z).pos U
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Law.ex_mono _ fun z => mul_le_mul_of_nonneg_left ((w z).le_rarity hU) (sq_nonneg _)) (rpow_nonneg pos.le _)

/-- Equation (7.3) for one set `J` of free variables. -/
theorem average_fixed_variables (hj : 1 ≤ j) (f : (Fin n → Bool) → Bool) (J : Finset (Fin n))
    (w : (Fin n → Bool) → TupleWeights n j) :
    ((spectralSample f).ex fun S => 2 ^ (-((#S + 2 * #(S ∩ J)) / j : ℝ)) * (average (unif _) w).rarity (S ∩ J)) ≤
      (unif _).ex fun z => (w z).cost (restriction f J z) := by
  simp only [cost, ex_spectralSample, Law.ex_sum]
  rw [← sum_fiberwise univ (· ∩ J)]
  refine sum_le_sum fun V _ => ?_
  have := mul_le_mul_of_nonneg_left (rarity_average_le hj (fun x => bitSign (f x)) J V w)
    (rpow_nonneg two_pos.le (-(3 * #V / j : ℝ)))
  rw [sum_mul, mul_sum, ← Law.ex_const_mul] at this
  refine (sum_congr rfl fun S hS => ?_).trans_le (this.trans_eq (Law.ex_congr _ fun z => mul_left_comm _ _ _))
  obtain rfl := (mem_filter.1 hS).2
  rw [show -((#S + 2 * #(S ∩ J)) / j : ℝ) = -(3 * #(S ∩ J) / j : ℝ) + -(#(S \ J) / j : ℝ) by
    rw [← card_sdiff_add_card_inter S J]; push_cast; ring, rpow_add two_pos]
  ring

end TupleWeights

end CoinFlipping
