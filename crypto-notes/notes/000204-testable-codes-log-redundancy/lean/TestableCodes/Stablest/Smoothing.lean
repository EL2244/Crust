import Shared.Probability.Fourier.Hypercontractivity

/-!
# Smoothing a function on the cube

A little noise hardly changes the noise stability of a function, and neither does pulling its values slightly towards
`1 / 2`. Noise has a large effect on fourth moments, by hypercontractivity.
-/

noncomputable section

namespace TestableCodes.Stablest
open Cube Finset

variable {I B : Type} [Fintype I] [DecidableEq I] [BitType B] [Finite B] [Nonempty B] {ρ η l u : ℝ} {f : (I → B) → ℝ}

/-- Noise takes averages, so it keeps the values in any interval. -/
theorem noiseOp_mem_Icc (hη : η ∈ Set.Icc 0 1) (hf : ∀ x, f x ∈ Set.Icc l u) (x : I → B) :
    noiseOp (1 - η) f x ∈ Set.Icc l u := by
  rw [noiseOp_eq_ex (abs_le.2 ⟨by linarith [hη.2], by linarith [hη.1]⟩)]
  exact ⟨Law.const_le_ex _ fun y => (hf y).1, Law.ex_le_const _ fun y => (hf y).2⟩

/-- If a bounded function has a small second moment, then after noise its fourth moment is far smaller still. This is
hypercontractivity with the exponents `2` and `2 + 2 η`. -/
theorem ex_noiseOp_pow_four_le (hη : η ∈ Set.Icc 0 1) (hf : ∀ x, f x ∈ Set.Icc (-1) 1) :
    ((unif (I → B)).ex fun x => noiseOp (1 - η) f x ^ 4) ≤ ((unif (I → B)).ex fun x => f x ^ 2) ^ (1 + η) := by
  have ⟨hη₀, hη₁⟩ := hη
  have moments := hypercontractivity (p := 2) (q := 2 * (1 + η)) (ρ := 1 - η) one_le_two le_rfl (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left hη₁ (sq_nonneg η), sq_nonneg η]) f
  simp only [Real.rpow_two, sq_abs] at moments
  rw [Real.rpow_inv_le_iff_of_pos (Law.ex_nonneg _ _ fun _ => by positivity)
    (Real.rpow_nonneg (Law.ex_nonneg _ _ fun _ => sq_nonneg _) _) (by linarith),
    ← Real.rpow_mul (Law.ex_nonneg _ _ fun _ => sq_nonneg _), inv_mul_cancel_left₀ two_ne_zero] at moments
  refine (Law.ex_mono _ fun x => ?_).trans moments
  rw [← Even.pow_abs (by decide), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (abs_le.2 (noiseOp_mem_Icc hη hf x)) (by linarith)
    (by push_cast; linarith)

/-- Move every value a fraction `η` of the way towards `1 / 2`. -/
def shrink (η : ℝ) (f : (I → B) → ℝ) (x : I → B) : ℝ := η / 2 + (1 - η) * f x

theorem shrink_mem_Icc (hη : η ∈ Set.Icc 0 1) (hf : ∀ x, f x ∈ Set.Icc 0 1) (x : I → B) :
    shrink η f x ∈ Set.Icc (η / 2) (1 - η / 2) := by
  have lower := mul_nonneg (sub_nonneg.2 hη.2) (hf x).1
  have upper := mul_le_of_le_one_right (sub_nonneg.2 hη.2) (hf x).2
  rw [shrink]
  constructor <;> linarith

theorem abs_ex_shrink_sub_le (hη : 0 ≤ η) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |(unif (I → B)).ex (shrink η f) - (unif (I → B)).ex f| ≤ η / 2 :=
  Law.abs_ex_sub_le_const _ fun x => by
    rw [shrink, abs_le]
    constructor <;> linarith [mul_nonneg hη (hf x).1, mul_le_of_le_one_right hη (hf x).2]

theorem influence_shrink_le (hη : η ∈ Set.Icc 0 1) (i : I) : influence (shrink η f) i ≤ influence f i :=
  Law.ex_mono _ fun x => le_of_eq_of_le (by simp only [shrink]; ring) <|
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (n := 2) (sub_nonneg.2 hη.2) (sub_le_self 1 hη.1))

/-- In low degree the extra factor is close to `1`, and in high degree `ρ ^ k` is small anyway. -/
theorem pow_le_damped (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hη : η ∈ Set.Icc 0 1) (k : ℕ) :
    ρ ^ k ≤ ρ ^ k * (1 - η) ^ (2 * (k + 1)) + 2 * η / (1 - ρ) := by
  have geometric : (k + 1) * ρ ^ k ≤ ∑ j ∈ range (k + 1), ρ ^ j := by
    simpa using sum_le_sum fun j (hj : j ∈ range (k + 1)) => pow_le_pow_of_le_one hρ₀ hρ₁.le (mem_range_succ_iff.1 hj)
  have total : ∑ j ∈ range (k + 1), ρ ^ j ≤ 1 / (1 - ρ) := by
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1) hρ₀ hρ₁
  have bernoulli := one_add_mul_sub_le_pow (a := 1 - η) (by linarith [hη.2]) (2 * (k + 1))
  push_cast at bernoulli
  rw [← mul_one_div]
  linarith [mul_le_mul_of_nonneg_left bernoulli (pow_nonneg hρ₀ k),
    mul_le_mul_of_nonneg_left (geometric.trans total) hη.1]

/-- **Smoothing costs little noise stability.** -/
theorem stability_le_smoothed (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hη : η ∈ Set.Icc 0 1) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    ∑ S : Finset I, ρ ^ #S * coeff f S ^ 2 ≤
      ∑ S : Finset I, ρ ^ #S * coeff (noiseOp (1 - η) (shrink η f)) S ^ 2 + 2 * η / (1 - ρ) := by
  have shrunk (S : Finset I) : ((1 - η) * coeff f S) ^ 2 ≤ coeff (shrink η f) S ^ 2 := by
    unfold shrink
    rw [coeff_add, coeff_const, coeff_const_mul]
    split_ifs with empty
    · rw [empty, coeff_empty]
      exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hη.2) (Law.ex_nonneg _ _ fun x => (hf x).1))
        (by linarith [hη.1]) 2
    · rw [zero_add]
  have term (S : Finset I) : ρ ^ #S * coeff f S ^ 2 ≤
      ρ ^ #S * coeff (noiseOp (1 - η) (shrink η f)) S ^ 2 + 2 * η / (1 - ρ) * coeff f S ^ 2 :=
    calc ρ ^ #S * coeff f S ^ 2
      _ ≤ (ρ ^ #S * (1 - η) ^ (2 * (#S + 1)) + 2 * η / (1 - ρ)) * coeff f S ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_damped hρ₀ hρ₁ hη _) (sq_nonneg _)
      _ = ρ ^ #S * (((1 - η) ^ #S) ^ 2 * ((1 - η) * coeff f S) ^ 2) + 2 * η / (1 - ρ) * coeff f S ^ 2 := by
        generalize 1 - η = θ
        ring
      _ ≤ _ := by grw [shrunk S, coeff_noiseOp, mul_pow]
  refine (sum_le_sum fun S _ => term S).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl <| mul_le_of_le_one_right (div_nonneg (by linarith [hη.1]) (by linarith)) <|
    sum_coeff_sq_le_one (fun x => (abs_of_nonneg (hf x).1).trans_le (hf x).2) _

end TestableCodes.Stablest
