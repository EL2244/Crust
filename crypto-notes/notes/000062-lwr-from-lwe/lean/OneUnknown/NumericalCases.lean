import OneUnknown.KeyExchange
import OneUnknown.KeyExchange.Agreement
import OneUnknown.FewMoreUnknowns
import OneUnknown.SameDimension
import OneUnknown.Tests.Errors

/-! # The numerical cases -/

namespace OneUnknown

set_option exponentiation.threshold 5000

theorem ν_two_pow (e : ℕ) : ν (2 ^ (e + 1)) = 2⁻¹ := ν_prime_power Nat.prime_two e.succ_pos rfl

theorem rounding_numerical : Rounding.Numerical := by
  have reduction := (rounding 768 1536 (2 ^ 13) 8 (2 ^ 10) (2 ^ 12) rfl).1
  rw [show roundingError 8 (2 ^ 10) (2 ^ 12) = interval 8 4 from rfl] at reduction
  exact reduction.mono (by decide) fun ε => by rw [ν_two_pow]

/-- The error of rounding off one bit is one more fair bit. -/
theorem one_coin_fewer (flips : ℕ) (shift : ℤ) :
    convolution (interval 2 1) (fairBits flips shift) = fairBits (flips + 1) shift := by
  refine Law.ext' fun F => ?_
  rw [fairBits, fairBits, binomial_succ, coin_half]
  simp [convolution, interval, ex_unif, add_sub_assoc]

theorem noise_then_rounding_numerical : NoiseThenRounding.Numerical := by
  have reduction := noise_then_rounding 640 1280 (2 ^ 15) 2 (2 ^ 14) (2 ^ 14) (fairBits 15 8) rfl
  rw [show roundingError 2 (2 ^ 14) (2 ^ 14) = interval 2 1 from rfl, one_coin_fewer] at reduction
  exact reduction.mono (by decide) fun ε => by rw [ν_two_pow]

theorem rounded_both_sides_numerical : RoundedBothSides.Numerical := by
  intro M
  have uniform :=
    rounded_both_sides 976 1985 (2 ^ 15) 8 (2 ^ 12) (2 ^ 6) 8 8 12 (2 ^ 14) 2304 rfl
      (Nat.prime_two.isPrimePow.pow (by decide)) (by decide) (by decide) (by decide) (by decide)
  -- Adding the key to a uniform pad leaves it uniform.
  have : Fact (2 ^ 6 ≤ 2 ^ 15) := ⟨by decide⟩
  let key := M.map fun x => (16 * x.val : ZMod (2 ^ 6))
  refine (uniform.trans' (.of_eq (c := 128) (fun x => .pure (x.1, x.2.1, x.2.2.1, x.2.2.2 + key)) (by program; cost) rfl
    (law_bijective (Function.bijective_id.prodMap (Function.bijective_id.prodMap
      (Function.bijective_id.prodMap (Equiv.addRight key).bijective)))))).mono_of_nonneg (by decide) fun ε nonneg => ?_
  rw [show roundingError 8 (2 ^ 12) (2 ^ 14) = Agreement.ξ from rfl, Agreement.nonUnit_interval, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg nonneg (by positivity))

/-- The chance that more than 34 of 4096 samples fall in a corner. -/
theorem pr_many_corners : (binomial 4096 (1 / 4096)).pr (34 < ·) ≤ 3 / 4 * 2⁻¹ ^ 134 := by
  rw [Law.pr_congr _ (F := fun j => ¬ j ∈ Finset.range 35) (by simp; omega), Law.pr_not, Law.pr_mem]
  simp only [mass_binomial (p := 1 / 4096) (by norm_num) (by norm_num), Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.factorial]

theorem few_more_unknowns_numerical : FewMoreUnknowns.Numerical := by
  intro o
  refine (few_more_unknowns 1024 4096 (2 ^ 22) (2 ^ 14) (2 ^ 8) 34 2 o _ rfl (by decide) (by decide) (narrow_binomial 2)
    (by decide)).1.mono (by decide) fun ε => ?_
  beta_reduce
  rw [ν_two_pow, add_assoc, show 2 * (2 : ℕ) / (2 ^ 14 : ℕ) = (1 / 4096 : ℝ) by norm_num]
  exact add_le_add le_rfl ((add_le_add pr_many_corners le_rfl).trans (by norm_num))

theorem same_dimension_rounding_numerical : SameDimensionRounding.Numerical := by
  intro o
  have likely : 1 / (8 / 3) ≤ (modulo (2 ^ 22) (centeredBinomial 2)).mass 0 := by
    refine le_trans ?_
      (mass_le_mass_map (binomial 4 (1 / 2)) (fun heads => ((heads - (2 : ℕ) : ℤ) : ZMod (2 ^ 22))) (a := 2) (by simp))
    rw [mass_binomial (by norm_num) (by norm_num)]
    norm_num [Nat.choose]
  refine ((same_dimension_rounding 1024 4096 (2 ^ 22) (2 ^ 8) 2 o _ (by decide) (by decide) (narrow_binomial 2)
    (medianZero_binomial 2) (by decide)).1 (8 / 3) (by norm_num) ⟨0, likely⟩).mono_of_nonneg (by decide)
    fun ε nonneg => ?_
  beta_reduce
  rw [ν_two_pow]
  have root : √(8 * (8 / 3) ^ 3 * (ε + 2 * 2⁻¹ ^ (1024 - 1))) ≤ 25 / 2 * √ε + 2⁻¹ ^ 502 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by norm_num; linarith [Real.sq_sqrt nonneg, Real.sqrt_nonneg ε]⟩
  rw [div_le_iff₀ (by norm_num)]
  linarith

end OneUnknown
