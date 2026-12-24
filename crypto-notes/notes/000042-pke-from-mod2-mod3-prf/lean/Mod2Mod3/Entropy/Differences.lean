import Shared.Probability.Entropy.Binary

/-! # Finite differences of the entropy function

The gap in entropy is a J-th finite difference of the binary entropy function, and here we show that it is not too small. By the
mean value theorem it is a multiple of the J-th derivative at some point, and every derivative of even order is negative. -/

noncomputable section
namespace Mod2Mod3
open Real Set
open scoped fwdDiff Nat

/-- **The mean value theorem for finite differences.** Here `f k` is the k-th derivative of `f 0`. The derivatives need not exist
at the two ends of the interval. -/
theorem exists_fwdDiff_iter_eq {f : ℕ → ℝ → ℝ} {δ : ℝ} {n : ℕ} (δ_pos : 0 < δ) (n_pos : 1 ≤ n)
    (continuous : ContinuousOn (f 0) (Icc 0 (n * δ))) (derivative : ∀ k, ∀ x ∈ Ioo 0 (n * δ), HasDerivAt (f k) (f (k + 1) x) x) :
    ∃ ξ ∈ Ioo 0 (n * δ), (Δ_[δ])^[n] (f 0) 0 = δ ^ n * f n ξ := by
  induction n, n_pos using Nat.le_induction generalizing f with
  | base =>
    rw [Nat.cast_one, one_mul] at continuous derivative ⊢
    obtain ⟨ξ, inside, slope⟩ := exists_hasDerivAt_eq_slope (f 0) (f 1) δ_pos continuous (derivative 0)
    exact ⟨ξ, inside, by simp [fwdDiff, slope, mul_div_cancel₀ _ δ_pos.ne']⟩
  | succ n _ ih =>
    rw [Nat.cast_succ, add_one_mul] at continuous derivative ⊢
    -- Apply the theorem to the first difference, and then take one more derivative between x and x + δ.
    obtain ⟨x, inside, value⟩ := ih (f := fun k => Δ_[δ] (f k))
      ((continuous.comp (f := (· + δ)) (by fun_prop) fun _ => by grind).sub (continuous.mono fun _ => by grind))
      fun k x _ => ((derivative k (x + δ) (by grind)).comp_add_const x δ).sub (derivative k x (by grind))
    obtain ⟨ξ, between, slope⟩ := exists_hasDerivAt_eq_slope (f n) (f (n + 1)) (lt_add_of_pos_right x δ_pos)
      (HasDerivAt.continuousOn fun y _ => derivative n y (by grind)) fun y _ => derivative n y (by grind)
    refine ⟨ξ, by grind, ?_⟩
    rw [Function.iterate_succ_apply, value, slope, fwdDiff, add_sub_cancel_left]
    field

/-- The binary entropy function in nats, and its derivatives. -/
def entropyDeriv : ℕ → ℝ → ℝ
  | 0 => binEntropy
  | 1 => fun p => log (1 - p) - log p
  | k + 2 => fun p => -k ! * ((-1) ^ k * p⁻¹ ^ (k + 1) + (1 - p)⁻¹ ^ (k + 1))

theorem hasDerivAt_entropyDeriv (k : ℕ) {p : ℝ} (inside : p ∈ Ioo 0 1) :
    HasDerivAt (entropyDeriv k) (entropyDeriv (k + 1) p) p := by
  have left : p ≠ 0 := inside.1.ne'
  have right : 1 - p ≠ 0 := (sub_pos.2 inside.2).ne'
  have self := hasDerivAt_id' p
  match k with
  | 0 => exact hasDerivAt_binEntropy left inside.2.ne
  | 1 =>
    refine (((self.const_sub 1).log right).sub (self.log left)).congr_deriv ?_
    simp only [entropyDeriv, Nat.factorial_zero]
    ring
  | k + 2 =>
    refine (((((self.fun_inv left).fun_pow (k + 1)).const_mul _).add
      (((self.const_sub 1).fun_inv right).fun_pow (k + 1))).const_mul _).congr_deriv ?_
    simp only [entropyDeriv, Nat.factorial_succ, div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

/-- The derivatives of even order are negative. -/
theorem entropyDeriv_le {k : ℕ} (even : Even k) {p : ℝ} (inside : p ∈ Ioo 0 1) : entropyDeriv (k + 2) p ≤ -k ! * 2 := by
  have left : 1 ≤ p⁻¹ ^ (k + 1) := one_le_pow₀ ((one_le_inv₀ inside.1).2 inside.2.le)
  have right : 1 ≤ (1 - p)⁻¹ ^ (k + 1) := one_le_pow₀ ((one_le_inv₀ (sub_pos.2 inside.2)).2 (by linarith [inside.1]))
  refine mul_le_mul_of_nonpos_left ?_ (by simp)
  rw [even.neg_one_pow]
  linarith

/-- This follows from J! ≥ (J/3)^J. -/
theorem pow_self_le_factorial (k : ℕ) : ((k + 2 : ℕ) : ℝ) ^ (k + 2) ≤ 6 ^ (k + 2) * (k ! * 2) := by
  have factorial : (k + 2)! ≤ 2 ^ (k + 2) * (k ! * 2) := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial, mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)
  generalize k + 2 = J at *
  calc (J : ℝ) ^ J ≤ exp J * J ! := (div_le_iff₀ (by positivity)).1 (pow_div_factorial_le_exp _ J.cast_nonneg J)
    _ ≤ 3 ^ J * (2 ^ J * (k ! * 2)) := by
      rw [← exp_one_pow]
      gcongr
      exacts [exp_one_lt_three.le, mod_cast factorial]
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- For even J, the J-th difference of the binary entropy function with step 1/J is at most -6^-J. -/
theorem fwdDiff_binaryEntropy_le {J : ℕ} (even : Even J) (pos : 0 < J) :
    (Δ_[1])^[J] (fun i : ℕ => binaryEntropy (i / J)) 0 ≤ -(1 / 6 ^ J) := by
  have in_nats : (Δ_[1])^[J] (fun i : ℕ => binaryEntropy (i / J)) 0 = (Δ_[(J : ℝ)⁻¹])^[J] (entropyDeriv 0) 0 / log 2 := by
    simp [fwdDiff_iter_eq_sum_shift, entropyDeriv, binaryEntropy_eq_binEntropy_div, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have length : (J : ℝ) * (J : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨ξ, inside, value⟩ := exists_fwdDiff_iter_eq (f := entropyDeriv) (δ := (J : ℝ)⁻¹) (by positivity) pos
    binEntropy_continuous.continuousOn fun k p inside => hasDerivAt_entropyDeriv k (length ▸ inside)
  rw [in_nats, value, div_le_iff₀ (log_pos one_lt_two)]
  obtain ⟨k, rfl, k_even⟩ : ∃ k, J = k + 2 ∧ Even k := ⟨J - 2, by grind⟩
  calc _ ≤ -(1 / 6 ^ (k + 2) : ℝ) := by
        rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_neg, mul_one_div]
        linarith [entropyDeriv_le k_even (length ▸ inside), (div_le_iff₀' (by positivity)).2 (pow_self_le_factorial k)]
    _ ≤ _ := le_mul_of_le_one_right (by simp) (by linarith [log_two_lt_d9])

end Mod2Mod3
