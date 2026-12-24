import ConstantNoise.Background.Parameters
import ConstantNoise.Failure.Inversion
import ConstantNoise.Failure.Rounding
import ConstantNoise.Failure.RowTransform
import Shared.Probability.Concentration.SubGaussian

/-!
# The distribution of a score

The score of the true symbol is the sum of the signs of the error pattern, whose rows are independent. The score of a
wrong symbol is a sum of uniform signs. Both are bounded, value by value, by a Gaussian curve.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Real Parameters
variable {ι : Type} [Fintype ι] {ν : Law (Str 64)} {α : ℝ}

/-- The sum of the signs (-1)^(e i). -/
def signSum (e : ι → F2) : ℤ := ∑ i, if e i = 0 then 1 else -1

theorem exp_signSum (e : ι → F2) (ζ : ℂ) : Complex.exp (-(ζ * signSum e)) = ∏ i, bitTransform (bitSign (e i)) ζ := by
  rw [signSum, Int.cast_sum, mul_sum, ← sum_neg_distrib, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rcases Complexity.F2.eq_zero_or_one (e i) with h | h
  · rw [h, ite_eq_left rfl]; simp [bitTransform, Complex.cosh_sub_sinh]
  · rw [h, ite_eq_right (by decide)]; simp [bitTransform, Complex.cosh_add_sinh]

theorem cex_prod_bitTransform (μ : Law F2) (b : ι → F2 → ℝ) (ζ : ℂ) :
    ((μ.iid ι).cex fun e => ∏ i, bitTransform (b i (e i)) ζ) = ∏ i, bitTransform (μ.ex (b i)) ζ := by
  rw [Law.cex_pi_prod (fun _ => μ) fun i e => bitTransform (b i e) ζ]
  simp only [bitTransform, Law.cex_sub, Law.cex_const, Law.cex_mul_const, Law.cex_ofReal]

theorem signSum_parity (e : ι → F2) : 2 ∣ signSum e + Fintype.card ι := by
  rw [signSum, ← card_univ, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
  exact dvd_sum fun i _ => by split_ifs <;> decide

/-- One bit for each position of a block. -/
abbrev Pattern : Type := Fin P × Fin 64 → F2

theorem card_positions : Fintype.card (Fin P × Fin 64) = 221184 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, P_eq]

theorem signSum_even (e : Pattern) : 2 ∣ signSum e := by
  have := signSum_parity e
  rw [card_positions] at this
  omega

/-! ## The true symbol -/

/-- A word drawn from `ν`, plus fresh noise. -/
def noisyRow (ν : Law (Str 64)) : Law (Str 64) := ν.bind fun z => (bernoulliBits (Fin 64) (1 / 16)).map fun e => e + z

/-- The error pattern of a block has P independent rows. -/
def errorPattern (ν : Law (Str 64)) : Law Pattern := ((noisyRow ν).iid (Fin P)).map fun e p => e p.1 p.2

theorem transform_errorPattern (ζ : ℂ) : transform (errorPattern ν) signSum ζ = rowTransform ν ζ ^ P := by
  simp only [transform, exp_signSum, errorPattern, Law.cex_map, Fintype.prod_prod_type]
  rw [Law.cex_pi_prod (fun _ => noisyRow ν) fun _ e => ∏ r, bitTransform (bitSign (e r)) ζ, prod_const, card_univ,
    Fintype.card_fin, noisyRow, Law.cex_bind, rowTransform]
  refine congrArg (· ^ P) (ν.cex_congr fun z => ?_)
  rw [Law.cex_map]
  refine (cex_prod_bitTransform _ (fun r e => bitSign (e + z r)) ζ).trans (prod_congr rfl fun r _ => ?_)
  rw [ex_bernoulliBit (by norm_num) (by norm_num), bitSign_add, bitSign_add, bitSign_one, bitSign_zero]
  exact congrArg (bitTransform · ζ) (by ring)

/-- A bound on the logarithm of the mean of exp(-α · true score). -/
def exponent (ν : Law (Str 64)) (α : ℝ) : ℝ :=
  3456 * (-(signal ν * α) - (signal ν * α) ^ 2 / 2 + (32.03 + 1.042 * correlation ν) * α ^ 2)

theorem Mild.norm_transform_le (h : Mild ν) (α0 : 0 ≤ α) (α1 : α ≤ 0.02) {θ v : ℝ} (small : v ≤ 0.000158)
    (hv : v ≤ sin θ ^ 2) : ‖transform (errorPattern ν) signSum ⟨α, θ⟩‖ ≤ exp (exponent ν α) * exp (-(98150.4 * v)) := by
  have lt : signal ν * α < 1 := by nlinarith [h.signal_le]
  have lead := (log_le_iff_le_exp (sub_pos.2 lt)).1 (log_one_sub_le_neg_sub_sq_div_two (mul_nonneg h.signal_nonneg α0) lt)
  have row := (h.decay (abs_le.2 ⟨by linarith, α1⟩) small hv).trans (mul_le_mul_of_nonneg_right lead (exp_pos _).le)
  rw [transform_errorPattern, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) row _).trans ?_
  rw [← exp_add, ← exp_add, ← exp_nat_mul, P_eq, exponent, exp_le_exp]
  push_cast
  linarith

/-- Chernoff's bound for a low true score. -/
theorem Mild.pr_le (h : Mild ν) (α0 : 0 ≤ α) (α1 : α ≤ 0.02) (s : ℤ) :
    ((errorPattern ν).pr fun e => signSum e ≤ s) ≤ exp (α * s + exponent ν α) := by
  have mean := (ex_exp_le_norm_transform _ _ α).trans (h.norm_transform_le α0 α1 (v := 0) (by norm_num) (sq_nonneg _))
  rw [mul_zero, neg_zero, exp_zero, mul_one] at mean
  refine ((Law.pr_mono _ fun e he => Int.cast_le.2 he).trans (Law.pr_le_le_of_ex_exp_le (by linarith) mean s)).trans ?_
  exact exp_le_exp.2 (by linarith)

/-- One value of the true score has at most 0.00181 times that probability. -/
theorem Mild.pr_eq (h : Mild ν) (α0 : 0 ≤ α) (α1 : α ≤ 0.02) {s : ℤ} (even : 2 ∣ s) :
    ((errorPattern ν).pr fun e => signSum e = s) ≤ 0.00181 * exp (α * s + exponent ν α) := by
  rw [exp_add]
  exact (pr_eq_le_of_decay (C := 98150.4) (r := 0.38) (fun e => even.sub (signSum_even e)) (exp_pos _).le (by numerical)
    fun _ _ _ => h.norm_transform_le α0 α1).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- The true score is almost never so high that its level wraps around. -/
theorem Mild.pr_wraps (h : Mild ν) : ((errorPattern ν).pr fun e => 13654 ≤ signSum e) ≤ 1 / 2 ^ 130 := by
  have row : ‖rowTransform ν ⟨-0.02, 0⟩‖ ≤ exp 0.0376 * exp 0.0135 :=
    (h.decay (v := 0) (by norm_num [abs_le]) (by norm_num) (sq_nonneg _)).trans
      (mul_le_mul (by linarith [h.signal_le, add_one_le_exp 0.0376]) (exp_le_exp.2 (by linarith [h.correlation_le]))
        (exp_pos _).le (exp_pos _).le)
  have mean := ex_exp_le_norm_transform (errorPattern ν) signSum (-0.02)
  rw [transform_errorPattern, norm_pow] at mean
  replace mean := mean.trans (pow_le_pow_left₀ (norm_nonneg _) row _)
  rw [← exp_add, ← exp_nat_mul] at mean
  exact ((Law.pr_mono _ fun e he => Int.cast_le.2 he).trans (Law.pr_ge_le_of_ex_exp_le (by norm_num) mean (13654 : ℤ))).trans
    (exp_le_inv_two_pow (by rw [P_eq]; norm_num))

/-! ## A wrong symbol -/

theorem norm_transform_unif_le (hα : α ^ 2 ≤ 0.0009) {θ v : ℝ} (hv : v ≤ sin θ ^ 2) :
    ‖transform (unif Pattern) signSum ⟨α, θ⟩‖ ≤ exp (110592 * α ^ 2) * exp (-(110481 * v)) := by
  simp only [transform, exp_signSum]
  rw [unif_fun, cex_prod_bitTransform _ fun _ => bitSign, ex_unif_F2, bitSign_zero, bitSign_one, prod_const, norm_pow,
    show bitTransform ((1 + -1) / 2) ⟨α, θ⟩ = Complex.cosh ⟨α, θ⟩ by simp [bitTransform]]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_cosh_le hα θ) _).trans ?_
  rw [← exp_add, ← exp_nat_mul, card_univ, card_positions, exp_le_exp]
  push_cast
  linarith [sq_nonneg (sin θ)]

/-- A binomial probability is below the Gaussian curve. -/
theorem pr_wrong_eq {h : ℕ} (small : h ≤ 3000) :
    ((unif Pattern).pr fun y => signSum y = 2 * h) ≤ 0.0017 * exp (-((h : ℝ) ^ 2 / 110592)) := by
  have square : (h : ℝ) ^ 2 ≤ 3000 ^ 2 := pow_le_pow_left₀ h.cast_nonneg (by exact_mod_cast small) 2
  refine (pr_eq_le_of_decay (α := -h / 110592) (C := 110481) (r := 0.3365)
    (fun e => (dvd_mul_right 2 _).sub (signSum_even e)) (exp_pos _).le (by numerical)
    fun _ _ _ _ => norm_transform_unif_le (by linarith)).trans (mul_le_mul (by norm_num) ?_ (by positivity) (by norm_num))
  rw [← exp_add, exp_le_exp]
  push_cast
  linarith

/-- A wrong score is almost never 6000 or more away from 0. -/
theorem pr_wrong_far : ((unif Pattern).pr fun y => 6000 ≤ signSum y ∨ signSum y ≤ -6000) ≤ 1 / 2 ^ 110 := by
  have mean (α : ℝ) (hα : α ^ 2 ≤ 0.0009) : ((unif Pattern).ex fun y => exp (-α * signSum y)) ≤ exp (110592 * α ^ 2) :=
    ((ex_exp_le_norm_transform _ _ α).trans (norm_transform_unif_le hα (sq_nonneg _))).trans_eq (by simp)
  have high : ((unif Pattern).pr fun y => 6000 ≤ signSum y) ≤ 1 / 2 ^ 111 :=
    ((Law.pr_mono _ fun e he => Int.cast_le.2 he).trans
      (Law.pr_ge_le_of_ex_exp_le (by norm_num) (mean (-0.027) (by norm_num)) (6000 : ℤ))).trans
      (exp_le_inv_two_pow (by norm_num))
  have low : ((unif Pattern).pr fun y => signSum y ≤ -6000) ≤ 1 / 2 ^ 111 :=
    ((Law.pr_mono _ fun e he => Int.cast_le.2 he).trans
      (Law.pr_le_le_of_ex_exp_le (by norm_num) (mean 0.027 (by norm_num)) (-6000 : ℤ))).trans
      (exp_le_inv_two_pow (by norm_num))
  exact (Law.pr_or_le _ _ _).trans ((add_le_add high low).trans (by norm_num))

end ConstantNoise.Failure
