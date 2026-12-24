import Shared.Algebra.Hamming
import Shared.Complexity.Math.F2
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.Bias
import Shared.Probability.Independence
import WorstCaseCodes.Background.Convolution

/-!
# Random bits

The bias of a random bit, how to estimate it from samples, and majority votes.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Finset

/-- The bias `Pr[0] - Pr[1]` of a random bit. -/
def bias (μ : Law F2) : ℝ := μ.ex bitSign

/-- The number of zeros minus the number of ones in `M` samples. It is close to `M * bias μ`. -/
def score (M : ℕ) (μ : Law F2) : Law ℤ := (μ.iid (Fin M)).map fun bits => (M : ℤ) - 2 * (hammingNorm bits : ℕ)

/-- The majority of independent random bits. -/
def majority {M : ℕ} (votes : Fin M → Law F2) : Law F2 :=
  (Law.pi votes).map fun bits => if M < 2 * hammingNorm bits then 1 else 0

variable {M : ℕ} (μ ν : Law F2)

/-! ## Bias -/

theorem bias_eq : bias μ = 1 - 2 * μ.pr (· = 1) := μ.ex_bitSign id

theorem abs_bias_le_one : |bias μ| ≤ 1 := μ.abs_ex_le_const fun b => (abs_bitSign b).le

theorem bias_bind {Ω : Type} (ρ : Law Ω) (f : Ω → Law F2) : bias (ρ.bind f) = ρ.ex fun a => bias (f a) := rfl

/-- Biases multiply when independent bits are added. -/
theorem bias_add : bias (μ + ν) = bias μ * bias ν := by
  simp only [bias, add_ex, bitSign_add, Law.ex_const_mul, Law.ex_mul_const]

theorem pr_add_eq_one : (μ + ν).pr (· = 1) = μ.pr (· = 1) + ν.pr (· = 1) * (1 - 2 * μ.pr (· = 1)) := by
  have product := bias_add μ ν
  simp only [bias_eq] at product
  linarith

theorem pr_nsmul_eq_one_le (t : ℕ) : (t • μ).pr (· = 1) ≤ t * μ.pr (· = 1) := by
  induction t with
  | zero => simp [zero_def, Law.pr_pure]
  | succ t ih =>
    rw [succ_nsmul, pr_add_eq_one, Nat.cast_succ]
    linarith [mul_nonneg (μ.pr_nonneg (· = 1)) ((t • μ).pr_nonneg (· = 1))]

theorem pr_bernoulliBit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (bernoulliBit p).pr (· = 1) = p :=
  (mass_bernoulliBit h0 h1 1).trans (ite_eq_left rfl)

/-! ## Estimates and votes -/

theorem sum_bitSign (bits : Fin M → F2) : ∑ t, bitSign (bits t) = M - 2 * (hammingNorm bits : ℝ) := by
  have sign (b : F2) : bitSign b = 1 - 2 * if b = 0 then 0 else 1 := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num
  simp only [sign, sum_sub_distrib, ← mul_sum, hammingNorm_eq_sum]
  simp

/-- Chebyshev's inequality for the average of `M` signs. -/
theorem pr_score_far_le (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    ((score M μ).pr fun s => x ≤ |(s : ℝ) / M - bias μ|) ≤ 1 / (M * x ^ 2) := by
  have : NeZero M := ⟨hM.ne'⟩
  have variance : μ.variance bitSign ≤ 1 := μ.ex_sub_ex_sq_le fun b => (abs_bitSign b).le
  have chebyshev := (μ.iid (Fin M)).chebyshev_pairwise_mean bitSign (Law.pi_map_apply fun _ => μ)
    (fun _ _ => (Law.mutuallyIndep_pi fun _ => μ).indep) hx
  refine le_trans ?_ (div_le_div_of_nonneg_right variance (by positivity))
  simpa [score, Law.pr_map, sum_bitSign, bias] using chebyshev

/-- The majority of many samples seldom goes against their bias. -/
theorem pr_majority_eq_one_le (hM : 0 < M) {x : ℝ} (hx : 0 < x) (biased : x ≤ bias μ) :
    (majority fun _ : Fin M => μ).pr (· = 1) ≤ 1 / (M * x ^ 2) := by
  refine le_trans (Law.pr_mono (μ.iid (Fin M)) fun bits wins => ?_) (pr_score_far_le μ hM hx)
  have many : (M : ℝ) < 2 * hammingNorm bits := by exact_mod_cast (by simpa using wins : M < 2 * hammingNorm bits)
  have negative : (M - 2 * (hammingNorm bits : ℝ)) / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) M.cast_nonneg
  refine le_abs.2 (.inr ?_)
  push_cast
  linarith

/-- If each of an odd number of votes is flipped, so is their majority. -/
theorem majority_flip (odd : Odd M) (votes : Fin M → Law F2) :
    (majority fun t => (votes t).map (· + 1)) = (majority votes).map (· + 1) := by
  simp only [majority, Law.pi_map, Law.map_map]
  refine Law.map_congr _ fun bits => ?_
  have total : (hammingNorm fun t => bits t + 1) + hammingNorm bits = M := by
    have one : ∀ b : F2, ((if b + 1 = 0 then 0 else 1) + if b = 0 then 0 else 1) = 1 := by decide
    simp only [hammingNorm_eq_sum, ← sum_add_distrib, one]
    simp
  obtain ⟨c, hc⟩ := odd
  split_ifs <;> first | rfl | omega

end WorstCaseCodes
