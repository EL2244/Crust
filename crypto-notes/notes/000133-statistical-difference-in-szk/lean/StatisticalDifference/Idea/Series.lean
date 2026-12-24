import Shared.Probability.Entropy.BinaryCalculus

/-!
# The entropy that a biased bit lacks

A bit of bias `x` has entropy `1 - φ x`. All that the paper uses about `φ` is its power series (2.2), in which every even power
from the second on occurs with a positive coefficient.
-/

noncomputable section
namespace StatisticalDifference
open Finset Real

/-- The entropy that is missing from a bit of bias `x`. -/
def φ (x : ℝ) : ℝ := 1 - binaryEntropy ((1 + x) / 2)

/-- The coefficient `c_k` of `x ^ (2 * k)` in `φ`. For `k = 0` the formula gives 0, as it should. -/
def φCoeff (k : ℕ) : ℝ := 1 / (2 * k * (2 * k - 1) * log 2)

variable {x : ℝ}

@[simp] theorem φ_zero : φ 0 = 0 := by rw [φ, add_zero, binaryEntropy_half, sub_self]

@[simp] theorem φ_one : φ 1 = 1 := by rw [φ, add_self_div_two, binaryEntropy_one, sub_zero]

@[simp] theorem φ_neg (x : ℝ) : φ (-x) = φ x := by
  rw [φ, φ, ← binaryEntropy_one_sub, show 1 - (1 + -x) / 2 = (1 + x) / 2 by ring]

theorem φ_abs (x : ℝ) : φ |x| = φ x := by rcases abs_choice x with h | h <;> simp [h]

theorem φ_nonneg (h : |x| ≤ 1) : 0 ≤ φ x :=
  sub_nonneg.2 (binaryEntropy_le_one (by linarith [(abs_le.1 h).1]) (by linarith [(abs_le.1 h).2]))

theorem φ_le_one (h : |x| ≤ 1) : φ x ≤ 1 :=
  sub_le_self _ (binaryEntropy_nonneg (by linarith [(abs_le.1 h).1]) (by linarith [(abs_le.1 h).2]))

theorem abs_φ_le_one (h : |x| ≤ 1) : |φ x| ≤ 1 := (abs_of_nonneg (φ_nonneg h)).trans_le (φ_le_one h)

@[simp] theorem φCoeff_zero : φCoeff 0 = 0 := by simp [φCoeff]

theorem φCoeff_succ (k : ℕ) : φCoeff (k + 1) = 1 / ((2 * k + 2) * (2 * k + 1) * log 2) := by
  rw [φCoeff]
  congr 1
  push_cast
  ring

theorem φCoeff_pos {k : ℕ} (h : k ≠ 0) : 0 < φCoeff k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [φCoeff_succ]
  positivity

theorem φCoeff_nonneg : ∀ k, 0 ≤ φCoeff k
  | 0 => φCoeff_zero.ge
  | k + 1 => (φCoeff_pos k.succ_ne_zero).le

theorem φCoeff_mul_pow_nonneg (x : ℝ) (k : ℕ) : 0 ≤ φCoeff k * x ^ (2 * k) :=
  mul_nonneg (φCoeff_nonneg k) ((even_two_mul k).pow_nonneg x)

@[fun_prop] theorem continuous_φ : Continuous φ := by unfold φ; fun_prop

/-- Here `negMulLog u` is `-u ln u`. -/
theorem φ_eq (x : ℝ) : φ x = -(negMulLog (1 + x) + negMulLog (1 - x)) / (2 * log 2) := by
  rw [φ, binaryEntropy_eq_binEntropy_div, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - (1 + x) / 2 = (1 - x) * 2⁻¹ by ring, div_eq_mul_inv (1 + x), negMulLog_mul, negMulLog_mul,
    show negMulLog 2⁻¹ = 2⁻¹ * log 2 by simp [negMulLog]]
  field

/-! ## The series -/

/-- Inside the interval, the series comes from that of the logarithm. -/
private theorem hasSum_φ_of_lt (h : |x| < 1) : HasSum (fun k => φCoeff k * x ^ (2 * k)) (φ x) := by
  obtain ⟨low, high⟩ := abs_lt.1 h
  have logs : φ x = (x * (log (1 + x) - log (1 - x)) - -log (1 - x ^ 2)) / (2 * log 2) := by
    rw [φ_eq, negMulLog, negMulLog, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, log_mul (by linarith) (by linarith)]
    ring
  rw [← hasSum_nat_add_iff' 1, sum_range_one, φCoeff_zero, zero_mul, sub_zero, logs]
  refine ((((hasSum_log_sub_log_of_abs_lt_one h).mul_left x).sub
    (hasSum_pow_div_log_of_abs_lt_one (x := x ^ 2) (by simpa using h))).div_const _).congr_fun fun k => ?_
  rw [φCoeff_succ]
  field

private theorem summable_φCoeff : Summable φCoeff := by
  refine (summable_nat_add_iff 1).1 <| .of_nonneg_of_le (fun _ => φCoeff_nonneg _) (fun k => ?_)
    ((summable_nat_add_iff 1).2 ((summable_one_div_nat_pow.2 one_lt_two).div_const (log 2)))
  rw [φCoeff_succ, div_div, Nat.cast_succ, sq]
  gcongr <;> linarith [k.cast_nonneg (α := ℝ)]

/-- The series (2.2). Both sides are continuous, so it holds at the ends of the interval too. -/
theorem hasSum_φ (h : |x| ≤ 1) : HasSum (fun k => φCoeff k * x ^ (2 * k)) (φ x) := by
  have dominated (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) : ‖φCoeff k * x ^ (2 * k)‖ ≤ φCoeff k := by
    rw [norm_mul, norm_pow, norm_of_nonneg (φCoeff_nonneg k)]
    exact mul_le_of_le_one_right (φCoeff_nonneg k) (pow_le_one₀ (norm_nonneg x) (abs_le.2 hx))
  have inside : Set.EqOn (fun x => ∑' k, φCoeff k * x ^ (2 * k)) φ (Set.Ioo (-1) 1) := fun x hx =>
    (hasSum_φ_of_lt (abs_lt.2 hx)).tsum_eq
  exact (summable_φCoeff.of_norm_bounded (dominated · x (abs_le.1 h))).hasSum_iff.2 <|
    inside.of_subset_closure (continuousOn_tsum (by fun_prop) summable_φCoeff dominated) (by fun_prop) Set.Ioo_subset_Icc_self
      (closure_Ioo (by norm_num)).ge (abs_le.1 h)

/-- The coefficients add up to 1. -/
theorem hasSum_φCoeff : HasSum φCoeff 1 := by simpa using hasSum_φ abs_one.le

/-- The tail of the series is at most its first power, times the sum of its coefficients. -/
theorem φ_sub_sum_le (h : |x| ≤ 1) (K : ℕ) :
    φ x - ∑ k ∈ range K, φCoeff k * x ^ (2 * k) ≤ (1 - ∑ k ∈ range K, φCoeff k) * x ^ (2 * K) := by
  refine hasSum_le (fun k => mul_le_mul_of_nonneg_left ?_ (φCoeff_nonneg _)) ((hasSum_nat_add_iff' K).2 (hasSum_φ h))
    (((hasSum_nat_add_iff' K).2 hasSum_φCoeff).mul_right _)
  rw [pow_mul, pow_mul]
  exact pow_le_pow_of_le_one (sq_nonneg x) ((sq_le_one_iff_abs_le_one x).2 h) (Nat.le_add_left ..)

theorem sum_le_φ (h : |x| ≤ 1) (K : ℕ) : ∑ k ∈ range K, φCoeff k * x ^ (2 * k) ≤ φ x :=
  sum_le_hasSum _ (fun k _ => φCoeff_mul_pow_nonneg x k) (hasSum_φ h)

theorem abs_φ_sub_sum_le (h : |x| ≤ 1) (K : ℕ) : |φ x - ∑ k ∈ range K, φCoeff k * x ^ (2 * k)| ≤ x ^ (2 * K) := by
  rw [abs_of_nonneg (sub_nonneg.2 (sum_le_φ h K))]
  exact (φ_sub_sum_le h K).trans
    (mul_le_of_le_one_left ((even_two_mul K).pow_nonneg x) (sub_le_self _ (sum_nonneg fun k _ => φCoeff_nonneg k)))

end StatisticalDifference
