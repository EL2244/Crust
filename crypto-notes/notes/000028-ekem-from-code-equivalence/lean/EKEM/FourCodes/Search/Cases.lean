import EKEM.FourCodes.Search.RatioTest
import Shared.LinearAlgebra.Estimates

/-! # A test for each of the six gaps (Section 12.3, Step 2)

A bit is 1 with probability at least `a² / 1024` in one case and at most `b² / 1024` in the other. The score is the
logarithm of the likelihood ratio of two Poisson processes with these rates. -/

noncomputable section
namespace EKEM
open Real

/-- The test is fit for a search in which the probability of a 1 is `Wrong` at the wrong guesses and `Target` at the
target. It lasts `M'` bits at a wrong guess, and the target passes with probability `pass`. -/
def RatioTest.Separates (T : RatioTest) (Wrong Target : ℝ → Prop) : Prop :=
  T.M ≤ 2 ^ 22 ∧ ∃ M' pass : ℝ, 0 ≤ M' ∧ M' + T.M / 12629 ≤ 32.7 * 1024 * pass ∧
    (∀ ν : Law Bool, Wrong (ν.mass true) → T.Lasts ν M' ∧ T.Gives ν true (exp (-31))) ∧
    ∀ ν : Law Bool, Target (ν.mass true) → T.Gives ν false (1 - pass)

namespace Search

theorem pow_le_exp {x : ℝ} (h : -256 ≤ x) : (1 + x / 256) ^ 256 ≤ exp x := by
  simpa [neg_div] using one_sub_div_pow_le_exp_neg (n := 256) (t := -x) (by push_cast; linarith)

/-- The conditions on a test whose score falls by `D` on average at a wrong guess, and by at most `o` at a time. -/
def Affordable (A D o : ℝ) (M : ℕ) : Prop :=
  0 < A ∧ 0 < M ∧ M ≤ 2 ^ 22 ∧ 0 < D ∧ 0 ≤ o ∧ (31 + A + o) / D ≤ M ∧
    (A + o) / D + M / 12629 ≤ 32.7 * 1024 * (1 - ((1 + A / 256) ^ 256)⁻¹ - ((1 + 15 / 2 / 256) ^ 256)⁻¹)

theorem exists_test {A D o : ℝ} {M : ℕ} (h : Affordable A D o M) (ξ : Bool → ℝ) (fall : ∀ b, -o ≤ ξ b)
    {Wrong Target : ℝ → Prop}
    (wrong : ∀ ν : Law Bool, Wrong (ν.mass true) → ν.ex ξ ≤ -D ∧ (ν.ex fun b => exp (ξ b)) ≤ 1)
    (target : ∀ ν : Law Bool, Target (ν.mass true) →
      (ν.ex fun b => exp (-ξ b)) ≤ 1 ∧ (ν.ex fun b => exp (-ξ b / 2)) ≤ exp (-(23 / M))) :
    ∃ T : RatioTest, T.Separates Wrong Target := by
  obtain ⟨hA, hM, short, hD, ho, long, cost⟩ := h
  let T : RatioTest := ⟨ξ, A, M, hA, hM⟩
  have small {x : ℝ} (h : 0 < x) : exp (-x) ≤ ((1 + x / 256) ^ 256)⁻¹ :=
    (exp_neg x).trans_le (inv_anti₀ (by positivity) (pow_le_exp (by linarith)))
  refine ⟨T, short, (A + o) / D, 1 - exp (-A) - exp (-(15 / 2)), by positivity, cost.trans ?_,
    fun ν h => ⟨T.lasts_of_drift hD ho (wrong ν h).1 fall long, T.rarely_passes (wrong ν h).2⟩, fun ν h => ?_⟩
  · exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub le_rfl (small hA)) (small (by norm_num))) (by norm_num)
  · rw [sub_sub, sub_sub_cancel]
    exact T.often_passes (target ν h).1 (target ν h).2

variable {a b : ℝ} {M : ℕ} {ν : Law Bool}

/-- The evidence that one bit gives for the higher rate. -/
def evidence (a b : ℝ) (bit : Bool) : ℝ := (if bit then 2 * log (a / b) else 0) - (a ^ 2 - b ^ 2) / 1024

theorem ex_bool (ν : Law Bool) (f : Bool → ℝ) : ν.ex f = ν.mass true * f true + (1 - ν.mass true) * f false := by
  rw [Law.ex_eq_sum_mass, ← ν.sum_mass]
  simp only [Fintype.sum_bool]
  ring

theorem ex_evidence : ν.ex (evidence a b) = ν.mass true * (2 * log (a / b)) - (a ^ 2 - b ^ 2) / 1024 := by
  simp [ex_bool, evidence]
  ring

theorem ex_exp_evidence (c : ℝ) : (ν.ex fun bit => exp (c * evidence a b bit)) ≤
    exp (ν.mass true * (exp (2 * c * log (a / b)) - 1) - c * ((a ^ 2 - b ^ 2) / 1024)) := by
  rw [exp_sub (_ * _)]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_one_le_exp _) (exp_pos _).le)
  simp only [ex_bool, evidence, mul_sub c, exp_sub, ite_true, Bool.false_eq_true, ite_false, mul_zero, exp_zero,
    show c * (2 * log (a / b)) = 2 * c * log (a / b) by ring]
  ring

theorem moments_low (hb : 0 < b) (hab : b < a) (long : 23 / M ≤ (a - b) ^ 2 / 2048) (h : ν.mass true ≤ b ^ 2 / 1024) :
    (ν.ex fun bit => exp (evidence a b bit)) ≤ 1 ∧ (ν.ex fun bit => exp (evidence a b bit / 2)) ≤ exp (-(23 / M)) := by
  have ratio : 1 < a / b := (one_lt_div hb).2 hab
  have whole := ex_exp_evidence (a := a) (b := b) (ν := ν) 1
  have half := ex_exp_evidence (a := a) (b := b) (ν := ν) 2⁻¹
  rw [mul_one, two_mul, exp_add, exp_log (by linarith)] at whole
  rw [mul_inv_cancel₀ two_ne_zero, one_mul, exp_log (by linarith)] at half
  simp only [one_mul, inv_mul_eq_div] at whole half
  refine ⟨whole.trans (exp_le_one_iff.2 ?_), half.trans (exp_le_exp.2 ?_)⟩
  · have : b ^ 2 / 1024 * (a / b * (a / b) - 1) = (a ^ 2 - b ^ 2) / 1024 := by field_simp
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ a / b * (a / b) - 1 by nlinarith)]
  · have : b ^ 2 / 1024 * (a / b - 1) = b * (a - b) / 1024 := by field_simp
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ a / b - 1 by linarith)]

theorem moments_high (hb : 0 < b) (hab : b < a) (long : 23 / M ≤ (a - b) ^ 2 / 2048) (h : a ^ 2 / 1024 ≤ ν.mass true) :
    (ν.ex fun bit => exp (-evidence a b bit)) ≤ 1 ∧
      (ν.ex fun bit => exp (-evidence a b bit / 2)) ≤ exp (-(23 / M)) := by
  have ha := hb.trans hab
  have ratio : b / a < 1 := (div_lt_one ha).2 hab
  have inverse : exp (-log (a / b)) = b / a := by rw [exp_neg, exp_log (div_pos ha hb), inv_div]
  have whole := ex_exp_evidence (a := a) (b := b) (ν := ν) (-1)
  have half := ex_exp_evidence (a := a) (b := b) (ν := ν) (-2⁻¹)
  rw [show 2 * -1 * log (a / b) = -log (a / b) + -log (a / b) by ring, exp_add, inverse] at whole
  rw [show 2 * -2⁻¹ * log (a / b) = -log (a / b) by ring, inverse] at half
  simp only [neg_one_mul, show ∀ x : ℝ, -2⁻¹ * x = -x / 2 from fun x => by ring] at whole half
  refine ⟨whole.trans (exp_le_one_iff.2 ?_), half.trans (exp_le_exp.2 ?_)⟩
  · have : a ^ 2 / 1024 * (b / a * (b / a) - 1) = (b ^ 2 - a ^ 2) / 1024 := by field_simp
    linarith [mul_le_mul_of_nonpos_right h (show b / a * (b / a) - 1 ≤ 0 by nlinarith [div_pos hb ha])]
  · have : a ^ 2 / 1024 * (b / a - 1) = a * (b - a) / 1024 := by field_simp
    linarith [mul_le_mul_of_nonpos_right h (show b / a - 1 ≤ 0 by linarith)]

theorem log_le_of_le_pow {u x : ℝ} (hu : 0 < u) (hx : -256 ≤ x) (h : u ≤ (1 + x / 256) ^ 256) : log u ≤ x :=
  (log_le_iff_le_exp hu).2 (h.trans (pow_le_exp hx))

/-- The two rates are far enough apart for `M` bits, and `lo ≤ log (a / b) ≤ hi`. -/
def Apart (a b lo hi : ℝ) (M : ℕ) : Prop :=
  0 < b ∧ b < a ∧ 23 / M ≤ (a - b) ^ 2 / 2048 ∧ -256 ≤ hi ∧ a / b ≤ (1 + hi / 256) ^ 256 ∧
    -256 ≤ -lo ∧ (a / b)⁻¹ ≤ (1 + -lo / 256) ^ 256

theorem Apart.log {lo hi : ℝ} (h : Apart a b lo hi M) : 0 ≤ log (a / b) ∧ lo ≤ log (a / b) ∧ log (a / b) ≤ hi := by
  obtain ⟨hb, hab, -, h₁, h₂, h₃, h₄⟩ := h
  have pos := div_pos (hb.trans hab) hb
  exact ⟨log_nonneg ((one_lt_div hb).2 hab).le,
    neg_le_neg_iff.1 (log_inv _ ▸ log_le_of_le_pow (inv_pos.2 pos) h₃ h₄), log_le_of_le_pow pos h₁ h₂⟩

/-- A test for a target with the higher rate. -/
theorem exists_test_high (A lo hi : ℝ) (M : ℕ) (apart : Apart a b lo hi M)
    (cost : Affordable A ((a ^ 2 - b ^ 2 - 2 * hi * b ^ 2) / 1024) ((a ^ 2 - b ^ 2) / 1024) M) :
    ∃ T : RatioTest, T.Separates (· ≤ b ^ 2 / 1024) (a ^ 2 / 1024 ≤ ·) := by
  obtain ⟨nonneg, -, upper⟩ := apart.log
  obtain ⟨hb, hab, long, -⟩ := apart
  refine exists_test cost (evidence a b) (fun bit => ?_) (fun ν h => ⟨?_, (moments_low hb hab long h).1⟩)
    fun ν => moments_high hb hab long
  · unfold evidence; split_ifs <;> linarith
  · rw [ex_evidence]
    linarith [mul_le_mul h upper nonneg (by positivity)]

/-- A test for a target with the lower rate. -/
theorem exists_test_low (A lo hi : ℝ) (M : ℕ) (apart : Apart a b lo hi M)
    (cost : Affordable A ((2 * lo * a ^ 2 - (a ^ 2 - b ^ 2)) / 1024) (2 * hi) M) :
    ∃ T : RatioTest, T.Separates (a ^ 2 / 1024 ≤ ·) (· ≤ b ^ 2 / 1024) := by
  obtain ⟨nonneg, lower, upper⟩ := apart.log
  obtain ⟨hb, hab, long, -⟩ := apart
  refine exists_test cost (-evidence a b ·) (fun bit => ?_) (fun ν h => ⟨?_, (moments_high hb hab long h).1⟩)
    fun ν h => by simpa only [neg_neg] using moments_low hb hab long h
  · unfold evidence; split_ifs <;> nlinarith
  · rw [Law.ex_neg, ex_evidence]
    linarith [mul_le_mul_of_nonneg_right h nonneg, mul_le_mul_of_nonneg_left lower (sq_nonneg a)]

/-- The thresholds `c₀, …, c₆`. -/
def threshold : Fin 7 → ℝ := ![1, 0.856, 0.714, 0.519, 0.374, 0.226, 0.001]

/-- A rate above the gap number `l`, counting from 0. -/
def High (l : Fin 6) (x : ℝ) : Prop := (threshold l.castSucc - 0.003) ^ 2 / 1024 ≤ x

/-- A rate below that gap. -/
def Low (l : Fin 6) (x : ℝ) : Prop := x ≤ (threshold l.succ + 0.002) ^ 2 / 1024

/-- There is a test for each gap. At the third and the sixth, the target has the lower rate. -/
theorem six_tests (l : Fin 6) :
    ∃ T : RatioTest, if l.val % 3 = 2 then T.Separates (High l) (Low l) else T.Separates (Low l) (High l) := by
  fin_cases l
  · refine exists_test_high (a := 1 - 0.003) (b := 0.856 + 0.002) 0.125 0.1501 0.1502 2440000 ?_ ?_ <;>
      norm_num [Apart, Affordable]
  · refine exists_test_high (a := 0.856 - 0.003) (b := 0.714 + 0.002) 0.125 0.17501 0.17514 2510000 ?_ ?_ <;>
      norm_num [Apart, Affordable]
  · refine exists_test_low (a := 0.714 - 0.003) (b := 0.519 + 0.002) 1 0.31073 0.31112 1310000 ?_ ?_ <;>
      norm_num [Apart, Affordable]
  · refine exists_test_high (a := 0.519 - 0.003) (b := 0.374 + 0.002) 0.125 0.31632 0.31672 2410000 ?_ ?_ <;>
      norm_num [Apart, Affordable]
  · refine exists_test_high (a := 0.374 - 0.003) (b := 0.226 + 0.002) 0.125 0.48639 0.48732 2310000 ?_ ?_ <;>
      norm_num [Apart, Affordable]
  · refine exists_test_low (a := 0.226 - 0.003) (b := 0.001 + 0.002) 2.5 4.2725 4.34503 980000 ?_ ?_ <;>
      norm_num [Apart, Affordable]

end Search

end EKEM
