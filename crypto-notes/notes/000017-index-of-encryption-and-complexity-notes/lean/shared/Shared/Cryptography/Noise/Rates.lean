import Shared.Probability.Basic
import Shared.Complexity.Math.F2

/-! # Changing the rate of Bernoulli noise -/

noncomputable section
namespace Cryptography.Noise
open Complexity

variable {p q : ℝ}

theorem bernoulliBit_clamp (p : ℝ) : bernoulliBit p = bernoulliBit (max 0 (min 1 p)) := by
  rw [bernoulliBit, bernoulliBit, ← coin_eq_clamp]

/-- The sum of two independent noisy bits. -/
private theorem bernoulliBit_add (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    ((bernoulliBit q).bind fun d => (bernoulliBit p).map (· + d)) = bernoulliBit (p + q * (1 - 2 * p)) :=
  Law.ext' fun φ => by
    rw [ex_bernoulliBit (p := p + q * (1 - 2 * p))
      (by linarith [mul_nonneg p0 (sub_nonneg.2 q1), mul_nonneg q0 (sub_nonneg.2 p1)])
      (by linarith [mul_nonneg p0 q0, mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 q1)])]
    simp only [Law.ex_bind, Law.ex_map, ex_bernoulliBit p0 p1, ex_bernoulliBit q0 q1, add_zero, zero_add,
      show (1 + 1 : F2) = 0 from rfl]
    ring

/-- Independent noise can raise the rate to any value up to 1/2. -/
theorem exists_extra_noise (le : p ≤ q) (half : q ≤ 1 / 2) :
    ∃ ν : Law F2, (ν.bind fun d => (bernoulliBit p).map (· + d)) = bernoulliBit q := by
  rw [bernoulliBit_clamp p, bernoulliBit_clamp q, min_eq_right (by linarith : p ≤ 1), min_eq_right (by linarith : q ≤ 1)]
  have p0 := le_max_left 0 p
  replace half : max 0 q ≤ 1 / 2 := max_le (by norm_num) half
  replace le := max_le_max (le_refl 0) le
  generalize max 0 p = p, max 0 q = q at *
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨.pure 0, by simp⟩
  have gap : 0 < 1 - 2 * p := by linarith
  refine ⟨_, (bernoulliBit_add (q := (q - p) / (1 - 2 * p)) p0 (by linarith) (div_nonneg (by linarith) gap.le)
    ((div_le_one gap).2 (by linarith))).trans ?_⟩
  rw [div_mul_cancel₀ _ gap.ne', add_sub_cancel]

theorem close_bernoulliBit (p q : ℝ) : Close |p - q| (bernoulliBit p) (bernoulliBit q) := by
  have clamp : |max 0 (min 1 p) - max 0 (min 1 q)| ≤ |p - q| := by
    have := le_abs_self (p - q)
    have := neg_abs_le (p - q)
    rw [abs_le]
    simp only [max_def, min_def]
    constructor <;> split_ifs <;> linarith
  have ex (p : ℝ) := ex_bernoulliBit (le_max_left 0 (min 1 p)) (max_le zero_le_one (min_le_left 1 p))
  refine Close.mono (fun E => ?_) clamp
  rw [bernoulliBit_clamp p, bernoulliBit_clamp q, Law.pr, Law.pr, ex, ex]
  generalize max 0 (min 1 p) = x, max 0 (min 1 q) = y
  split_ifs <;> simp [abs_sub_comm]

theorem close_bernoulli (ι : Type) [Fintype ι] (p q : ℝ) :
    Close (Fintype.card ι * |p - q|) (bernoulliBits ι p) (bernoulliBits ι q) := (close_bernoulliBit p q).iid ι

end Cryptography.Noise
