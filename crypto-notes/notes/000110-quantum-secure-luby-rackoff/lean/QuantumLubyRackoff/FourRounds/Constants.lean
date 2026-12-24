import QuantumLubyRackoff.Method.Sums

/-! # The constants of Theorem 1.3 -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Finset

/-- The error ν_t of one query, in Lemma 12.5, with 2t(t + 1)² in place of the paper's 2t³ + 2t. -/
def queryError (N t : ℕ) : ℝ := √((2 * √(t / N) + √(2 * t * (t + 1) ^ 2 / N)) ^ 2 + 16 * t / N)

/-- The bound κ_t on the shift-invariant component, in Lemma 12.2. -/
def shiftError (N t : ℕ) : ℝ := √((4 * t ^ 2 + 32 / 9 * t ^ 3) / N)

theorem totalError_two_sqrt_sq_le (q : ℕ) : totalError (fun t => 2 * √t) q ^ 2 ≤ 64 / 9 * q ^ 3 := by
  have double : totalError (fun t => 2 * √t) q = 2 * totalError (fun t => √t) q := by simp only [totalError, mul_sum, mul_add]
  calc _ ≤ (8 / 3 * √(q ^ 3)) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (double.trans_le (by linarith [totalError_sqrt_le q])) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

theorem queryError_add_shiftError_le (N t : ℕ) : queryError N t + shiftError N t ≤ (3.301 * √t ^ 3 + 6.34 * √t) / √N := by
  have square : √(t / N) ^ 2 = t / N := Real.sq_sqrt (by positivity)
  have root {x c : ℝ} (nonneg : 0 ≤ c) (slack : ℝ) (pos : 0 ≤ slack) (h : x + slack * (t / N) = c ^ 2 * (t / N)) :
      √x ≤ c * √(t / N) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, square, ← h]
    exact le_add_of_nonneg_right (by positivity)
  have generic : √(2 * t * (t + 1) ^ 2 / N) ≤ 1.415 * (t + 1) * √(t / N) :=
    root (by positivity) (0.002225 * (t + 1) ^ 2) (by positivity) (by ring)
  have query : queryError N t ≤ (1.415 * t + 5.27) * √(t / N) :=
    calc _ ≤ √((2 * √(t / N) + 1.415 * (t + 1) * √(t / N)) ^ 2 + 16 * t / N) := by unfold queryError; gcongr
      _ ≤ _ := root (by positivity) (5.24965 * t + 0.110675) (by positivity)
        (by linear_combination (1.415 * (t : ℝ) + 3.415) ^ 2 * square)
  have shift : shiftError N t ≤ (1.886 * t + 1.07) * √(t / N) :=
    root (by positivity) (0.012964 / 9 * t ^ 2 + 0.03604 * t + 1.1449) (by positivity) (by ring)
  refine (add_le_add query shift).trans_eq ?_
  rw [Real.sqrt_div t.cast_nonneg, pow_succ, Real.sq_sqrt t.cast_nonneg]
  ring

/-- The errors of `q` queries add up to half the bound of the theorem. -/
theorem totalError_le (N q : ℕ) :
    2 * totalError (fun t => queryError N t + shiftError N t) q ≤ (5.3 * √(q ^ 5) + 19.4 * √(q ^ 3)) / √N := by
  have lower : √q ≤ √q ^ 3 := Real.sqrt_pow q.cast_nonneg 3 ▸ Real.sqrt_le_sqrt (mod_cast Nat.le_self_pow (by simp) q)
  -- The trapezoidal rule for t^(3/2), and (10.1).
  have total := totalError_le_of_step (fun a => 3.301 * a ^ 3 + 6.34 * a)
    (fun a => 3.301 * (4 / 5 * a ^ 5 + a / 4) + 6.34 * (4 / 3 * a ^ 3)) (by simp) (fun a b le next => by
      have cube : a ^ 3 + b ^ 3 ≤ 4 / 5 * (b ^ 5 - a ^ 5) + (b - a) / 4 := by
        linear_combination 1 / 20 * pow_nonneg (sub_nonneg.2 le) 5 +
          ((b - a) * (b ^ 2 - a ^ 2 + 1) / 4 - a ^ 3 - b ^ 3) * next
      linear_combination 3.301 * cube + 6.34 / 3 * pow_nonneg (sub_nonneg.2 le) 3 - 6.34 * (a + b) * next) q
  calc _ ≤ 2 * (totalError (fun t => 3.301 * √t ^ 3 + 6.34 * √t) q / √N) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        rw [totalError, totalError, sum_div]
        exact sum_le_sum fun t _ =>
          (add_le_add (queryError_add_shiftError_le N t) (queryError_add_shiftError_le N _)).trans_eq (add_div _ _ _).symm
    _ ≤ _ := by
        rw [← mul_div_assoc, Real.sqrt_pow q.cast_nonneg, Real.sqrt_pow q.cast_nonneg]
        exact div_le_div_of_nonneg_right
          (by linarith [pow_nonneg (Real.sqrt_nonneg q) 5, Real.sqrt_nonneg q]) (Real.sqrt_nonneg _)

/-- Unless the bound is trivial, the step from a random function to a random permutation raises 19.4 to at most 20. -/
theorem add_switching_le {N : ℝ} (pos : 0 < N) (q : ℕ) (small : (5.3 * √(q ^ 5) + 20 * √(q ^ 3)) / √N ≤ 1) :
    (5.3 * √(q ^ 5) + 19.4 * √(q ^ 3)) / √N + 20 * q ^ 3 / (N * N) ≤ (5.3 * √(q ^ 5) + 20 * √(q ^ 3)) / √N := by
  rcases q.eq_zero_or_pos with rfl | some
  · simp
  have one : 1 ≤ √((q : ℝ) ^ 3) := Real.le_sqrt_of_sq_le (mod_cast Nat.one_le_pow 3 q some)
  have root := Real.sqrt_pos.2 pos
  have few : 20 * √((q : ℝ) ^ 3) ≤ √N := by linarith [(div_le_one root).1 small, Real.sqrt_nonneg ((q : ℝ) ^ 5)]
  have large : 2 ≤ N := by nlinarith [Real.sq_sqrt pos.le]
  have switching : 20 * q ^ 3 / (N * N) ≤ 0.6 * √(q ^ 3) / √N := by
    rw [div_le_div_iff₀ (by positivity) root]
    calc 20 * q ^ 3 * √N = √(q ^ 3) * (20 * √(q ^ 3) * √N) := by
          linear_combination -20 * √N * Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ) ^ 3)
      _ ≤ √(q ^ 3) * (0.6 * (N * N)) := mul_le_mul_of_nonneg_left (by nlinarith [Real.sq_sqrt pos.le]) (Real.sqrt_nonneg _)
      _ = _ := by ring
  linear_combination switching

end QuantumLubyRackoff.Four
