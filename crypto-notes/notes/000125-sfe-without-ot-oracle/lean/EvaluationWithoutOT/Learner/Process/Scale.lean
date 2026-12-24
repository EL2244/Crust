import EvaluationWithoutOT.Learner.Process.Luck

/-!
# The parameters

All parameters are powers of one number `n`, which is a little larger than the number of a party's items. This file does
the arithmetic.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs : Type} {E : Setting Addr Req Ans Obs} {m n : ℕ}

/-- `n` to the power `-k`. -/
def tiny (n k : ℕ) : ℝ := 1 / (n : ℝ) ^ k

theorem tiny_nonneg (n k : ℕ) : 0 ≤ tiny n k := by unfold tiny; positivity

variable (E n) in
structure Scale : Prop where
  items : 16 * E.N ≤ n
  large : n ^ 27 ≤ E.Y

/-- The least `n` for a given `t`. -/
def scaleFor (t : ℕ) : ℕ := 16 * ((t + 1) * (2 * t + 4))

theorem lt_scaleFor_pow (t : ℕ) : t < scaleFor t ^ 27 :=
  Nat.lt_of_lt_of_le (by rw [scaleFor, Nat.mul_add (t + 1)]; omega) (Nat.le_self_pow (by omega) _)

namespace Scale

theorem linear (h : Scale E n) : 64 * (E.t + 1) ≤ n := by
  have four : (E.t + 1) * 4 ≤ E.N := Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  have items := h.items
  omega

theorem pos (h : Scale E n) : 0 < n := by have := h.linear; omega

theorem mul_pow_le {c : ℕ} (small : c ≤ n) (k : ℕ) : c * n ^ k ≤ n ^ (k + 1) :=
  (Nat.mul_le_mul_right _ small).trans_eq (pow_succ' n k).symm

/-- A factor of at most `n` costs one power. -/
theorem mul_tiny_le (h : Scale E n) (c : ℕ) (a b : ℕ) (small : c ≤ n) (lt : b < a) : c * tiny n a ≤ tiny n b := by
  have pos := h.pos
  rw [tiny, tiny, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (mul_pow_le small b).trans (Nat.pow_le_pow_right pos lt)

theorem luck_le (h : Scale E n) (b : ℕ) (lt : b < 27) : E.luck ≤ tiny n b := by
  have pos := h.pos
  calc E.luck ≤ (2 * E.t + 6) / (n ^ 27 : ℕ) := by unfold luck; gcongr; exact h.large
    _ = (2 * E.t + 6 : ℕ) * tiny n 27 := by unfold tiny; push_cast; ring
    _ ≤ _ := h.mul_tiny_le _ 27 b (by have := h.linear; omega) lt

theorem room (h : Scale E n) (le : m ≤ n ^ 25) : E.Room m := by
  have linear := h.linear
  have items := h.items
  calc m * (E.t + 4) + 2 * E.N ≤ n ^ 25 * n + n ^ 26 :=
        Nat.add_le_add (Nat.mul_le_mul le (by omega)) (le_trans (by omega) (Nat.le_self_pow (by omega) n))
    _ = 2 * n ^ 26 := by ring
    _ ≤ E.Y := (mul_pow_le (by omega) 26).trans h.large

/-- At the threshold `n⁻ᵏ`, Eve runs out of heavy items within `nᵏ⁺¹` steps. -/
theorem enough (h : Scale E n) (k : ℕ) : 2 * E.N < (n ^ (k + 1) : ℕ) * tiny n k := by
  have pos := h.pos
  have lt : 2 * E.N < n := by have := h.items; omega
  exact lt_of_lt_of_eq (b := (n : ℝ)) (by exact_mod_cast lt) (by unfold tiny; push_cast; field_simp; ring)

/-- With no fine item heavier than `n⁻¹⁷`, an owner is wrong with probability at most `n⁻⁸`. -/
theorem root (h : Scale E n) : E.luck + 2 * (E.N * tiny n 17) ≤ tiny n 8 ^ 2 := by
  have both := h.mul_tiny_le (2 * E.N + 1) 17 16 (by have := h.items; have := h.pos; omega) (by omega)
  rw [show tiny n 8 ^ 2 = tiny n 16 by unfold tiny; ring]
  push_cast at both
  linarith [h.luck_le 17 (by omega)]

/-- The number of marks after one move. -/
theorem marks_le (h : Scale E n) : n ^ 18 + n ^ 5 * (1 + n ^ 18) ≤ n ^ 24 :=
  calc _ ≤ n ^ 23 + n ^ 5 * (n ^ 18 + n ^ 18) := Nat.add_le_add (Nat.pow_le_pow_right h.pos (by omega))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_pos h.pos) _))
    _ = 3 * n ^ 23 := by ring
    _ ≤ _ := mul_pow_le (by have := h.linear; omega) 23

/-- The error of the whole process. -/
theorem error_le (h : Scale E n) {i : ℕ} (le : i ≤ E.t) : (16 * i + 7) * tiny n 3 ≤ 1 / (E.t + 1) := by
  have linear := h.linear
  calc _ = (16 * i + 7 : ℕ) * tiny n 3 := by push_cast; rfl
    _ ≤ tiny n 1 := h.mul_tiny_le _ 3 1 (by omega) (by omega)
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by rw [pow_one]; exact_mod_cast (by omega : E.t + 1 ≤ n))

end Scale
end EvaluationWithoutOT.Process
