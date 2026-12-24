import Mathlib

/-!
# Crude bounds by powers of two

Step 2 can afford any polynomial loss, so its lemmas bound all numbers by `2 ^ (C * a)` with generous constants `C`. The tactic
`count_bits` proves such a bound, for a natural number or for a multiple of `ε`, by adding up the exponents along the formula.
-/

namespace OneHardCode.Planting
namespace Exponent
variable {x y a b n : ℕ} {ε δ δ' : ℝ}

theorem self (a : ℕ) : 2 ^ a ≤ 2 ^ a := le_rfl
theorem any (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
theorem mono (h : x ≤ 2 ^ a) (le : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos le)
theorem mul (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := (Nat.mul_le_mul hx hy).trans_eq (pow_add _ _ _).symm
theorem pow (h : x ≤ 2 ^ a) : x ^ n ≤ 2 ^ (n * a) := (Nat.pow_le_pow_left h n).trans_eq (by rw [← pow_mul, mul_comm])
theorem add (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) := by
  have := mono hx (Nat.le_add_right a b)
  have := mono hy (Nat.le_add_left b a)
  rw [pow_succ]
  omega

/-- `δ` is at most `2 ^ a` times `ε`. -/
def Error (ε δ : ℝ) (a : ℕ) : Prop := 0 ≤ ε → ∃ n : ℕ, n ≤ 2 ^ a ∧ δ = n * ε

theorem Error.self : Error ε ε 0 := fun _ => ⟨1, le_rfl, by simp⟩
theorem Error.zero : Error ε 0 0 := fun _ => ⟨0, by simp, by simp⟩
theorem Error.add (h : Error ε δ a) (h' : Error ε δ' b) : Error ε (δ + δ') (a + b + 1) := fun pos =>
  let ⟨m, hm, e⟩ := h pos
  let ⟨n, hn, e'⟩ := h' pos
  ⟨m + n, Exponent.add hm hn, by rw [e, e', Nat.cast_add, add_mul]⟩
theorem Error.mul (hx : x ≤ 2 ^ a) (h : Error ε δ b) : Error ε (x * δ) (a + b) := fun pos =>
  let ⟨n, hn, e⟩ := h pos
  ⟨x * n, Exponent.mul hx hn, by rw [e, Nat.cast_mul, mul_assoc]⟩
theorem Error.succ_mul (hx : x + 1 ≤ 2 ^ a) (h : Error ε δ b) : Error ε ((x + 1) * δ) (a + b) := by simpa using h.mul hx
theorem Error.pow_mul (h : Error ε δ b) : Error ε (2 ^ a * δ) (a + b) := by simpa using h.mul (Exponent.self a)
theorem Error.two_mul (h : Error ε δ b) : Error ε (2 * δ) (1 + b) := by simpa using h.pow_mul (a := 1)
theorem Error.le (pos : 0 ≤ ε) (h : Error ε δ a) (le : a ≤ b) : δ ≤ 2 ^ b * ε :=
  let ⟨n, hn, e⟩ := h pos
  e.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast mono hn le) pos)

end Exponent

/-- Finds the exponent of a formula. -/
scoped syntax "find_exponent" : tactic

macro_rules | `(tactic| find_exponent) => `(tactic| with_reducible first
  | apply Exponent.self | assumption | (apply Exponent.add; find_exponent; find_exponent)
  | (apply Exponent.mul; find_exponent; find_exponent) | (apply Exponent.pow; find_exponent) | apply Exponent.any
  | apply Exponent.Error.self | apply Exponent.Error.zero | (apply Exponent.Error.add; find_exponent; find_exponent)
  | (apply Exponent.Error.two_mul; find_exponent) | (apply Exponent.Error.pow_mul; find_exponent)
  | (apply Exponent.Error.mul; find_exponent; find_exponent) | (apply Exponent.Error.succ_mul; find_exponent; find_exponent))

/-- Proves `x ≤ 2 ^ a` or `δ ≤ 2 ^ a * ε`, from hypotheses of the forms `y ≤ 2 ^ b` and `0 ≤ ε`. -/
scoped macro "count_bits" : tactic => `(tactic| focus
  ((first | with_reducible apply Exponent.mono | ((with_reducible apply Exponent.Error.le); assumption));
    find_exponent; first | omega | linarith))

example (x y a : ℕ) (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) (h : 1 ≤ a) : (x + 1) * y ^ 2 + 3 * 2 ^ a ≤ 2 ^ (12 * a) := by count_bits

example (x a : ℕ) (ε : ℝ) (hx : x ≤ 2 ^ a) (h : 1 ≤ a) (pos : 0 ≤ ε) :
    x * (2 * ε) + (x + 1) * (ε + 2 ^ a * ε) ≤ 2 ^ (9 * a) * ε := by count_bits

end OneHardCode.Planting
