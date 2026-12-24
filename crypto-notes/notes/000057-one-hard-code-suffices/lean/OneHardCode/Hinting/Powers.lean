import Mathlib

/-! # Crude polynomial bounds

If all the numbers in a formula of sums and products are at most `n ≥ 2`, the tactic `powers` bounds the formula by a power
of `n`. -/

namespace OneHardCode.Hinting

/-- `x ≤ n ^ k`, where the tactic is to find `k`. -/
structure Below (n k x : ℕ) : Prop where
  le : x ≤ n ^ k

namespace Below
variable {n k l x y : ℕ}

theorem finish (two : 2 ≤ n) (h : Below n k x) (le : k ≤ l) : x ≤ n ^ l := h.le.trans (Nat.pow_le_pow_right (by omega) le)
theorem atom (h : x ≤ n) : Below n 1 x := ⟨by simpa using h⟩
theorem numeral (two : 2 ≤ n) (x : ℕ) : Below n (OfNat.ofNat x) (OfNat.ofNat x) :=
  ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two x)⟩
theorem mul (hx : Below n k x) (hy : Below n l y) : Below n (k + l) (x * y) := ⟨pow_add n k l ▸ Nat.mul_le_mul hx.le hy.le⟩
theorem pow (hx : Below n k x) : Below n (k * l) (x ^ l) := ⟨pow_mul n k l ▸ Nat.pow_le_pow_left hx.le l⟩
theorem add (two : 2 ≤ n) (hx : Below n k x) (hy : Below n l y) : Below n (max k l + 1) (x + y) := ⟨by
  have := hx.finish two (le_max_left k l)
  have := hy.finish two (le_max_right k l)
  have := Nat.mul_le_mul_left (n ^ max k l) two
  rw [pow_succ]
  omega⟩

end Below

scoped syntax "find_power " term : tactic
macro_rules | `(tactic| find_power $two) => `(tactic| with_reducible first
  | (apply Below.atom; first | assumption | exact Nat.le_refl _) | apply Below.numeral $two
  | (apply Below.add $two <;> find_power $two) | (apply Below.mul <;> find_power $two) | (apply Below.pow; find_power $two))

/-- Proves `x ≤ n ^ k`, from a proof of `2 ≤ n` and the hypotheses of the form `_ ≤ n`. -/
scoped macro "powers " two:term : tactic => `(tactic| (apply Below.finish $two; find_power $two; decide))

example (n a b : ℕ) (two : 2 ≤ n) (_ : a ≤ n) (_ : b + 1 ≤ n) : 3 * a ^ 2 + (b + 1) * (a + 0) ≤ n ^ 6 := by powers two

end OneHardCode.Hinting
