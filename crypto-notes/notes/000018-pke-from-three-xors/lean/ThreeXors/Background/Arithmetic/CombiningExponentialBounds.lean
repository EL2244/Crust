import ThreeXors.Background.Library
import Foundations.Circuit.OnBits
import Foundations.Prob.Pairwise

/-! # Bounds by powers of two

The reductions of Sections 15 and 16 cost 2^O(τ + 1) gates when their parameters are at most τ or 2^τ. These rules bound
such a size factor by factor, so that only the exponents have to be compared. -/

namespace KeySearch

/-- In a product, the exponents of the bounds add. -/
theorem mul_le_two_pow_add {a b x y : ℕ} (h : a ≤ 2 ^ x) (h' : b ≤ 2 ^ y) : a * b ≤ 2 ^ (x + y) :=
  (Nat.mul_le_mul h h').trans (pow_add 2 x y).ge

/-- Weakens a bound 2^x to 2^y. By default, linear arithmetic shows that x ≤ y. -/
theorem raise_exponent {a x : ℕ} (y : ℕ) (h : a ≤ 2 ^ x) (l : x ≤ y := by omega) : a ≤ 2 ^ y :=
  h.trans (Nat.pow_le_pow_right two_pos l)

/-- A parameter that is at most τ is also at most 2^τ. -/
theorem le_two_pow_of_le {a τ : ℕ} (h : a ≤ τ) : a ≤ 2 ^ τ := h.trans Nat.lt_two_pow_self.le

/-- A constant factor c ≤ 2^e adds e to the exponent. This is how a sum of c terms is bounded. -/
theorem absorb_factor {a c x : ℕ} (e : ℕ) (h : a ≤ c * 2 ^ x) (l : c ≤ 2 ^ e := by decide) : a ≤ 2 ^ (e + x) :=
  h.trans (mul_le_two_pow_add l le_rfl)

end KeySearch
