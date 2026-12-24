import Mathlib

/-!
# Bounding a polynomial expression by a power

The sizes of the circuits are polynomials in quantities that are all at most some `T = n ^ O(L)`, and they are linear in
the size `s` of the distinguisher. The tactic `pow_bound` proves such bounds, `size ≤ T ^ c` or
`size ≤ (s + 1) * T ^ c`, for any generous `c`. It follows the shape of the expression, and needs `2 ≤ T` and a bound on
each variable among the hypotheses. The exponents depend on the arity `k`, so the shared `monomial_bound`, whose
exponents are numerals, does not apply.
-/

namespace SparseSearchToDecision

variable {T a b i j s u : ℕ}

/-- A constant is at most a constant power of `T`. -/
theorem le_pow_self (two : 2 ≤ T) (a : ℕ) : a ≤ T ^ a := (Nat.lt_pow_self two).le

namespace PowBound

theorem of_le (h : a ≤ T) : a ≤ T ^ 1 := by rwa [pow_one]

theorem numeral (two : 2 ≤ T) (a : ℕ) : (OfNat.ofNat a : ℕ) ≤ T ^ (OfNat.ofNat a : ℕ) := le_pow_self two a

theorem add_scaled (two : 2 ≤ T) (ha : a ≤ u * T ^ i) (hb : b ≤ u * T ^ j) : a + b ≤ u * T ^ (max i j + 1) := by
  have mono {l : ℕ} (le : l ≤ max i j) : u * T ^ l ≤ u * T ^ max i j :=
    Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by omega) le)
  calc a + b ≤ u * T ^ max i j * 2 := by linarith [mono (le_max_left i j), mono (le_max_right i j)]
    _ ≤ u * T ^ max i j * T := Nat.mul_le_mul_left _ two
    _ = u * T ^ (max i j + 1) := by ring

theorem add (two : 2 ≤ T) (ha : a ≤ T ^ i) (hb : b ≤ T ^ j) : a + b ≤ T ^ (max i j + 1) := by
  simpa using add_scaled (u := 1) two (by simpa using ha) (by simpa using hb)

theorem mul (ha : a ≤ T ^ i) (hb : b ≤ T ^ j) : a * b ≤ T ^ (i + j) := pow_add T i j ▸ Nat.mul_le_mul ha hb

theorem pow (ha : a ≤ T ^ i) : a ^ j ≤ T ^ (i * j) := pow_mul T i j ▸ Nat.pow_le_pow_left ha j

theorem sub (ha : a ≤ T ^ i) : a - b ≤ T ^ i := (Nat.sub_le a b).trans ha

theorem self_scaled : s ≤ (s + 1) * T ^ 0 := by simp

theorem scaled (ha : a ≤ T ^ i) : a ≤ (s + 1) * T ^ i := ha.trans (Nat.le_mul_of_pos_left _ s.succ_pos)

theorem mul_scaled (ha : a ≤ T ^ i) (hb : b ≤ u * T ^ j) : a * b ≤ u * T ^ (i + j) :=
  (Nat.mul_le_mul ha hb).trans_eq (by ring)

theorem scaled_mul (ha : a ≤ u * T ^ i) (hb : b ≤ T ^ j) : a * b ≤ u * T ^ (i + j) :=
  (Nat.mul_le_mul ha hb).trans_eq (by ring)

theorem weaken (two : 2 ≤ T) (ha : a ≤ T ^ i) (le : i ≤ j) : a ≤ T ^ j :=
  ha.trans (Nat.pow_le_pow_right (by omega) le)

theorem weaken_scaled (two : 2 ≤ T) (ha : a ≤ u * T ^ i) (le : i ≤ j) : a ≤ u * T ^ j :=
  ha.trans (Nat.mul_le_mul_left u (weaken two le_rfl le))

/-- Finds some exponent `i` with `size ≤ T ^ i`. -/
syntax "find_power" : tactic
macro_rules
  | `(tactic| find_power) => `(tactic| with_reducible first
    | assumption
    | exact le_refl (_ ^ _)
    | exact of_le le_rfl
    | (apply of_le; assumption)
    | (apply numeral; assumption)
    | (apply add; assumption; find_power; find_power)
    | (apply mul; find_power; find_power)
    | (apply pow; find_power)
    | (apply sub; find_power)
    | fail "no bound is known for a part of this expression")

/-- Finds some exponent `i` with `size ≤ (s + 1) * T ^ i`. -/
syntax "find_scaled_power" : tactic
macro_rules
  | `(tactic| find_scaled_power) => `(tactic| with_reducible first
    | assumption
    | exact self_scaled
    | (apply scaled; find_power)
    | (apply add_scaled; assumption; find_scaled_power; find_scaled_power)
    | (apply mul_scaled; find_power; find_scaled_power)
    | (apply scaled_mul; find_scaled_power; find_power)
    | fail "no bound is known for a part of this expression")

/-- Proves `size ≤ T ^ c` or `size ≤ (s + 1) * T ^ c`. -/
macro "pow_bound" : tactic => `(tactic| first
  | ((with_reducible apply weaken_scaled); assumption; find_scaled_power; omega)
  | ((with_reducible apply weaken); assumption; find_power; omega)
  | fail "the exponent is too small, or a hypothesis such as 2 ≤ T or a bound on a variable is missing")

example (n m : ℕ) (two : 2 ≤ T) (hn : n ≤ T) (hm : m ≤ T ^ j) : 24 * n * (m + T - 1) ^ 3 ≤ T ^ (3 * j + 40) := by
  pow_bound

example (n : ℕ) (two : 2 ≤ T) (hn : n ≤ T) : n * ((s + 1) * T ^ 5 + s * 2 + n) + 3 ≤ (s + 1) * T ^ 20 := by pow_bound

end PowBound
end SparseSearchToDecision
