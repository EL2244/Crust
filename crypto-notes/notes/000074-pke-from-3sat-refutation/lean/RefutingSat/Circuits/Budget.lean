import Mathlib

/-!
# Polynomial bounds without bookkeeping

Most circuits in the paper have size `N ^ O(1)`, and the exponent does not matter. We write such a bound as
`budget N d`. The bound is raised to the fourth power when `d` grows by one, which is enough for any single way of
combining circuits. So `d` only counts how deeply a construction is nested.
-/

namespace RefutingSat

/-- A polynomial in `N`, whose degree depends only on `d`. -/
def budget (N d : ℕ) : ℕ := (N + 2) ^ 4 ^ (d + 1)

variable {N N' d e a b : ℕ}

theorem budget_eq (N d : ℕ) : budget N d = (N + 2) ^ 4 ^ (d + 1) := rfl

theorem budget_zero (N : ℕ) : budget N 0 = (N + 2) ^ 4 := rfl

theorem budget_succ (N d : ℕ) : budget N (d + 1) = budget N d ^ 4 := by
  rw [budget, budget, ← pow_mul, ← pow_succ]

theorem budget_mono (hN : N ≤ N') (hd : d ≤ e) : budget N d ≤ budget N' e :=
  (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem pow_le_budget (N d : ℕ) : (N + 2) ^ (d + 4) ≤ budget N d := by
  have : d < 4 ^ d := Nat.lt_pow_self (by omega)
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem le_budget (h : a ≤ N + 2) : a ≤ budget N d :=
  h.trans ((Nat.le_self_pow (by omega) _).trans (pow_le_budget N d))

theorem sixteen_le_budget (N d : ℕ) : 16 ≤ budget N d := budget_mono (N := 0) (d := 0) N.zero_le d.zero_le

theorem cube_le_budget_succ (N d : ℕ) : 16 * budget N d ^ 3 ≤ budget N (d + 1) := by
  rw [budget_succ, pow_succ' _ 3]
  exact Nat.mul_le_mul_right _ (sixteen_le_budget N d)

theorem sq_le_budget_succ (N d : ℕ) : 256 * (budget N d * budget N d) ≤ budget N (d + 1) :=
  le_trans (by nlinarith [Nat.mul_le_mul_right (budget N d * budget N d) (sixteen_le_budget N d)])
    (cube_le_budget_succ N d)

theorem mul_le_budget (ha : a ≤ budget N d) (hb : b ≤ budget N d) : a * b ≤ budget N (d + 1) := by
  have := sq_le_budget_succ N d
  have := Nat.mul_le_mul ha hb
  omega

theorem add_le_budget (ha : a ≤ budget N d) (hb : b ≤ budget N d) : a + b ≤ budget N (d + 1) := by
  have := mul_le_budget (sixteen_le_budget N d) le_rfl
  omega

theorem budget_add (N d e : ℕ) : budget N (d + e) = budget N d ^ 4 ^ e := by
  rw [budget, budget, ← pow_mul, ← pow_add, Nat.add_right_comm]

theorem pow_le_budget_add (ha : a ≤ budget N d) (e : ℕ) : a ^ e ≤ budget N (d + e) := by
  have := sixteen_le_budget N d
  rw [budget_add]
  exact (Nat.pow_le_pow_left ha e).trans (Nat.pow_le_pow_right (by omega) (Nat.lt_pow_self (by omega)).le)

/-- A polynomial in a polynomial is a polynomial. -/
theorem budget_le_budget (h : N' ≤ budget N e) (d : ℕ) : budget N' d ≤ budget N (e + d + 2) := by
  rw [show e + d + 2 = e + 1 + (d + 1) by omega, budget_add N (e + 1), budget]
  exact Nat.pow_le_pow_left (add_le_budget h (le_budget (by omega))) _

theorem exists_budget_le_two_pow (d : ℕ) : ∃ c, ∀ u, 0 < u → ∀ N ≤ 2 ^ u, budget N d ≤ 2 ^ (c * u) := by
  refine ⟨2 * 4 ^ (d + 1), fun u hu N hN => ?_⟩
  have two : 2 ≤ 2 ^ u := Nat.le_self_pow hu.ne' 2
  rw [budget, show 2 * 4 ^ (d + 1) * u = u * 2 * 4 ^ (d + 1) by ring, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

attribute [irreducible] budget

end RefutingSat
