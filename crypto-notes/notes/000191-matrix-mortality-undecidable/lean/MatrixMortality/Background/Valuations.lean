import Mathlib

/-! # The `p`-adic valuation of a rational number -/

namespace MatrixMortality

/-- Mathlib's `p`-adic valuation, restricted to ℚ. As in the paper, `ν(0) = ∞`. -/
noncomputable def ν (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℤ) := Padic.addValuation.comap (Rat.castHom ℚ_[p])

variable {p q : ℕ} [Fact p.Prime] {x : ℚ} {a : ℤ}

theorem ν_eq_padicValRat (h : x ≠ 0) : ν p x = padicValRat p x := by
  rw [← Padic.valuation_ratCast]
  exact Padic.addValuation.apply (Rat.cast_ne_zero.2 h)

theorem ν_intCast_nonneg (a : ℤ) : 0 ≤ ν p a := by
  by_cases h : (a : ℚ) = 0
  · simp [h]
  · simp [ν_eq_padicValRat h]

theorem ν_of_not_dvd (h : ¬↑p ∣ a) : ν p a = 0 := by
  simp [ν_eq_padicValRat (x := a) (by aesop), h]

/-- A small nonzero integer is a unit. -/
theorem ν_of_abs_lt (ne : a ≠ 0) (lt : |a| < p) : ν p a = 0 :=
  ν_of_not_dvd fun h => ne (Int.eq_zero_of_abs_lt_dvd h lt)

theorem ν_prime_zpow (hq : q.Prime) (k : ℤ) : ν p (q ^ k) = if p = q then (k : WithTop ℤ) else 0 := by
  have := Fact.mk hq
  rw [ν_eq_padicValRat (zpow_ne_zero k (Nat.cast_ne_zero.2 hq.ne_zero)), padicValRat.zpow]
  split <;> simp [padicValNat_primes, *]

theorem ν_prod {ι : Type} (s : Finset ι) (x : ι → ℚ) : ν p (∏ i ∈ s, x i) = ∑ i ∈ s, ν p (x i) :=
  map_prod (ν p).toValuation x s

theorem ν_add_of_ne {y : ℚ} {k l : ℤ} (hx : ν p x = k) (hy : ν p y = l) (ne : k ≠ l) : ν p (x + y) = (min k l : ℤ) := by
  rw [(ν p).map_add_of_distinct_val (by simpa [hx, hy]), hx, hy, WithTop.coe_min]

end MatrixMortality
