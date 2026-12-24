import Mathlib
import Foundations.Math.Roots

/-! # The number of outputs

The proof takes ξ = 1/r for a natural number r, so that an inequality between real powers becomes one between integer
powers. There are then 2^(v + s) outputs for s = `surplus r v`. This tends to infinity, but more slowly than v divided by
any power of log v. -/
namespace NearLinearGoldreich

/-- The paper's s(v) = ⌊v^(1 - 1/r)⌋. -/
def surplus (r v : ℕ) : ℕ := r.nthRoot (v ^ (r - 1))

variable {r v s : ℕ}

theorem le_surplus (hr : 1 < r) : s ≤ surplus r v ↔ s ^ r ≤ v ^ (r - 1) := Nat.le_nthRoot_iff (by omega)

theorem surplus_le (hr : 1 < r) : surplus r v ≤ v := by
  refine (Nat.pow_le_pow_iff_left (show r ≠ 0 by omega)).1 (((le_surplus hr).1 le_rfl).trans ?_)
  rcases v.eq_zero_or_pos with rfl | pos
  · rw [zero_pow (by omega)]
    exact Nat.zero_le _
  · exact Nat.pow_le_pow_right pos (r.sub_le 1)

theorem surplus_eq_floor (hr : 1 < r) (v : ℕ) : surplus r v = ⌊(v : ℝ) ^ (1 - 1 / r : ℝ)⌋₊ := by
  have ne : r ≠ 0 := by omega
  have exponent : (1 - 1 / r : ℝ) * r = (r - 1 : ℕ) := by rw [Nat.cast_pred (by omega)]; field_simp
  refine eq_of_forall_le_iff fun s => ?_
  rw [le_surplus hr, Nat.le_floor_iff (by positivity), ← pow_le_pow_iff_left₀ (s.cast_nonneg (α := ℝ)) (by positivity) ne,
    ← Real.rpow_mul_natCast v.cast_nonneg, exponent]
  norm_cast

end NearLinearGoldreich
