import MALowerBound.Definitions.Classes
import Shared.LinearAlgebra.Exponents

/-! # The bound `n ^ k`

It is compared with other bounds by means of their exponents. `ExponentAtMost f a` says that `f n ≤ n ^ (a + o(1))`,
which absorbs constants and logarithms. -/

namespace MALowerBound

open Filter Shared

variable {f : ℕ → ℕ} {a b : ℝ}

@[simp] theorem power_natCast (k : ℕ) : power k = fun n => n ^ k := funext fun n => by
  rw [power, Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]

theorem power_mono (le : a ≤ b) {n : ℕ} (pos : 1 ≤ n) : power a n ≤ power b n :=
  Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (mod_cast pos) le)

theorem power_le_pow {j n : ℕ} (le : a ≤ j) (pos : 1 ≤ n) : power a n ≤ n ^ j := by simpa using power_mono le pos

theorem tendsto_power (pos : 0 < a) : Tendsto (power a) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop)

theorem exponent_power (a : ℝ) : ExponentAtMost (power a) a := fun δ pos => (eventually_ge_atTop 1).mono fun n hn =>
  (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (mod_cast hn) (by linarith))

/-- The number of digits of a polynomial is below every positive power. -/
theorem exponent_digits (h : ExponentAtMost f a) : ExponentAtMost (fun n => (f n).log2 + 1) 0 := by
  simpa only [Nat.log2_eq_log_two] using h.log.add_const le_rfl 1

theorem eventually_le_power (h : ExponentAtMost f a) (lt : a < b) : ∀ᶠ n in atTop, f n ≤ power b n :=
  (h.eventually_le lt).mono fun _ => Nat.le_floor

end MALowerBound
