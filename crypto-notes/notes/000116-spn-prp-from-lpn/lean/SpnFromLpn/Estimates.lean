import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Polynomial losses

Each reduction loses a polynomial in its parameters. We bound all the parameters by one number, and the polynomial by a power
of that number. A theorem that begins with `∀ᶠ C in atTop` holds for every large constant `C`.
-/

namespace SpnFromLpn
open Filter Shared

/-- A polynomial is below every large power. -/
theorem eventually_le_pow (f : ℕ → ℕ) (h : PolyBounded f := by fun_prop) : ∀ᶠ C in atTop, ∀ x, 2 ≤ x → f x ≤ x ^ C := by
  obtain ⟨c, le⟩ := h.exists_le_pow
  filter_upwards [eventually_ge_atTop c] with C large x two
  exact (le x two).trans (Nat.pow_le_pow_right (by omega) large)

/-- A polynomial is eventually below an exponential. -/
theorem eventually_le_two_pow (f : ℕ → ℕ) (h : PolyBounded f := by fun_prop) : ∀ᶠ x in atTop, f x ≤ 2 ^ x := by growth

theorem one_div_natCast_pow_le {t a b : ℕ} (two : 2 ≤ t) (le : a ≤ b) : (1 / t ^ b : ℝ) ≤ 1 / t ^ a :=
  one_div_pow_le_one_div_pow_of_le (by exact_mod_cast (by omega : 1 ≤ t)) le

end SpnFromLpn
