import AnyHardCode.Definitions.Advice
import Shared.LinearAlgebra.Growth

/-! # Quasi-polynomial bounds

To fit a size under `quasiPoly C`, show by `fun_prop` that it is `QuasiPolyBounded`, and use `eventually_le_quasiPoly`. -/

namespace AnyHardCode
open Filter Shared

theorem quasiPoly_pos (C n : ℕ) : 0 < quasiPoly C n := Nat.two_pow_pos _

@[fun_prop] theorem quasiPolyBounded_quasiPoly (C : ℕ) {f : ℕ → ℕ} (h : QuasiPolyBounded f) :
    QuasiPolyBounded fun n => quasiPoly C (f n) := by
  unfold quasiPoly
  fun_prop

/-- From `n = 4` on, where the logarithm is at least 2, a large exponent absorbs all constants. -/
theorem eventually_le_quasiPoly (f : ℕ → ℕ) (h : QuasiPolyBounded f := by fun_prop) :
    ∀ᶠ C in atTop, ∀ n ≥ 4, f n ≤ quasiPoly C n := by
  obtain ⟨c, le⟩ := h
  filter_upwards [eventually_gt_atTop c] with C larger n four
  have log : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two four
  refine (le n).trans (Nat.pow_le_pow_right two_pos ?_)
  calc Nat.log 2 n ^ c + c ≤ Nat.log 2 n ^ c * 2 := by linarith [c.lt_pow_self log]
    _ ≤ Nat.log 2 n ^ (c + 1) := Nat.mul_le_mul_left _ log
    _ ≤ Nat.log 2 n ^ C := Nat.pow_le_pow_right (by omega) larger

end AnyHardCode
