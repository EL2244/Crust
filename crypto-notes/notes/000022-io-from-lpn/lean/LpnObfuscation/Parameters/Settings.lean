import Mathlib
import LpnObfuscation.ThreeXors.Quoted

/-! # The numbers of a setting (Section 8.1)

The names are those of the Lean proof of Three XORs.
* `κ` and `c₀` are its constants, `Large κ c₀` says that they are large enough, and `E κ` is the paper's `E`.
* `Setting c₀ W j` says that `ω = 2 ^ j` is large compared with the depth `W` of the cipher. `U κ j` is `ω ^ E`.
* At the scale `z`, the paper's `n`, `u`, `w` and `y` are `U κ j * z`, `2 ^ j * z`, `W * z` and `(W + 1) * z`.
* `Quoted.Hypothesis G κ W j z L` is Definition 8.5: (Pads), (Shallow) and (Hint) at the scale `z` and the level `L`. -/

namespace LpnObfuscation
open Generic

theorem E_pos (κ : ℕ) : 0 < E κ := by
  rw [E]; cases segments κ <;> simp [exponent]

/-- In the paper's letters, `y ≤ u ≤ n`. -/
theorem scale_le {κ c₀ W j : ℕ} (large : Large κ c₀) (setting : Setting c₀ W j) (z : ℕ) :
    (W + 1) * z ≤ 2 ^ j * z ∧ 2 ^ j * z ≤ U κ j * z := by
  have : 0 < c₀ := lt_of_lt_of_le (by decide) large.2.1
  refine ⟨Nat.mul_le_mul_right z ?_, Nat.mul_le_mul_right z (Nat.le_self_pow (E_pos κ).ne' _)⟩
  calc W + 1 ≤ (W + 12) ^ 2 := by nlinarith
    _ ≤ 4 * c₀ ^ 2 * (W + 12) ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2 ^ j := setting.2.2.2

end LpnObfuscation
