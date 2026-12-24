import TwoSource.Definitions
import Shared.Probability.Extractors.Basic

/-!
# Large parameters and small errors

Each component of the construction has one size parameter `s`. Its error is `2⁻¹ ^ s`, and its other parameters are
powers of `s`. When `s` is large, one more factor `s` absorbs any constant that comes up.
-/

noncomputable section

namespace TwoSource

/-- The number `s` exceeds every constant factor in the proof. -/
def Large (s : ℕ) : Prop := 1000000 ≤ s

namespace Large

variable {s s' : ℕ}

theorem le (h : Large s) : 1000000 ≤ s := h

theorem pos (h : Large s) : 0 < s := lt_of_lt_of_le (by norm_num) h.le

theorem mono (h : Large s) (le : s ≤ s') : Large s' := h.le.trans le

theorem le_pow (h : Large s) (a : ℕ) (ha : 0 < a := by norm_num) : s ≤ s ^ a :=
  (pow_one s).ge.trans (Nat.pow_le_pow_right h.pos ha)

theorem pow (h : Large s) (a : ℕ) (ha : 0 < a := by norm_num) : Large (s ^ a) := h.mono (h.le_pow a ha)

/-- A higher power absorbs a constant factor. -/
theorem absorb (h : Large s) (a b : ℕ) (hab : a < b := by norm_num) : 1000000 * s ^ a ≤ s ^ b :=
  calc 1000000 * s ^ a ≤ s * s ^ a := Nat.mul_le_mul_right _ h
    _ = s ^ (a + 1) := (pow_succ' s a).symm
    _ ≤ s ^ b := Nat.pow_le_pow_right h.pos hab

end Large

theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by simp

theorem two_pow_add_le {a b c : ℕ} (ha : a < c) (hb : b < c) : 2 ^ a + 2 ^ b ≤ 2 ^ c := by
  have := Nat.pow_le_pow_right two_pos (Nat.add_one_le_of_lt ha)
  have := Nat.pow_le_pow_right two_pos (Nat.add_one_le_of_lt hb)
  omega

theorem half_pow_pos (a : ℕ) : (0 : ℝ) < 2⁻¹ ^ a := by positivity

theorem half_pow_le {a b : ℕ} (h : a ≤ b) : (2⁻¹ : ℝ) ^ b ≤ 2⁻¹ ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The arithmetic of a union bound. -/
theorem mul_half_pow_le {N a b c : ℕ} (hN : N ≤ 2 ^ a) (h : a + c ≤ b) : (N : ℝ) * 2⁻¹ ^ b ≤ 2⁻¹ ^ c :=
  calc (N : ℝ) * 2⁻¹ ^ b ≤ 2 ^ a * 2⁻¹ ^ (a + c) :=
        mul_le_mul (by exact_mod_cast hN) (half_pow_le h) (by positivity) (by positivity)
    _ = 2⁻¹ ^ c := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

end TwoSource
