import Mathlib

/-! # The losses in the analysis of the Feistel network are polynomial -/

namespace SpnFromLpn.Feistel

/-- The size of the attacker on one table. -/
theorem size_le {s n a : ℕ} (two : 2 ≤ s) (block : n ≤ s * (3 * s * 4)) :
    s * (2 * (s * (26 * (s * s)) * (5 * (2 ^ (a + 4)) ^ 3)) + 3 * n + 1) ≤ (s * 2 ^ a) ^ 25 := by
  have le : s ≤ s * 2 ^ a := Nat.le_mul_of_pos_right _ (by positivity)
  rw [show 2 * (s * (26 * (s * s)) * (5 * (2 ^ (a + 4)) ^ 3)) = 1064960 * (s * 2 ^ a) ^ 3 by ring]
  generalize s * 2 ^ a = z at le
  have square : s * s ≤ z ^ 3 := (Nat.mul_le_mul le le).trans (sq z ▸ Nat.pow_le_pow_right (by omega) (by omega))
  calc _ ≤ z * (2 ^ 21 * z ^ 3) := Nat.mul_le_mul le (by nlinarith [Nat.mul_le_mul two two])
    _ ≤ z * (z ^ 21 * z ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = z ^ 25 := by ring

/-- The advantages against the tables and against the ideal network, added up. -/
theorem advantage_le {s k n a : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε) (two : 2 ≤ s) (narrow : k ≤ s) (block : 2 ^ a ≤ n) :
    (s * (26 * (s * s)) : ℕ) * ε + (2 * (s ^ 2 * (s ^ 2 * (8 * ((3 * k : ℕ) / 2 ^ a)))) + s.choose 2 / n) ≤
      s ^ 25 * (ε + 1 / 2 ^ a) := by
  have power (i : ℕ) (small : i ≤ 5) : 128 * (s : ℝ) ^ i ≤ s ^ 25 := by
    have bound : 128 * s ^ i ≤ s ^ 25 :=
      calc 128 * s ^ i ≤ s ^ 7 * s ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two 7)
        _ = s ^ (7 + i) := (Nat.pow_add s 7 i).symm
        _ ≤ s ^ 25 := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast bound
  have pairs : (s.choose 2 : ℝ) / n ≤ s ^ 2 / 2 ^ a :=
    div_le_div₀ (by positivity) (by exact_mod_cast s.choose_le_pow 2) (by positivity) (by exact_mod_cast block)
  have decks : (s : ℝ) ^ 4 * k ≤ s ^ 4 * s := mul_le_mul_of_nonneg_left (by exact_mod_cast narrow) (by positivity)
  have positive : 0 ≤ (s : ℝ) ^ 25 := by positivity
  calc _ ≤ (s * (26 * (s * s)) : ℕ) * ε + (2 * (s ^ 2 * (s ^ 2 * (8 * ((3 * k : ℕ) / 2 ^ a)))) + s ^ 2 / 2 ^ a) := by
        linarith
    _ = 26 * s ^ 3 * ε + (48 * (s ^ 4 * k) + s ^ 2) * (1 / 2 ^ a) := by push_cast; ring
    _ ≤ s ^ 25 * ε + s ^ 25 * (1 / 2 ^ a) := add_le_add
      (mul_le_mul_of_nonneg_right (by linarith [power 3 (by omega)]) nonneg)
      (mul_le_mul_of_nonneg_right (by linarith [power 5 le_rfl, power 2 (by omega)]) (by positivity))
    _ = _ := (mul_add ..).symm

end SpnFromLpn.Feistel
