import Mathlib
/-!
# The parameters of a layer

Against `k`-DNFs we take `q = 2k + 1` shares, `K = O(k)` copies, and `O(h⁴k²)`-wise independent strings of `O(k²)` bits.
Each node of the old circuit then costs `O(h⁵k⁵)` gates, nearly all of them in its `q` generators.
-/
namespace CircuitBounds.Masking

theorem exists_positions {k : ℕ} (pos : 0 < k) : ∃ m, 128 * k ≤ 2 ^ m ∧ 2 ^ m ≤ 256 * k := by
  have lower := Nat.pow_log_le_self 2 (x := 128 * k) (by omega)
  exact ⟨Nat.log 2 (128 * k) + 1, (Nat.lt_pow_succ_log_self (by omega) _).le, by rw [pow_succ]; omega⟩

/-- The size of the masked circuit, if `U` has `s` nodes and a string has `bits` bits. -/
theorem size_le (C D₀ : ℕ) : ∃ C₀, 256 ≤ C₀ ∧ ∀ {n h k m s bits : ℕ}, 0 < h → n ≤ h → h ≤ k → k ≤ 21 * h ^ 2 → 0 < s →
    2 ^ m ≤ 256 * k → bits = m + (8 * k + 10) * 2 ^ m →
    2 + n + (s + 1) * ((2 * k + 1) * (C * (D₀ * h ^ 4 * k ^ 2 + 1) * (n + 1) * ((n + 1) ^ 2 + bits) + m) +
      355 * (2 ^ m) ^ 6) + 1 ≤ C₀ * (h * k) ^ 5 * s := by
  obtain ⟨A, hA⟩ : ∃ A, A = C * (D₀ + 1) * 10000 + 256 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 256 ^ 6 * 21 := ⟨_, rfl⟩
  refine ⟨256 + 2 * (3 * A + 355 * B), Nat.le_add_right _ _, fun {n h k m s bits} hpos nh hk kh spos copies length => ?_⟩
  have kpos : 0 < k := by omega
  have hm : m ≤ 256 * k := Nat.lt_two_pow_self.le.trans copies
  have square : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
  have outputs : (n + 1) ^ 2 + bits ≤ 5000 * k ^ 2 :=
    calc (n + 1) ^ 2 + bits ≤ (2 * k) ^ 2 + (256 * k + 18 * k * (256 * k)) := by rw [length]; gcongr <;> omega
      _ = 4612 * k ^ 2 + 256 * k := by ring
      _ ≤ 5000 * k ^ 2 := by omega
  have generator : C * (D₀ * h ^ 4 * k ^ 2 + 1) * (n + 1) * ((n + 1) ^ 2 + bits) + m ≤ A * (h ^ 5 * k ^ 4) := by
    have one : 1 ≤ h ^ 4 * k ^ 2 := Nat.mul_pos (Nat.pow_pos hpos) (Nat.pow_pos kpos)
    have large : k ≤ h ^ 5 * k ^ 4 := (Nat.le_self_pow (by omega) k).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hpos))
    calc _ ≤ C * (D₀ * h ^ 4 * k ^ 2 + h ^ 4 * k ^ 2) * (2 * h) * (5000 * k ^ 2) + 256 * (h ^ 5 * k ^ 4) := by
          gcongr <;> omega
      _ = _ := by rw [hA]; ring
  have edges : (2 ^ m) ^ 6 ≤ B * (h * k) ^ 5 :=
    calc (2 ^ m) ^ 6 ≤ (256 * k) ^ 6 := Nat.pow_le_pow_left copies 6
      _ = 256 ^ 6 * k * k ^ 5 := by ring
      _ ≤ 256 ^ 6 * (21 * h ^ 5) * k ^ 5 := Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <|
        kh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega)))
      _ = _ := by rw [hB]; ring
  have inputs : h ≤ (h * k) ^ 5 * s :=
    (Nat.le_mul_of_pos_right h kpos).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _ spos))
  have sites := Nat.mul_le_mul (show s + 1 ≤ 2 * s by omega)
    (Nat.add_le_add (Nat.mul_le_mul (show 2 * k + 1 ≤ 3 * k by omega) generator) (Nat.mul_le_mul_left 355 edges))
  have total : (256 + 2 * (3 * A + 355 * B)) * (h * k) ^ 5 * s =
      256 * ((h * k) ^ 5 * s) + 2 * s * (3 * k * (A * (h ^ 5 * k ^ 4)) + 355 * (B * (h * k) ^ 5)) := by ring
  omega

end CircuitBounds.Masking
