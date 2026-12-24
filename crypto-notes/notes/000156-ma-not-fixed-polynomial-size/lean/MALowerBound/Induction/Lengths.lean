import MALowerBound.Induction.Algorithm

/-!
# The input of the algorithm is short

This is the count at the end of Section 4. An element of the field has `O(log s)` bits, so a point has `O(M log s)`, and
the number of coins is the square of that. The `I` counts have `O(log s)` bits each.
-/

namespace MALowerBound.Family

open Complexity

variable {W : World} (𝓕 : Family W)

/-- Up to a constant factor, this many bits hold the length `m`, a stage, the coins, the counts and a point. -/
def inputLength (m s : ℕ) : ℕ := (m + 𝓕.M m ^ 2 + 𝓕.I m + 1) * (s.log2 + 1) ^ 2

theorem le_inputLength (m s : ℕ) : m + 𝓕.I m * (s.log2 + 1) + (s.log2 + 1) ≤ 𝓕.inputLength m s :=
  calc _ ≤ (m + 𝓕.I m + 1) * (s.log2 + 1) := by simp only [add_mul, mul_add]; omega
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)

/-- The size of the field is polynomial in `s`. -/
theorem field_small : ∃ c, ∀ m s, m < s → 2 ≤ s → 2 ^ (𝓕.parameters m s).κ < s ^ c := by
  obtain ⟨c, hc⟩ : PBound enc fun p : ℕ × ℕ => 2 ^ (𝓕.parameters p.1 p.2).κ + 1 :=
    (Parameters.small_field (by ptime)).add (.const 1)
  refine ⟨4 * c, fun m s lt two => lt_of_lt_of_le (hc (m, s)) ?_⟩
  have size : (enc (m, s)).size = (2 * m + 1) + (2 * s + 1) + 1 := size_enc_nat m ▸ size_enc_nat s ▸ rfl
  have : 2 ^ 3 * s ≤ s ^ 4 := Nat.mul_le_mul_right s (Nat.pow_le_pow_left two 3)
  exact pow_mul s 4 c ▸ Nat.pow_le_pow_left (by omega) c

/-- The bounds, with the constant `c`, on the size of the field and on the lengths of a value, a point and the coins. -/
structure Short (c m s : ℕ) : Prop where
  field : 2 ^ (𝓕.parameters m s).κ ≤ s ^ c
  value : (𝓕.parameters m s).κ + 1 ≤ c * (s.log2 + 1)
  point : 𝓕.M m * ((𝓕.parameters m s).κ + 1) + ((𝓕.parameters m s).κ + 1) ≤ c * 𝓕.inputLength m s
  coins : (𝓕.parameters m s).r ≤ c * 𝓕.inputLength m s

theorem exists_short : ∃ c₀, ∀ c ≥ c₀, ∀ m s, c * 𝓕.inputLength m s ≤ s → 𝓕.Short c m s := by
  obtain ⟨b, small⟩ := 𝓕.field_small
  refine ⟨60 * b ^ 2 + b + 2, fun c large m s fits => ?_⟩
  have := 𝓕.le_inputLength m s
  have room := Nat.mul_le_mul_right (𝓕.inputLength m s) large
  simp only [add_mul, mul_assoc] at room
  have field := small m s (by omega) (by omega)
  have value : (𝓕.parameters m s).κ + 1 ≤ b * (s.log2 + 1) := (Nat.pow_lt_pow_iff_right one_lt_two).1 <|
    field.trans_le (pow_mul' (2 : ℕ) b _ ▸ Nat.pow_le_pow_left Nat.lt_log2_self.le b)
  have square : ((𝓕.M m + 1) * ((𝓕.parameters m s).κ + 1)) ^ 2 ≤ 3 * (b ^ 2 * 𝓕.inputLength m s) := calc
    _ ≤ 3 * (m + 𝓕.M m ^ 2 + 𝓕.I m + 1) * (b * (s.log2 + 1)) ^ 2 := mul_pow (𝓕.M m + 1) .. ▸
      Nat.mul_le_mul (by have := Nat.le_self_pow two_ne_zero (𝓕.M m); rw [add_sq]; omega) (Nat.pow_le_pow_left value 2)
    _ = _ := by rw [inputLength]; ring
  have point := (Nat.le_self_pow two_ne_zero _).trans square
  rw [Nat.succ_mul] at point
  exact ⟨field.le.trans (Nat.pow_le_pow_right (by omega) (by omega)), value.trans (Nat.mul_le_mul_right _ (by omega)),
    by omega, (Parameters.r_le _).trans (by dsimp only; omega)⟩

end MALowerBound.Family
