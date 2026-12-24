import NoisyXor.Circular.LongLabels
import NoisyXor.Circular.Parameters

/-! # Circular security (Section 10)

Parity samples are used twice, at two lengths.
1. With a short key, the coins of Section 6 give a generator without noise (`ShortGenerator`).
2. With a longer key, samples encrypt the labels that the key itself selects (`SelfEncryption`, `Pad`), and many
   copies hide one bit very well (`OneHardBit`). These labels are as long as a seed.

The generator then lengthens the labels until they are longer than the string of all hidden bits (`LongLabels`). -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter Circular

/-- **Proposition 10.3.** If parity samples are pseudorandom, then some generalized hint problem is hard. -/
theorem circular_of_parities {κ d : ℕ} {μ : ℝ} (hκ : 0 < κ) (hd : 0 < d) (nonneg : 0 ≤ μ) (rate : μ < 1 / 2) (G : GateSet) :
    Gives (HardParities G κ μ d) fun y => LpnObfuscation.HasCircularSecurity G (2 ^ y) ((2 ^ y) ^ 3) := by
  obtain ⟨c, reliable⟩ := exists_reliable nonneg rate
  obtain ⟨C, hC, generator⟩ := short_generator hκ hd reliable G
  obtain ⟨D, hD, hidden⟩ := hidden_bit hκ hd reliable G
  -- The two scales are `z = 2 (y / F)` and `C z`, and both objects are needed at the level `L + 3 y + 2`.
  obtain ⟨F, hF⟩ : ∃ F, F = 8 * (D * C) := ⟨_, rfl⟩
  have pos : 0 < F := by rw [hF]; positivity
  obtain ⟨start, large⟩ := eventually_atTop.1 <| generator.and <| hidden.and <|
    (eventually_ge_atTop 1).and (linear_le (3 * F) (3 * F + 2))
  refine ⟨F, pos, eventually_atTop.2 ⟨start * F, fun y hy L hL hard => ?_⟩⟩
  have late : start ≤ y / F := (Nat.le_div_iff_mul_le pos).2 hy
  have lower := Nat.mul_div_le y F
  have upper := Nat.lt_mul_div_succ y pos
  generalize y / F = t at *
  obtain ⟨-, -, ht, grown⟩ := large t late
  replace grown : 3 * y + 2 ≤ 2 ^ t := by linarith
  have scales : 2 * t ≤ C * (2 * t) ∧ C * (2 * t) ≤ D * (C * (2 * t)) ∧ 4 * (D * (C * (2 * t))) ≤ y :=
    ⟨Nat.le_mul_of_pos_left _ hC, Nat.le_mul_of_pos_left _ hD, le_of_eq_of_le (by rw [hF]; ring) lower⟩
  have level {z : ℕ} (hz : 2 * t ≤ z) : L + 3 * y + 2 ≤ 2 ^ z := le_trans (by omega) (two_pow_le (a := t + 1) (by omega))
  have parities {z K : ℕ} (lo : 2 * t ≤ z) (hi : z ≤ y) (hK : K ≤ D * C) :
      HardParities G κ μ d (2 * d * z) (K * (L + 3 * y + 2 + z)) :=
    hard _ (le_trans (by omega) (Nat.le_mul_of_pos_left z (by omega))) _ <|
      (Nat.mul_le_mul hK (show _ ≤ 8 * (L + y) by omega)).trans_eq (by rw [hF]; ring)
  obtain ⟨Seed, _, short, generator⟩ := (large (2 * t) (by omega)).1 _ (level le_rfl)
    (parities le_rfl (by omega) (Nat.le_mul_of_pos_left C hD))
  have hidden := (large (C * (2 * t)) (by omega)).2.1 _ (level scales.1)
    (parities scales.1 (by omega) (Nat.le_mul_of_pos_right D hC)) Seed short
  exact hidden.circularSecurity (generator.mono (two_pow_le scales.2.1) le_rfl)
    (pow_succ' 2 _ ▸ two_pow_le (by omega))

end NoisyXor
