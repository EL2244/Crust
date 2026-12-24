import FeistelBeyondBirthday.Statements
import FeistelBeyondBirthday.Repetition
import FeistelBeyondBirthday.Middle

/-! # Balanced networks in `O(1 / ε)` rounds (Theorem 7.1)

1. A spreading part (Outer) and a shifting part (Middle) make a subnetwork in which each plaintext contributes `B ^ (-1 / 50)` to
   the bias.
2. Biases multiply, so in a row of 350 subnetworks each plaintext contributes `B ^ (-7)`.
3. That beats the `B ^ 4` choices of a plaintext and its ciphertext, so the sum of the biases is small.
4. With twice the rounds, the network is therefore close to an exactly independent one, against which queries are useless. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Filter Finset Function

/-- Step 1, which is Proposition 12.1. -/
theorem subnetwork_hasSmallBiases {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ r : ℕ, r ≤ 914 / ε ∧ ∀ᶠ b : ℕ in atTop,
    HasSmallBiases (balanced b r) (((2 : ℝ) ^ b) ^ (1 - ε)) (2 / ((2 : ℝ) ^ b) ^ 3) (((2 : ℝ) ^ b) ^ (-1 / 50 : ℝ)) := by
  obtain ⟨s, hs, δ, hδ, middle⟩ := middle_part hε hε1
  obtain ⟨k, outer⟩ := outer_part hε hε1 (r := 18 * ⌈48 / ε⌉₊ + 4) le_rfl
  refine ⟨18 * ⌈48 / ε⌉₊ + 4 + s, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 48 / ε)
    have := (one_le_inv₀ hε).2 hε1.le
    simp only [div_eq_mul_inv] at *
    push_cast
    linarith
  filter_upwards [outer, middle, show ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ k ≤ ((2 : ℝ) ^ b) ^ δ by growth]
    with b ⟨μ, hμ, spreads⟩ ⟨ν, hν, gains⟩ small
  rw [balanced_add]
  exact ⟨andThen μ ν, (close_andThen hμ hν).mono (le_of_eq (by ring)), fun t h1 ht =>
    gains μ t ht ((spreads t h1 ht).mono (by positivity) small)⟩

/-- Steps 2 to 4. The whole codebook is very close to that of an exactly independent cipher. Theorem 7.1 follows from this. -/
theorem balanced_close_to_independent {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 750000 / ε ≤ r →
    ∃ ν, WiseIndependent ⌊((2 : ℝ) ^ b) ^ (1 - ε)⌋₊ ν ∧ Close ((1 / 2 ^ b) ^ 2 / 12) (balanced b r) ν := by
  obtain ⟨r₀, hr₀, subnetwork⟩ := subnetwork_hasSmallBiases hε hε1
  have large : ∀ᶠ b : ℕ in atTop, (20000 : ℝ) ≤ 2 ^ b := by growth
  filter_upwards [subnetwork, large] with b subnetwork large r hr
  have card : (Fintype.card (Word b × Word b) : ℝ) = 2 ^ b * 2 ^ b := by simp
  generalize (2 : ℝ) ^ b = B at *
  have B_pos : 0 < B := by linarith
  have cube : B ≤ B ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have gain : (B ^ (-1 / 50 : ℝ)) ^ 350 = (B ^ 7)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul B_pos.le, ← Real.rpow_neg B_pos.le]; norm_num
  obtain ⟨ν, independent, close⟩ := (subnetwork.repeated (by positivity) 350).close_to_independent (x := 1 / B ^ 3)
    (by positivity) (by positivity) (by rw [gain, card]; field_simp) (by gcongr; linarith)
  have enough : ((350 * r₀ + 350 * r₀ : ℕ) : ℝ) ≤ r := by
    rw [div_eq_mul_inv] at hr hr₀
    push_cast; linarith [inv_pos.2 hε]
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 enough)
  rw [balanced_add, balanced_add]
  refine ⟨_, independent.andThen (balanced b more), (close_andThen close (Close.refl _)).mono ?_⟩
  calc _ = 16824 / B * ((1 / B) ^ 2 / 12) := by push_cast; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one B_pos).2 (by linarith))

private theorem error_le (b : ℕ) : (1 / 2 ^ b : ℝ) ^ 2 / 12 ≤ 1 / 2 ^ b := by
  have : (1 / 2 ^ b : ℝ) ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  nlinarith [show (0 : ℝ) < 1 / 2 ^ b by positivity]

/-- **The main result.** A slightly smaller `ε` makes up for the factor 2 between queries and plaintexts. -/
theorem balanced_security : BalancedSecurity := fun ε hε hε1 => by
  have twice : ∀ᶠ b : ℕ in atTop, 2 * ((2 : ℝ) ^ b) ^ (1 - ε) + 1 ≤ ((2 : ℝ) ^ b) ^ (1 - 3 / 4 * ε) := by growth
  filter_upwards [balanced_close_to_independent (ε := 3 / 4 * ε) (by positivity) (by linarith), twice] with b close twice r hr
  obtain ⟨ν, independent, close⟩ := close r (le_trans (le_of_eq (by field_simp; norm_num)) hr)
  exact (independent.resists.of_close close).mono (by linarith [Nat.lt_floor_add_one (((2 : ℝ) ^ b) ^ (1 - 3 / 4 * ε))])
    ((add_zero _).trans_le (error_le b))

theorem balanced_independence : BalancedIndependence := fun ε hε hε1 => by
  filter_upwards [balanced_close_to_independent hε hε1] with b close r hr
  obtain ⟨ν, independent, close⟩ := close r (le_trans (by gcongr; norm_num) hr)
  exact nearlyIndependent_of_close (by positivity) (div_le_self zero_le_one (one_le_pow₀ one_le_two)) close independent

/-- The first half of `RoundsForIndependence`. -/
theorem enough_rounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 10 ^ 6 / ε ≤ r →
    ∃ ν, WiseIndependent ⌊((2 : ℝ) ^ b) ^ (1 - ε)⌋₊ ν ∧ statDist (balanced b r) ν ≤ 1 / 2 ^ b := by
  filter_upwards [balanced_close_to_independent hε hε1] with b close r hr
  obtain ⟨ν, independent, close⟩ := close r (le_trans (by gcongr; norm_num) hr)
  exact ⟨ν, independent, statDist_le_iff.2 (close.mono (error_le b))⟩

end FeistelBeyondBirthday
