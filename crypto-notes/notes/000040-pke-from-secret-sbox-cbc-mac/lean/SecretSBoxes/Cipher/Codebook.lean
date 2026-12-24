import SecretSBoxes.Cipher.Assumptions
import SecretSBoxes.Cipher.CircularSecurity
import SecretSBoxes.Cipher.Predictor
import SecretSBoxes.Scheme

/-!
# Public keys, if the three-layer cipher is hard to compute from samples (Propositions 9.6 and 9.8)

* `TwoSums` and `Examples`: seen through one middle S-box, a sample is a random example of a function of two sums.
* `MultiplyOut`: each bit of such a function is a short sum of products.
* `Reconstruction` and `Secret`: the changes of two words that cancel would give away the whole cipher.
* `HiddenSecret`: so, by the minimax theorem, one distribution of keys hides them from all circuits.
* `Predictor`: some bit is hard to predict, since a predictor would reveal them.
* `Coins`, `Labels` and `CircularSecurity`: a coin that chooses between two kinds of example gives labels.
* `Scheme`: these two requirements give public keys.
-/

namespace SecretSBoxes.Cipher
open Filter

/-- The sum of products has length only `N ^ O(log K)`, which is why `ρ = K ^ ε` is enough. -/
theorem choose_length {ε C : ℝ} (pos : 0 < ε) (C_pos : 0 < C) : ∀ᶠ K : ℕ in atTop,
    ∃ t : ℕ, (2 * K) ^ 2 ≤ 2 ^ t ∧ C * t * (2 * K : ℝ) ^ (ε / 2) + 4 ≤ (K : ℝ) ^ ε := by
  have gap : ∀ᶠ K : ℕ in atTop, C * ((Nat.clog 2 K + 1) * 2) * (2 * K : ℝ) ^ (ε / 2) + 4 ≤ (K : ℝ) ^ ε := by growth
  filter_upwards [gap] with K gap
  refine ⟨(Nat.clog 2 K + 1) * 2, ?_, by push_cast; exact gap⟩
  rw [pow_mul, pow_succ' 2 (Nat.clog 2 K)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_pow_clog one_lt_two K)) 2

/-- **Theorem 9.2**, for the weakest of the assumptions on the cipher. -/
theorem codebook_gives_public_keys :
    ∀ ε > (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ ρ ≥ (K : ℝ) ^ ε, GivesPublicKeys (CodebookIsHard K) ρ := by
  intro ε pos
  obtain ⟨c, labels⟩ := labels_are_hard
  obtain ⟨C, C_pos, scheme⟩ := requirements_give_public_keys (half_pos pos) c
  filter_upwards [choose_length pos C_pos, eventually_ge_atTop 2] with K ⟨t, long, short⟩ two_columns ρ enough
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' two_columns
  have t_pos : 0 < t := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.one_lt_pow two_ne_zero (by omega)).trans_le long)
  have room : C * t * ((2 * n + 3 : ℕ) : ℝ) ^ (ε / 2) + 4 ≤ ρ :=
    le_trans (by gcongr; push_cast; linarith only) (short.trans enough)
  have nonneg : 0 ≤ C * t * ((2 * n + 3 : ℕ) : ℝ) ^ (ε / 2) := by positivity
  have from_requirements : GivesPublicKeys (Requirements (2 * n + 3) t c) (ρ - 1) := scheme _ _ _ (by omega) t_pos (by linarith)
  have from_hidden_secret : GivesPublicKeys (SecretIsHidden n) (ρ - 1) :=
    ((sum_is_unpredictable _ long).and (labels n _)).givesPublicKeys from_requirements
  refine ((secret_is_hidden n (by linarith)).givesPublicKeys from_hidden_secret).of_imp ?_
  -- The exponent `ρ - 1` leaves a sample to spare.
  have spare : ∀ᶠ x : ℕ in atTop, ⌊(x : ℝ) ^ (ρ - 1)⌋₊ + 1 ≤ ⌊(x : ℝ) ^ ρ⌋₊ := by
    have : 1 < ρ := by linarith
    growth
  filter_upwards [for_large_N spare] with w spare Z hard using hard.fewer_samples spare

end SecretSBoxes.Cipher
