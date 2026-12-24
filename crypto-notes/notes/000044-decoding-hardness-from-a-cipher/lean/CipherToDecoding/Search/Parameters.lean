import CipherToDecoding.Search.BitTest

/-!
# The parameters of the test

Let `2 ^ m` bound the block length and the distinguisher's number of pairs, and put `z = 2 ^ (-m)`. Every parameter is
a power of `z`. The predictor has the correlation `ε = z`, the threshold is `η = z ^ 7`, a pair is misread with
probability about `2 ^ (-ℓ) = z ^ 16`, and the statistics are estimated to within `γ = z ^ 104` from `z ^ (-262)`
samples.
-/

namespace CipherToDecoding.Search
open Complexity

section Arithmetic
variable {z q : ℝ} (pos : 0 < z) (tiny : 128 * z ≤ 1)
include pos tiny

/-- One more factor `z` absorbs the constants. -/
theorem absorb_constant (a b : ℕ) (h : a < b := by omega) : 128 * z ^ b ≤ z ^ a := by
  have := pow_le_pow_of_le_one pos.le (by linarith) h
  rw [pow_succ] at this
  linarith [mul_le_mul_of_nonneg_left tiny (pow_pos pos a).le]

/-- The threshold leaves room for the error of an estimate and for the misread pairs. -/
theorem threshold_margin {share : ℝ} (pairs : (q + 1) * z ≤ 1) (common : z ^ 96 ≤ share) :
    z ^ 104 + 8 * (q + 1) * z ^ 16 * share ≤ z ^ 7 / 8 * share := by
  have : z ^ 8 + 8 * (q + 1) * z ^ 16 ≤ z ^ 7 / 8 := by
    linarith [absorb_constant pos tiny 7 8, absorb_constant pos tiny 7 15, pow_pos pos 7,
      mul_le_mul_of_nonneg_right pairs (pow_pos pos 15).le]
  linarith [mul_le_mul_of_nonneg_right this ((pow_pos pos 96).le.trans common),
    mul_le_mul_of_nonneg_left common (pow_pos pos 8).le]

/-- The probabilities of all accidents add up to at most `z ^ 3`. -/
theorem accidents_le {depths guesses N : ℕ} (pairs : (q + 1) * z ≤ 1) (few_depths : depths * z ≤ 1)
    (few_guesses : guesses * z ^ 48 ≤ 1) (samples : 1 / (N : ℝ) ≤ z ^ 262) :
    depths * (guesses * (4 / (N * (z ^ 104) ^ 2)) + (z ^ 7 / z ^ 2 + 8 * (8 * q + 13) * z ^ 16 / z ^ 7)) +
      guesses * z ^ 64 ≤ z ^ 3 := by
  have estimates : guesses * (4 / (N * (z ^ 104) ^ 2)) ≤ 4 * z ^ 6 :=
    calc _ = guesses * (1 / (N : ℝ) * (4 / (z ^ 104) ^ 2)) := by ring
      _ ≤ guesses * (z ^ 262 * (4 / (z ^ 104) ^ 2)) := by gcongr
      _ = guesses * z ^ 48 * (4 * z ^ 6) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) few_guesses
  rw [show z ^ 7 / z ^ 2 = z ^ 5 by field_simp,
    show 8 * (8 * q + 13) * z ^ 16 / z ^ 7 = 8 * (8 * q + 13) * z ^ 9 by field_simp]
  refine (add_le_add (mul_le_mul_of_nonneg_left (?_ : _ ≤ 3 * z ^ 5) (Nat.cast_nonneg _)) le_rfl).trans ?_
  · linarith [absorb_constant pos tiny 5 6, absorb_constant pos tiny 5 8, absorb_constant pos tiny 5 9, pow_pos pos 5,
      mul_le_mul_of_nonneg_right pairs (pow_pos pos 8).le]
  · linarith [absorb_constant pos tiny 3 4, absorb_constant pos tiny 3 16, pow_pos pos 3,
      mul_le_mul_of_nonneg_right few_depths (pow_pos pos 4).le,
      mul_le_mul_of_nonneg_right few_guesses (pow_pos pos 16).le]

end Arithmetic

variable {E : Cipher} {q S N m : ℕ} [NeZero q]

/-- With these parameters, the test of one bit fails with probability at most `2 ^ (-3 m)`. -/
theorem Distinguisher.exists_reliable_test (D : Distinguisher E q S) (𝓛 : E.Ensemble) {σ : Site E}
    (k : Knowledge σ (Fin (3 * σ.ℓ) → F2)) (hℓ : σ.ℓ = 16 * m) (large : 7 ≤ m) (hn : E.n ≤ 2 ^ m) (hq : q < 2 ^ m)
    (hS : S ≤ N) (hN : 2 ^ (262 * m) ≤ N) :
    ∃ test : Test E q N, HasCirc test (testSize N) ∧ ((𝓛.instances.prod (unif (Plaintexts E q N))).pr fun x =>
      1 / 2 ^ m ≤ D.correlation x.1 σ.j (k.κ₀ x.1.1) ∧ ¬k.Decides test x) ≤ (1 / 2 ^ m) ^ 3 := by
  have fits := σ.fits
  have le : 2 ^ m ≤ N := (Nat.pow_le_pow_right two_pos (by omega)).trans hN
  have below {a c : ℕ} (h : a ≤ 2 ^ (c * m)) : a * (1 / 2 ^ m : ℝ) ^ c ≤ 1 := by
    rw [one_div_pow, ← pow_mul', mul_one_div, div_le_one (by positivity)]
    exact_mod_cast h
  have power (c : ℕ) {a : ℕ} (h : a = c * m) : (1 / 2 ^ a : ℝ) = (1 / 2 ^ m) ^ c := by rw [h, one_div_pow, ← pow_mul']
  have pos : (0 : ℝ) < 1 / 2 ^ m := by positivity
  generalize (1 / 2 ^ m : ℝ) = z at below power pos
  have tiny := below (a := 2 ^ 7) (c := 1) (Nat.pow_le_pow_right two_pos (by omega))
  have pairs := below (a := q + 1) (c := 1) (by rwa [one_mul])
  have depths := below (a := 4 * σ.ℓ) (c := 1) (by rw [one_mul]; omega)
  have guesses := below (a := Fintype.card (Fin (3 * σ.ℓ) → F2)) (c := 48) (by simp [hℓ, ← mul_assoc])
  have share : z ^ 96 ≤ σ.share := (power 96 rfl).ge.trans <| one_div_le_one_div_of_le (by positivity) <|
    pow_le_pow_right₀ one_le_two (by have := σ.card_scrambled_le; omega)
  have samples : 1 / (N : ℝ) ≤ z ^ 262 :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)).trans (power 262 rfl).le
  rw [pow_one] at tiny pairs depths
  push_cast at tiny pairs
  obtain ⟨test, circ, error⟩ := D.exists_bit_test 𝓛 k (hn.trans le) (hq.le.trans le) hS pos (pow_pos pos 7)
    (pow_le_one₀ pos.le (by linarith)) (pow_pos pos 104) (power 16 hℓ ▸ threshold_margin pos tiny pairs share)
  refine ⟨test, circ, error.trans ?_⟩
  rw [power 16 hℓ, power 64 (a := 4 * σ.ℓ) (by omega)]
  exact accidents_le pos tiny pairs depths guesses samples

end CipherToDecoding.Search
