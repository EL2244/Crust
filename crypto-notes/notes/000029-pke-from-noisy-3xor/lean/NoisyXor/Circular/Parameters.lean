import NoisyXor.Circular.Pad
import NoisyXor.Circular.ShortGenerator
import Shared.LinearAlgebra.GrowthTactic

/-! # Choosing the parameters

Both the generator and the hidden bit use blocks of `n = 2 ^ (2 d z)` bits. Then there are `4 ^ z n` samples. One factor
`2 ^ z` is for the copies of the generator or for the length of the labels, and the other for all logarithms and
constants. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography Filter

variable {G : GateSet} {κ d c : ℕ} {μ : ℝ}

theorem quadratic_le (a : ℕ) : ∀ᶠ z : ℕ in atTop, a * z ^ 2 ≤ 2 ^ z := by growth

theorem linear_le (a b : ℕ) : ∀ᶠ z : ℕ in atTop, a * z + b ≤ 2 ^ z := by growth

theorem fits_two_pow {u t : ℕ} (hκ : 0 < κ) (hu : 0 < u) (long : κ * u + 1 ≤ t) : Fits (Fin κ) u (2 ^ t) := by
  have length : len (Sample (Fin κ) u) ≤ t := by simpa [len_fun] using long
  have := Nat.lt_two_pow_self (n := t)
  have := Nat.le_mul_of_pos_right κ hu
  have := Nat.le_mul_of_pos_left u hκ
  exact ⟨by omega, by rw [Fintype.card_fin]; omega, two_pow_le (by omega),
    Nat.card_eq_fintype_card.trans_le (card_le_two_pow_len.trans (two_pow_le length)), by omega⟩

theorem samples_look_uniform {z L : ℕ} (hd : 0 < d) (hard : HardParities G κ μ d (2 * d * z) L) :
    paritySamples (Fin κ) μ (2 * d * z) (2 ^ ((2 * d + 2) * z)) ≈[G; 2 ^ L, 1 / 2 ^ (2 * d * z)] unif _ := by
  have count : stretch d (2 * d * z) = 2 ^ ((2 * d + 2) * z) := by
    rw [stretch, Nat.div_eq_of_eq_mul_left hd (mul_right_comm 2 d z), add_mul]
  rwa [← count]

theorem card_seed_lt {ν h u z : ℕ} (copies : ν ≤ 2 ^ (z + 1)) (secrets : 2 * (κ + 1) * h < 2 ^ z) :
    Fintype.card (Seed ν h κ u) < 2 ^ (u + 2 * z) :=
  calc _ = ν * (h * (κ * 2 ^ u + 1)) := by simp
    _ ≤ 2 ^ (z + 1) * (h * (κ * 2 ^ u + 2 ^ u)) := by gcongr; exact Nat.one_le_two_pow
    _ = 2 * (κ + 1) * h * (2 ^ z * 2 ^ u) := by ring
    _ < 2 ^ z * (2 ^ z * 2 ^ u) := Nat.mul_lt_mul_of_pos_right secrets (by positivity)
    _ = _ := by ring

theorem enough_secrets {z : ℕ} (reliable : Reliable μ c) (hz : 1 ≤ z) :
    4 + 8 * ((2 * d + 2) * z + 3 : ℕ) ≤ (1 - 2 * μ) ^ 2 * (c * (16 * d + 44) * z : ℕ) := by
  have bias : 1 ≤ (1 - 2 * μ) ^ 2 * c := by linarith [reliable.majority]
  have hz : (1 : ℝ) ≤ z := by exact_mod_cast hz
  push_cast
  linarith [mul_le_mul_of_nonneg_right bias (show (0 : ℝ) ≤ (16 * d + 44) * z by positivity)]

/-- Parity samples give a generator of size `2 ^ O(z)` that stretches its seed by one bit. -/
theorem short_generator (hκ : 0 < κ) (hd : 0 < d) (reliable : Reliable μ c) (G : GateSet) :
    ∃ C > 0, ∀ᶠ z in atTop, ∀ E ≤ 2 ^ z, HardParities G κ μ d (2 * d * z) (C * (E + z)) →
      ∃ (S : Type) (_ : Fintype S), Fintype.card S ≤ 2 ^ (C * z) ∧
        HasGenerator G S (Option S) (2 ^ (C * z)) (2 ^ E) (1 / 2 ^ E) := by
  obtain ⟨a, ha⟩ : ∃ a, a = c * (16 * d + 44) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a + κ * (2 * d) + (2 * d + 2) := ⟨_, rfl⟩
  refine ⟨25 * b + 81, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop 1, linear_le (2 * d + 2) 3, linear_le (8 * a) 0, linear_le (2 * (κ + 1) * a) 1]
    with z hz short few_secrets spare E hE hard
  rw [mul_assoc _ a] at few_secrets spare
  have scale {x y : ℕ} (h : x ≤ y) : 2 ^ (x * z) ≤ 2 ^ (y * z) := two_pow_le (Nat.mul_le_mul_right z h)
  have copies : E + (2 * d + 2) * z + 3 ≤ 2 ^ (z + 1) := by omega
  have longer : Fintype.card (Seed (E + (2 * d + 2) * z + 3) (a * z) κ (2 * d * z)) < 2 ^ ((2 * d + 2) * z) :=
    (card_seed_lt copies spare).trans_le (two_pow_le (add_mul (2 * d) 2 z).ge)
  have total : (2 ^ (b * z)) ^ 12 ≤ 2 ^ ((25 * b + 81) * z) := by
    rw [← pow_mul, mul_right_comm]
    exact scale (by omega)
  refine ⟨_, _, longer.le.trans (scale (by omega)), .mono ?_ total le_rfl⟩
  refine hasGenerator_of_parities reliable.nonneg reliable.le_one
    ((samples_look_uniform hd hard).mono ?size le_rfl) longer (ha ▸ enough_secrets reliable hz) ?advantage le_rfl
    (fits_two_pow hκ (by positivity) (by rw [hb]; linarith [Nat.zero_le (a * z), Nat.zero_le (d * z)]))
    (scale (by omega)) (scale (by omega)) (copies.trans (le_trans (two_pow_le (by omega)) (scale (x := 2) (by omega))))
  case size =>
    rw [← pow_mul]
    refine (add_le_two_pow le_rfl (mul_le_two_pow le_rfl le_rfl)).trans (two_pow_le ?_)
    linarith [Nat.mul_le_mul_right z (show 2 * d + 2 ≤ b by omega), Nat.zero_le (b * E), Nat.zero_le E]
  case advantage =>
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    have : 8 * (a * z) ≤ 2 ^ (2 * d * z) := few_secrets.trans (two_pow_le (Nat.le_mul_of_pos_left z (by omega)))
    exact_mod_cast this

/-- Parity samples give a very hard hidden bit, with labels of up to `2 ^ z` bits and circuits of size `2 ^ O(z)`. -/
theorem hidden_bit (hκ : 0 < κ) (hd : 0 < d) (reliable : Reliable μ c) (G : GateSet) :
    ∃ C > 0, ∀ᶠ z in atTop, ∀ E ≤ 2 ^ z, HardParities G κ μ d (2 * d * z) (C * (E + z)) →
      ∀ (S : Type) [Fintype S], Fintype.card S ≤ 2 ^ z → HasHiddenBit G S (2 ^ (C * z)) E := by
  obtain ⟨b, hb⟩ : ∃ b, b = κ * (2 * d) + (2 * d + 2) := ⟨_, rfl⟩
  refine ⟨25 * b + 121, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop 4, linear_le 1 (c + 4), linear_le (c * (2 * d + 2)) 0,
    quadratic_le (16 * κ * d * c ^ 2 * (2 * d + 2)), linear_le (128 * κ * d) 0]
    with z hz short groups samples votes E hE hard S _ hS
  have search : c ≤ 2 ^ z := by omega
  replace groups : c * ((2 * d + 2) * z) ≤ 2 ^ z := le_of_eq_of_le (by ring) groups
  replace samples : 8 * κ * (2 * d * z) * c ^ 2 * ((2 * d + 2) * z) ≤ 2 ^ z := le_of_eq_of_le (by ring) samples
  replace votes : 64 * κ * (2 * d * z) ≤ 2 ^ z := le_of_eq_of_le (by ring) votes
  have below {t : ℕ} (h : t ≤ (2 * d + 2) * z) : 2 ^ t ≤ 2 ^ (b * z) :=
    two_pow_le (h.trans (Nat.mul_le_mul_right z (by omega)))
  have split : (2 * d + 2) * z = 2 * d * z + 2 * z := add_mul ..
  have wide : z ≤ 2 * d * z := Nat.le_mul_of_pos_left z (by omega)
  have room {x : ℕ} (h : x ≤ 2 ^ z) : x * Fintype.card S * 2 ^ (2 * d * z) ≤ 2 ^ ((2 * d + 2) * z) :=
    (mul_le_two_pow (mul_le_two_pow h hS) le_rfl).trans (two_pow_le (by omega))
  have fits : Fits (Fin κ) (2 * d * z) (2 ^ (b * z)) := fits_two_pow hκ (by omega) (by rw [hb]; linarith)
  have labels : Fintype.card S ≤ 2 ^ (b * z) := hS.trans (below (by omega))
  have weak : HasPad G S ((2 ^ (b * z)) ^ 21) (2 ^ (E + 20 * (E + 1 + z + 3 + 1))) (1 / 8) := by
    refine hasPad_of_parities hκ (by omega) reliable ((samples_look_uniform hd hard).mono ?_ ?_)
      (room samples) (room votes) fits (below le_rfl) labels (groups.trans (below (by omega)))
      ((mul_le_two_pow le_rfl search).trans (below (by omega)))
    · rw [← pow_mul]
      refine (add_le_two_pow le_rfl (mul_le_two_pow (below le_rfl) le_rfl)).trans (two_pow_le ?_)
      linarith [Nat.zero_le (b * E), Nat.zero_le (b * z), Nat.zero_le E]
    · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_pow_le (hz.trans wide))
  refine (weak.amplify hS le_rfl le_rfl).hiddenBit (le_trans (b := (2 ^ (b * z)) ^ 25) ?_ ?_)
  · have : E + 1 + z + 3 ≤ 2 ^ (b * z) := le_trans (by omega) (below (t := z + 1) (by omega))
    monomial_bound fits.two
  · rw [← pow_mul]
    exact two_pow_le (by linarith)

end NoisyXor.Circular
