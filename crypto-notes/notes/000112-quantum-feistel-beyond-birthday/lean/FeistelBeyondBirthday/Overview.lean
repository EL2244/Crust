import FeistelBeyondBirthday.TwoWords
import FeistelBeyondBirthday.Repetition
import FeistelBeyondBirthday.Outer
import FeistelBeyondBirthday.Contracting.Subnetwork

/-! # The argument of the paper's first pages (Sections 2 and 3, and Proposition 11.5)

1. Under almost every key, someone reads an entry alone.
2. Under such a key collisions cannot come in bulk, so after two more rounds each plaintext contributes about `(t / B) ^ (1 / 3)` to the bias.
3. Biases multiply, so in `15 / ε` such subnetworks each plaintext makes up for the choices of a plaintext and its ciphertext.
4. The squared advantage is at most the sum of the biases, which is now small. With twice the rounds, the network is close to an exactly
   independent one.

This is the simpler of the two proofs, and it takes `O(1 / ε²)` rounds. The other, in Balanced, takes `O(1 / ε)` and does not use
this file. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Filter Finset Function Real Contracting

/-- Step 2, the paper's (2.2), from Lemma 9.5 for two words. -/
theorem good_keys_have_small_biases {b ℓ : ℕ} {D δ : ℝ} (good : 1 - δ ≤ (unif (Fin ℓ → Word b → Word b)).pr (IsGoodKey D))
    (half : δ ≤ 1 / 2) (size : D * (ℓ + 2) ≤ 2 ^ b) :
    HasBiases (balanced b (ℓ + 2)) D δ fun t =>
      if t = 1 then 0 else (4 * exp 1 * (t * (ℓ + 2) / 2 ^ b) ^ (1 / 3 : ℝ)) ^ t := by
  replace good := good.trans (pr_isGoodKey_le_pr_peels ℓ 2 D)
  rw [← contracting_two_words, contracting]
  rw [unif_fun] at good ⊢
  refine ⟨_, (((close_cond _ (Contracting.Peels ℓ ⌊D⌋₊)).mono (by rw [Law.pr_not]; linarith)).map _).map _,
    fun t h1 ht => BiasAtMost.rename ?_ _⟩
  have words : (Fintype.card (Word b) : ℝ) ^ 1 = 2 ^ b := by simp
  dsimp only
  split_ifs with one
  · subst one
    exact subnetwork_bias_one (n := 1) (fun _ => Law.kWiseUniform_unif _) (le_trans (by linarith) good)
      (h1.trans (Nat.le_floor ht))
  refine (subnetwork_bias_simple (n := 1) (fun _ => Law.kWiseUniform_unif _) (le_trans (by linarith) good)
    (mem_Icc.2 ⟨h1, Nat.le_floor ht⟩) (by rw [words]; push_cast; exact le_trans (by gcongr) size)).mono ?_
  calc _ = 2 * (2 * exp 1 * (t * (ℓ + 2) / 2 ^ b) ^ (1 / 3 : ℝ)) ^ t := by
        rw [words, mul_pow, mul_pow, ← exp_nat_mul, mul_one, ← rpow_natCast (_ ^ (1 / 3 : ℝ)), ← rpow_mul (by positivity),
          one_div_mul_eq_div]
        norm_num
        ring
    _ ≤ 2 ^ t * (2 * exp 1 * (t * (ℓ + 2) / 2 ^ b) ^ (1 / 3 : ℝ)) ^ t := by gcongr; exact le_self_pow₀ one_le_two (by omega)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- The base of term `t` in the sum of the biases is largest for the largest `t`. -/
theorem base_le {B c ε : ℝ} {m t : ℕ} (hB : 0 < B) (hc : 0 < c) (hm : 3 ≤ m) (ht : 0 < t) (hD : t ≤ B ^ (1 - ε)) :
    exp 1 * (B * B) / t * (B * B) * (4 * exp 1 * (t * c / B) ^ (1 / 3 : ℝ)) ^ m ≤
      exp 1 * (4 * exp 1 * c ^ (1 / 3 : ℝ)) ^ m * B ^ (3 + ε - ε * m / 3) := by
  have slope : (0 : ℝ) ≤ m / 3 - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  calc _ = exp 1 * (4 * exp 1 * c ^ (1 / 3 : ℝ)) ^ m * B ^ (4 - m / 3 : ℝ) * (t : ℝ) ^ (m / 3 - 1 : ℝ) := by
        refine log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
        simp (disch := positivity) only [log_mul, log_div, log_pow, log_rpow]
        ring
    _ ≤ exp 1 * (4 * exp 1 * c ^ (1 / 3 : ℝ)) ^ m * B ^ (4 - m / 3 : ℝ) * (B ^ (1 - ε)) ^ (m / 3 - 1 : ℝ) := by gcongr
    _ = _ := by rw [← rpow_mul hB.le, mul_assoc _ (B ^ _), ← rpow_add hB]; congr 2; ring

/-- Steps 1 to 3. In a row of `m` subnetworks of `ℓ + 2` rounds, with any further rounds, the sum of the biases is small. -/
theorem bias_sum_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ℓ m : ℕ} (hℓ : 10 * ⌈48 / ε⌉₊ + 2 ≤ ℓ) (hm : 15 / ε ≤ m) :
    ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, m * (ℓ + 2) ≤ r → ∃ μ, Close (m * (1 / ((2 : ℝ) ^ b) ^ 3)) (balanced b r) μ ∧
      BiasSumAtMost μ ⌊((2 : ℝ) ^ b) ^ (1 - ε)⌋₊ (2 * (1 / (8 * 2 ^ b)) ^ 2) := by
  have many : 15 ≤ m * ε := (div_le_iff₀ hε).1 hm
  have three : 3 ≤ m := by exact_mod_cast (by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)] : (3 : ℝ) ≤ m)
  have large (c K a : ℝ) (_ : a < -1) : ∀ᶠ B : ℕ in atTop,
      (2 : ℝ) ≤ B ∧ (B : ℝ) ^ (1 - ε) * c ≤ B ∧ K * (B : ℝ) ^ a ≤ 1 / (8 * B) := by growth
  filter_upwards [pr_isGoodKey hε, (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually
    (large (ℓ + 2) (exp 1 * (4 * exp 1 * (ℓ + 2 : ℝ) ^ (1 / 3 : ℝ)) ^ m) (3 + ε - ε * m / 3) (by linarith))]
    with b good ⟨two, size, gain⟩ r hr
  push_cast at two size gain
  have half : 1 / ((2 : ℝ) ^ b) ^ 3 ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (two.trans (le_self_pow₀ (by linarith) three_ne_zero))
  have nonneg (t : ℕ) : 0 ≤ if t = 1 then 0 else (4 * exp 1 * (t * (ℓ + 2) / 2 ^ b : ℝ) ^ (1 / 3 : ℝ)) ^ t := by
    split_ifs <;> positivity
  obtain ⟨μ, close, bias⟩ := ((good_keys_have_small_biases (good ℓ hℓ) half size).repeated nonneg m).more_rounds
    (fun t => pow_nonneg (nonneg t) m) hr
  have card : (Fintype.card (Word b × Word b) : ℝ) = 2 ^ b * 2 ^ b := by simp
  generalize (2 : ℝ) ^ b = B at *
  have B_pos : 0 < B := by linarith
  refine ⟨μ, close, _, fun t ht => ⟨pow_nonneg (nonneg t) m,
    bias t (mem_Icc.1 ht).1 ((Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 ht).2)⟩, ?_⟩
  rw [← sum_subset (Icc_subset_Icc_left one_le_two) fun t h₁ h₂ => by
    obtain rfl : t = 1 := by rw [mem_Icc] at h₁ h₂; omega
    simp [show m ≠ 0 by omega]]
  refine le_trans (sum_le_sum fun t ht => ?_) (sum_pow_le_two_mul_pow (x := 1 / (8 * B)) (s := Icc 2 ⌊B ^ (1 - ε)⌋₊) (by positivity)
    (one_div_le_one_div_of_le two_pos (by linarith)) fun t ht => (mem_Icc.1 ht).1)
  obtain ⟨lo, hi⟩ := mem_Icc.1 ht
  have base := (base_le (c := ℓ + 2) B_pos (by positivity) three (by omega : 0 < t) ((Nat.le_floor_iff (by positivity)).1 hi)).trans gain
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) base t)
  rw [ite_eq_right (by omega), ← card, mul_pow _ (_ ^ m), mul_pow (_ / _), pow_right_comm _ m]
  gcongr
  exact Nat.choose_le_exp_mul_div_pow _ t

/-- **Proposition 11.5.** Take `⌈15 / ε⌉` subnetworks of `10 ⌈48 / ε⌉ + 4` rounds, or twice as many. -/
theorem security_by_peeling : SecurityByPeeling := fun ε hε hε1 => by
  have small := bias_sum_small hε hε1 le_rfl (Nat.le_ceil (15 / ε))
  have rounds : ((⌈15 / ε⌉₊ * (10 * ⌈48 / ε⌉₊ + 2 + 2) : ℕ) : ℝ) ≤ 8000 / ε ^ 2 := by
    have one := (one_le_inv₀ hε).2 hε1.le
    have m := Nat.ceil_lt_add_one (by positivity : 0 ≤ 15 / ε)
    have J := Nat.ceil_lt_add_one (by positivity : 0 ≤ 48 / ε)
    push_cast
    calc _ ≤ 16 * ε⁻¹ * (500 * ε⁻¹) := by
          rw [div_eq_mul_inv] at m J
          gcongr <;> simp only [div_eq_mul_inv] <;> linarith
      _ = _ := by field_simp; norm_num
  generalize ⌈15 / ε⌉₊ = m at *
  generalize m * (10 * ⌈48 / ε⌉₊ + 2 + 2) = r₀ at *
  filter_upwards [small, show ∀ᶠ b : ℕ in atTop, (40 * m + 1 : ℝ) ≤ 2 ^ b by growth] with b small large r B D
  have B_large : 1 ≤ B := le_trans (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) large
  have rare : m * (1 / B ^ 3) ≤ (1 / B) ^ 2 / 40 :=
    calc m * (1 / B ^ 3) = 40 * m / B * ((1 / B) ^ 2 / 40) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have sum : 2 * (1 / (8 * B)) ^ 2 = (1 / B) ^ 2 / 32 := by field_simp; norm_num
  have le_one : 1 / B ≤ 1 := div_le_self zero_le_one B_large
  have pos : 0 < 1 / B := by positivity
  constructor <;> intro hr
  · obtain ⟨μ, close, biases⟩ := small r (Nat.cast_le.1 (rounds.trans hr))
    exact (((biases.fools.mono (S' := (1 / B / 2) ^ 2) (by rw [sum]; nlinarith)).resists (by positivity)).of_close close).mono le_rfl
      (by nlinarith)
  · have enough : ((r₀ + r₀ : ℕ) : ℝ) ≤ r := by
      rw [show 16000 / ε ^ 2 = 8000 / ε ^ 2 + 8000 / ε ^ 2 by ring] at hr
      push_cast; linarith
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right r₀ r₀).trans (Nat.cast_le.1 enough))
    obtain ⟨μ, close, biases⟩ := small r₀ le_rfl
    obtain ⟨μ', close', biases'⟩ := small s (by have := Nat.cast_le.1 enough; omega)
    obtain ⟨ν, independent, dominated⟩ := biases.exists_wiseIndependent biases'
    have near := (close_andThen close close').trans (close_of_mass_le dominated)
    rw [← balanced_add] at near
    exact nearlyIndependent_of_close pos le_one (near.mono (by rw [sum]; nlinarith [sq_nonneg (1 / B)])) independent

end FeistelBeyondBirthday
