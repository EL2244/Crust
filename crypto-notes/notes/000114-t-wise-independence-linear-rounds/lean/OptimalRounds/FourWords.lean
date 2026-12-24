import OptimalRounds.FourWords.Even
import OptimalRounds.FourWords.IdleKeyWords
import OptimalRounds.General.NormToPointwise
import OptimalRounds.General.Queries
import OptimalRounds.Statements
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Numerical

/-!
# The four-word cipher (Theorems 1.1 and 9.1)

The heart of the proof is that four rounds have norm at most `5.2 / √q`, for every number of inputs. The folder
`FourWords` proves it, and is best read in this order.

* `Multipliers`: a product turns keys into multipliers, so each round takes two random steps.
* `SlideAndTurn` and `Cosines`: these steps mix quickly in pairs.
* `Generation`: together with the fixed product, they reach every even permutation.
* `OneMoreGroup` and `ThreeSteps`: so they mix quickly all together.
* `FourRounds`: where the steps are found in four rounds.

This file turns the norm into entropy and into numbers of rounds.
-/

noncomputable section
namespace OptimalRounds
open AESIndependence FourWords Function
open Real (logb)

namespace FourWords

variable {F : Type} [Fintype F] {n : ℕ}

/-- A word has a quarter of the bits. -/
theorem exists_word_size (block : Fintype.card F ^ 4 = 2 ^ n) : ∃ b, Fintype.card F = 2 ^ b ∧ n = 4 * b := by
  obtain ⟨b, -, word⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (block ▸ dvd_pow_self (Fintype.card F) four_ne_zero)
  rw [word, ← pow_mul'] at block
  exact ⟨b, word, Nat.pow_right_injective le_rfl block.symm⟩

theorem card_block (block : Fintype.card F ^ 4 = 2 ^ n) : Fintype.card (Block F) = 2 ^ n := by simpa using block

theorem sqrt_card (block : Fintype.card F ^ 4 = 2 ^ n) : √(Fintype.card F : ℝ) = 2 ^ (n / 8 : ℝ) := by
  obtain ⟨b, word, rfl⟩ := exists_word_size block
  rw [word, Real.sqrt_eq_rpow]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  ring_nf

theorem logb_le : logb 2 5.2 ≤ 2.38 := by numerical

end FourWords

/-! ## The norm and the entropy -/

theorem four_word_norm : FourWordNorm := fun F _ _ n t block large ht => by
  obtain ⟨b, word, rfl⟩ := exists_word_size block
  have := charP_of_card_eq_prime_pow word
  have many : 2 ^ 14 ≤ Fintype.card F := word ▸ Nat.pow_le_pow_right two_pos (by omega)
  have small : e F ≤ 1 / 128 := by
    rw [e, one_div]
    exact inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le (by exact_mod_cast many))
  exact four_rounds small (card_block block ▸ ht)

theorem four_word_entropy : FourWordEntropy := fun F _ _ n t block large ht μ distinct => by
  intro least
  have few : t ≤ Fintype.card (Block F) := by rw [card_block block]; omega
  -- The excess of the collision probability is the squared length of the bias.
  have excess (ν : Law (Fin t → Block F)) (distinct : ∀ x, ¬Injective x → ν.mass x = 0) :
      ν.collision - least = ‖bias (.toLp 2 ν.mass)‖ ^ 2 := by
    have := sq_norm_eq_add_bias (f := .toLp 2 ν.mass) few distinct
    simp only [EuclideanSpace.real_norm_sq_eq (.toLp 2 ν.mass), Law.sum_mass, p₀, card_block block] at this
    simp only [Law.collision, Law.ex_eq_sum_mass, ← sq, least]
    linarith
  have before (x) (hx : ¬Injective x) : μ.mass x = 0 := Law.mass_eq_zero (mt (distinct x) hx)
  have step : .toLp 2 (μ.bind fun x => (fourWordCipher F 4).map (· ∘ x)).mass =
      cipherOp t (fourWordRound F) 4 (.toLp 2 μ.mass) := by
    ext y
    simp only [← transition_iterated, transition, sends_eq_mass, Law.mass_bind, Law.ex_eq_sum_mass, fourWordCipher]
  rw [excess μ before, excess _ fun y hy => (congrArg (· y) step).trans (cipherOp_distinct _ 4 before y hy), step,
    ← cipherOp_bias, ← Real.sq_sqrt (Nat.cast_nonneg (Fintype.card F)), ← div_pow, ← mul_pow]
  gcongr
  exact (shrinksBias_iterated_iff _ 4).1 (four_word_norm F n t block large ht) _ (bias_mem few before)

/-! ## The number of rounds -/

theorem four_word_rounds : FourWordRounds := fun F _ _ n t r s block large ⟨two_le, ht, _⟩ enough => by
  -- Every four rounds halve the length of the bias this many times.
  set gain : ℝ := n / 8 - logb 2 5.2
  have gain_pos : 0 < gain := sub_pos.2 (by linarith [logb_le, show (56 : ℝ) ≤ n by exact_mod_cast large])
  have norm : ShrinksBias (fourWordCipher F 4) t (2 ^ (-gain)) := by
    rw [neg_sub, Real.rpow_sub two_pos, Real.two_rpow_logb (by norm_num), ← sqrt_card block]
    exact four_word_norm F n t block large ht
  have close : PointwiseClose (fourWordCipher F r) t (2 ^ (-s)) := by
    refine pointwise_of_norm_iterated (card_block block) (by omega) (shrinksBias_repeat norm (by positivity) enough)
      (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, neg_mul]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ((div_le_iff₀' gain_pos).1 (Nat.le_ceil _)))
  exact ⟨close, (separation_of_pointwise close).resistsQueries (isRandomPerm_withRandomKeys _ _)
    (by rw [card_block block]; omega)⟩

/-- Theorem 1.1 with `log₂ 5.2` rounded up. Here `k` counts blocks of four rounds. -/
theorem FourWords.close_after {F : Type} [Field F] [Fintype F] {n t r : ℕ} {s : ℝ} (k : ℝ)
    (block : Fintype.card F ^ 4 = 2 ^ n) (large : 56 ≤ n) (range : InRange n t s)
    (fills : n * (t - 1) + s ≤ k * (n / 8 - 2.38)) (nonneg : 0 ≤ k) (enough : 4 * ⌈k⌉₊ ≤ r) :
    PointwiseClose (fourWordCipher F r) t (2 ^ (-s)) := by
  have : (56 : ℝ) ≤ n := by exact_mod_cast large
  refine (four_word_rounds F n t r s block large range (le_trans (Nat.mul_le_mul_left 4 (Nat.ceil_mono ?_)) enough)).1
  rw [div_le_iff₀ (by linarith [logb_le])]
  exact fills.trans (by gcongr; exact logb_le)

theorem FourWords.four_mul_ceil_le {k : ℝ} {r : ℕ} (nonneg : 0 ≤ k) (h : 4 * k + 4 ≤ r) : 4 * ⌈k⌉₊ ≤ r := by
  have : 4 * (⌈k⌉₊ : ℝ) ≤ r := by linarith [Nat.ceil_lt_add_one nonneg]
  exact_mod_cast this

theorem four_word_large_block : FourWordLargeBlock := fun δ hδ => by
  refine ⟨max 56 ⌈20 * (32 + δ) / δ⌉₊, fun F _ _ n t r s block large range enough => ?_⟩
  obtain ⟨large, larger⟩ := max_le_iff.1 large
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have := range.pos
  have per_input : (n : ℝ) ≤ (32 + δ) / 4 * (n / 8 - 2.38) := by linarith [(div_le_iff₀ hδ).1 (Nat.ceil_le.1 larger)]
  refine close_after ((32 + δ) / 4 * (t + s / n)) block large range ?_ (by positivity)
    (four_mul_ceil_le (by positivity) (by linarith))
  calc (n : ℝ) * (t - 1) + s
    _ ≤ n * (t + s / n) := by linarith [mul_div_cancel₀ s n_pos.ne']
    _ ≤ (32 + δ) / 4 * (n / 8 - 2.38) * (t + s / n) := by gcongr
    _ = _ := by ring

theorem four_word_128_bits : FourWord128Bits := fun F _ _ r word => by
  have block : Fintype.card F ^ 4 = 2 ^ 128 := by rw [word]; norm_num
  refine ⟨fun t range enough => ?_, fun enough => ?_⟩
  · have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact close_after (9.4 * t) block (by norm_num) range (by push_cast; linarith) (by positivity)
      (four_mul_ceil_le (by positivity) (by linarith))
  · exact close_after 33 block (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
      (by simpa using enough)

/-! ## The limits of the cipher -/

theorem four_word_wastes_half_the_key : FourWordWastesHalfTheKey := fun F _ _ n r block => by
  refine ⟨cipher_eq_halfKeys, fun t s ⟨two_le, ht, pos⟩ close => ?_⟩
  obtain ⟨b, word, rfl⟩ := exists_word_size block
  obtain ⟨E, short⟩ := exists_short_key (F := F) (r := r)
  have bits := key_bits_ge (k := 4 * b + 2 * b * r) (card_block block) (by omega) (by omega)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos pos)) (short ▸ separation_of_pointwise close)
    (le_of_eq (by simp [word]; ring))
  have b_pos : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; omega))
  push_cast at bits ⊢
  refine le_of_mul_le_mul_left ?_ b_pos
  have : b * (2.9 / (4 * b)) = (2.9 / 4 : ℝ) := by field_simp
  linarith [congrArg (· * (t : ℝ)) this]

theorem four_word_range_is_widest : FourWordRangeIsWidest := fun F _ _ n r ε block _ hε => by
  classical
  obtain ⟨b, word, -⟩ := exists_word_size block
  have := charP_of_card_eq_prime_pow word
  rw [← card_block block]
  exact not_pointwiseClose_of_even (cipher_even r) hε

end OptimalRounds
