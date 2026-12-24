import WeightedVote.Statements
import WeightedVote.Vote.Coins
import Shared.LinearAlgebra.Numerical

/-!
# Blurring a noisy vote

This is Lemma 3.4. Outside a rare event, a vote plus `T` coins reveals less about the vote than a noisy copy of it does.
And anything that reveals less can be simulated from the noisy copy.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography

variable {η : ℝ} {L T : ℕ}

theorem LargeLevels.bias_pos (h : LargeLevels η L T) : 0 < 1 - 2 * η := by linarith [h.rate_lt]

theorem LargeLevels.le_mul_sq (h : LargeLevels η L T) : 8 * (L + 3) ≤ T * (1 - 2 * η) ^ 2 :=
  (div_le_iff₀ (pow_pos h.bias_pos 2)).1 h.large

/-- The interval that is kept is long, and lies within `[-T, T]`. -/
theorem LargeLevels.width (h : LargeLevels η L T) : 24 ≤ (1 - 2 * η) * T ∧ (1 - 2 * η) * T ≤ T := by
  have T0 := T.cast_nonneg (α := ℝ)
  constructor
  · linarith [h.le_mul_sq, L.cast_nonneg (α := ℝ), mul_nonneg h.rate_nonneg (mul_nonneg h.bias_pos.le T0)]
  · linarith [mul_nonneg h.rate_nonneg T0]

theorem LargeLevels.le_size (h : LargeLevels η L T) : 24 ≤ T := mod_cast h.width.1.trans h.width.2

namespace Coins

/-- **Pushing two curves apart.** Suppose that no outcome of `W v` says more about `v` than a noisy copy of `v` does. Then
`W v` can be drawn exactly from a noisy copy: `K y` exaggerates `W y`, and the noise undoes the exaggeration. -/
theorem exists_simulation {α : Type} (h0 : 0 ≤ η) (half : η < 1 / 2) (W : F2 → Law α)
    (discreet : ∀ v z, η * (W (v + 1)).mass z ≤ (1 - η) * (W v).mass z) :
    ∃ K : F2 → Law α, (∀ y, (K y).support ⊆ (W y).support) ∧ ∀ v, ((bernoulliBit η).bind fun e => K (v + e)) = W v := by
  classical
  have bias : 0 < 1 - 2 * η := by linarith
  have apart (y) : ∃ K : Law α, ∀ z, K.mass z = ((1 - η) * (W y).mass z - η * (W (y + 1)).mass z) / (1 - 2 * η) := by
    refine ⟨.ofFinset ((W y).support ∪ (W (y + 1)).support) _
      (fun z _ => div_nonneg (sub_nonneg.2 (discreet y z)) bias.le) ?_, fun z => ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, div_eq_one_iff_eq bias.ne',
        Law.sum_mass_of_subset _ Finset.subset_union_left, Law.sum_mass_of_subset _ Finset.subset_union_right]
      ring
    · rw [Law.mass_ofFinset]
      split_ifs with h
      · rfl
      · simp only [Finset.mem_union, Law.mem_support, not_or, not_not] at h
        simp [h]
  choose K mass using apart
  refine ⟨K, fun y z hz => Law.mem_support.2 fun zero => ?_, fun v => Law.ext_mass fun z => ?_⟩
  · rw [Law.mem_support_iff_pos, mass, zero, lt_div_iff₀ bias] at hz
    linarith [mul_nonneg h0 ((W (y + 1)).mass_nonneg z)]
  · rw [Law.mass_bind, ex_bernoulliBit h0 (by linarith), mass, mass, add_zero, add_add_cancel_right,
      mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff bias.ne']
    ring

/-- The law of a vote `v` of weight 2 plus `T` coins of weight 1. -/
def votePlusCoins (T : ℕ) (v : F2) : Law ℤ := law fun coins : Str T => tally coins + 2 * sign v

/-- The sum `z` is not the result of a freak run of tosses. -/
def Central (η : ℝ) (T : ℕ) (z : ℤ) : Prop := |(z : ℝ)| ≤ (1 - 2 * η) * T / 2

/-- Freak runs are exponentially unlikely. -/
theorem pr_not_central (h : LargeLevels η L T) (v : F2) :
    ((votePlusCoins T v).pr fun z => ¬Central η T z) ≤ 1 / 2 ^ (L + 2) := by
  obtain ⟨wide, narrow⟩ := h.width
  have T0 : (0 : ℝ) < T := by linarith
  have exponent : ((L + 2 : ℕ) : ℝ) ≤ ((1 - 2 * η) * T / 2 - 2) ^ 2 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h.le_mul_sq T0.le]
  have base : 2 * 2 ^ (L + 2) ≤ Real.exp 1 ^ (L + 2) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    calc (2 : ℝ) * 2 ^ (l + 1 + 2) = 2 ^ l * 16 := by ring
      _ ≤ 2 ^ l * 2.7182818283 ^ 3 := by gcongr; norm_num
      _ ≤ Real.exp 1 ^ l * Real.exp 1 ^ 3 := by gcongr; exacts [Real.exp_one_gt_two.le, Real.exp_one_gt_d9.le]
      _ = _ := by ring
  calc _ ≤ (unif (Str T)).pr fun coins => (1 - 2 * η) * T / 2 - 2 ≤ |(tally coins : ℝ)| := by
        rw [votePlusCoins, pr_law]
        refine Law.pr_mono _ fun coins freak => ?_
        have vote : |2 * (sign v : ℝ)| = 2 := by rcases sign_eq_or v with e | e <;> simp [e]
        rw [Central, not_le] at freak
        push_cast at freak
        linarith [abs_add_le (tally coins : ℝ) (2 * sign v)]
    _ ≤ 2 * Real.exp (-(L + 2 : ℕ)) := (pr_le_abs_tally (by linarith)).trans (by gcongr)
    _ = 2 / Real.exp 1 ^ (L + 2) := by rw [Real.exp_neg, Real.exp_one_pow, div_eq_mul_inv]
    _ ≤ 2 / (2 * 2 ^ (L + 2)) := by gcongr
    _ = _ := by field_simp

/-- By symmetry, they are equally unlikely for the two votes. -/
theorem pr_central_add_one (v : F2) :
    (votePlusCoins T (v + 1)).pr (Central η T) = (votePlusCoins T v).pr (Central η T) := by
  rw [votePlusCoins, votePlusCoins, pr_law, pr_law, ← pr_unif_comp (law_add_right (1 : Str T))]
  refine Law.pr_congr _ fun coins => ?_
  rw [Central, Central, tally_add_one, sign_add_one, mul_neg, ← neg_add, Int.cast_neg, abs_neg]

/-- Any other sum says less about the vote than a noisy copy does. -/
theorem discreet_of_central (h : LargeLevels η L T) (v : F2) {z : ℤ} (hz : Central η T z) :
    η * (votePlusCoins T (v + 1)).mass z ≤ (1 - η) * (votePlusCoins T v).mass z := by
  have shift (v) : (votePlusCoins T v).mass z = (law (@tally T)).mass (z - 2 * sign v) := by
    simp only [votePlusCoins, Law.mass, pr_law, eq_sub_iff_add_eq]
  obtain ⟨lower, upper⟩ := abs_le.1 (abs_mass_tally_sub_le h.odd.pos h.bias_pos.le hz)
  rw [shift, shift, sign_add_one]
  rcases sign_eq_or v with e | e <;> simp only [e, neg_neg, mul_neg, mul_one, sub_neg_eq_add] <;> linarith

end Coins

open Coins in
/-- **Lemma 3.4.** Cut off the tails, and simulate what is left exactly. -/
theorem blurring : Blurring := by
  classical
  intro η L T h
  have likely (v) : 0 < (votePlusCoins T v).pr (Central η T) := by
    have small : (1 : ℝ) / 2 ^ (L + 2) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
    linarith [pr_not_central h v, (votePlusCoins T v).pr_not (Central η T)]
  obtain ⟨K, support, simulates⟩ := exists_simulation h.rate_nonneg h.rate_lt
    (fun v => (votePlusCoins T v).cond (Central η T)) fun v z => by
      rw [Law.mass_cond (likely _), Law.mass_cond (likely _), pr_central_add_one]
      split_ifs with hz
      · rw [mul_div_assoc', mul_div_assoc']
        exact div_le_div_of_nonneg_right (discreet_of_central h v hz) (likely v).le
      · simp
  refine ⟨K, fun y z hz => ?_, fun v => simulates v ▸ (close_cond _ _).symm.mono (pr_not_central h v)⟩
  have central : |(z : ℝ)| ≤ _ := ((Law.mem_support_cond (likely y)).1 (support y hz)).2
  exact_mod_cast (by linarith [h.width] : |(z : ℝ)| ≤ T)

end WeightedVote
