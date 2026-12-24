import StatisticalDifference.Idea.Bias
import Shared.LinearAlgebra.Numerical

/-!
# A closer pair can leak more (Sections 2.1 and 2.2)

The two extreme ways to be at a given distance. They test the definition of `information` against Table 1, and show why a
combination needs coefficients of both signs.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-- Bayes' rule: at the sample `y`, the bias is `(P₀ y - P₁ y) / (P₀ y + P₁ y)`. -/
theorem ex_bias {Y : Type} [Fintype Y] (P : F2 → Law Y) (f : ℝ → ℝ) : (bias P).ex f =
    ∑ y, ((P 0).mass y + (P 1).mass y) / 2 * f (((P 0).mass y - (P 1).mass y) / ((P 0).mass y + (P 1).mass y)) := by
  refine (Law.ex_eq_sum_mass ((labelledSample P).map Prod.snd)
    fun y => f (((labelledSample P).cond (·.2 = y)).ex fun ω => bitSign ω.1)).trans (Finset.sum_congr rfl fun y _ => ?_)
  have total : (labelledSample P).pr (·.2 = y) = ((P 0).mass y + (P 1).mass y) / 2 := ex_unif_F2 fun b => (P b).mass y
  have bayes := pr_mul_bias P y
  rw [Law.mass_map]
  rw [total] at bayes ⊢
  rcases eq_or_ne ((P 0).mass y + (P 1).mass y) 0 with zero | ne
  · simp [zero]
  · congr 2
    rw [eq_div_iff ne]
    linarith

/-- The sample is a coin that agrees with the bit with probability `(1 + Δ) / 2`. -/
def coinPair (Δ : ℝ) (b : F2) : Law F2 := (coin ((1 + Δ) / 2)).map fun agrees => if agrees then b else b + 1

/-- The sample is the bit itself with probability `Δ`, and otherwise a blank. -/
def erasurePair (Δ : ℝ) (b : F2) : Law (Option F2) := (coin Δ).map fun shown => if shown then some b else none

variable {Δ ρ : ℝ}

private theorem sum_F2 (f : F2 → ℝ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-- In the coin pair, `|θ|` is always `Δ`. -/
theorem ex_bias_coinPair (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (f : ℝ → ℝ) : (bias (coinPair Δ)).ex f = (f Δ + f (-Δ)) / 2 := by
  have mass (b y : F2) : (coinPair Δ b).mass y = if b = y then (1 + Δ) / 2 else 1 - (1 + Δ) / 2 := by
    rw [coinPair, Law.mass_map, Law.pr_eq, ex_coin (by linarith) (by linarith)]
    by_cases eq : b = y <;> simp [(by decide : ∀ b y : F2, b + 1 = y ↔ b ≠ y), eq]
  simp only [ex_bias, sum_F2, mass, ite_true, zero_ne_one, one_ne_zero, ite_false, add_sub_cancel, sub_add_cancel, div_one]
  rw [show (1 + Δ) / 2 - (1 - (1 + Δ) / 2) = Δ by ring, show 1 - (1 + Δ) / 2 - (1 + Δ) / 2 = -Δ by ring]
  ring

/-- In the erasure pair, `|θ|` is 0 or 1. -/
theorem ex_bias_erasurePair (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (f : ℝ → ℝ) :
    (bias (erasurePair Δ)).ex f = (1 - Δ) * f 0 + Δ * ((f 1 + f (-1)) / 2) := by
  simp only [ex_bias, Fintype.sum_option, sum_F2, erasurePair, Law.mass_map, Law.pr_eq, ex_coin h0 h1]
  rcases eq_or_ne Δ 0 with rfl | ne
  · simp
  · simp [ne, neg_div]
    ring

theorem statDist_coinPair (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) : statDist (coinPair Δ 0) (coinPair Δ 1) = Δ := by
  simp [statDist_eq_ex_abs, ex_bias_coinPair h0 h1, h0]

theorem statDist_erasurePair (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) : statDist (erasurePair Δ 0) (erasurePair Δ 1) = Δ := by
  simp [statDist_eq_ex_abs, ex_bias_erasurePair h0 h1]

theorem information_coinPair (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (h : |ρ| ≤ 1) : information (coinPair Δ) ρ = φ (ρ * Δ) := by
  simp [information_eq_ex_φ _ h, ex_bias_coinPair h0 h1]

theorem information_erasurePair (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (h : |ρ| ≤ 1) : information (erasurePair Δ) ρ = Δ * φ ρ := by
  simp [information_eq_ex_φ _ h, ex_bias_erasurePair h0 h1]

/-- If `α² ≤ β`, then at every noise level the erasure pair at distance `β` leaks at least as much as the coin pair at
distance `α`. -/
theorem closer_pair_leaks_more {α β : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (square : α ^ 2 ≤ β) (le : β ≤ 1) (h : |ρ| ≤ 1) :
    information (coinPair α) ρ ≤ information (erasurePair β) ρ := by
  have scaled := one_sub_binaryEntropy_mul_le ((abs_of_nonneg h0).trans_le h1) ((abs_neg ρ).trans_le h)
  rw [mul_neg, sub_neg_eq_add, sub_neg_eq_add, mul_comm α] at scaled
  rw [information_coinPair h0 h1 h, information_erasurePair ((sq_nonneg α).trans square) le h]
  exact scaled.trans (mul_le_mul_of_nonneg_right square (φ_nonneg h))

/-- The four mutual informations of Table 1, and their two combinations. -/
theorem table_one :
    |information (coinPair 0.6) 1 - 0.2781| ≤ 0.00005 ∧ information (erasurePair 0.4) 1 = 0.4 ∧
    |information (coinPair 0.6) (1 / 2) - 0.06593| ≤ 0.000005 ∧ |information (erasurePair 0.4) (1 / 2) - 0.07549| ≤ 0.000005 ∧
    |35 * information (coinPair 0.6) (1 / 2) - 4 * information (coinPair 0.6) 1 - 1.195| ≤ 0.0005 ∧
    |35 * information (erasurePair 0.4) (1 / 2) - 4 * information (erasurePair 0.4) 1 - 1.042| ≤ 0.0005 := by
  have half : |(1 / 2 : ℝ)| ≤ 1 := abs_le.2 (by norm_num)
  have coin {ρ : ℝ} := information_coinPair (Δ := 0.6) (ρ := ρ) (by norm_num) (by norm_num)
  have erasure {ρ : ℝ} := information_erasurePair (Δ := 0.4) (ρ := ρ) (by norm_num) (by norm_num)
  rw [coin abs_one.le, coin half, erasure abs_one.le, erasure half]
  exact ⟨by numerical, by simp, by numerical, by numerical, by numerical, by rw [φ_one]; numerical⟩

end StatisticalDifference
