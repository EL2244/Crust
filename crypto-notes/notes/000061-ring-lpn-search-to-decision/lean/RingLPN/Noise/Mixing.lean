import RingLPN.Noise.Basic
import Shared.Algebra.Codes.Volume

/-! # Enough monomials make an error uniform (Lemma 4.2) -/

noncomputable section
namespace RingLPN
open Complexity Finset Real

variable {n : ℕ} [NeZero n] {μ δ : ℝ}

/-- The monomials kill the characters that are far from both `0` and `1`, and the Poisson part kills those near `1`. -/
theorem bias_sq_le (hμ : 0 ≤ μ) (L : ℕ) (ξ : ZMod n → F2) : bias (poisson n μ ⋆ monomials n (2 * L)) ξ ^ 2 ≤
    exp (-(8 * L / n)) ^ hammingDist ξ 0 + exp (-μ) ^ 2 * exp (-(8 * L / n)) ^ hammingDist ξ 1 := by
  have pos := cast_pos (n := n)
  have total : (hammingNorm ξ : ℝ) + hammingDist ξ 1 = n := by
    have : hammingNorm ξ = #{j | ξ j = (1 : ZMod n → F2) j} :=
      congrArg card (filter_congr fun j _ => by rcases F2.eq_zero_or_one (ξ j) with h | h <;> simp [h])
    exact_mod_cast this ▸ (card_agree_add_hammingDist ξ 1).trans (ZMod.card n)
  have decay (k : ℕ) (hk : 2 * k ≤ (n : ℝ)) : ((1 - 2 * k / n : ℝ) ^ (2 * L)) ^ 2 ≤ exp (-(8 * L / n)) ^ k := by
    rw [← pow_mul, ← exp_nat_mul]
    exact (one_sub_pow_le_exp_neg_mul ((div_le_one pos).2 hk) _).trans_eq (congrArg exp (by push_cast; ring))
  rw [bias_conv, bias_poisson hμ, bias_monomials, mul_pow, hammingDist_zero_right]
  obtain light | heavy := le_total (2 * hammingNorm ξ : ℝ) n
  · refine le_add_of_le_of_nonneg ((mul_le_of_le_one_left (sq_nonneg _) ?_).trans (decay _ light)) (by positivity)
    exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  · refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul ?_ ?_ (sq_nonneg _) (sq_nonneg _))
    · refine pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 (neg_le_neg ((le_div_iff₀ pos).2 ?_))) 2
      nlinarith
    · have mirror : (1 - 2 * hammingNorm ξ / n : ℝ) = -(1 - 2 * hammingDist ξ 1 / n) := by field_simp; linarith
      rw [mirror, (even_two_mul L).neg_pow]
      exact decay _ (by linarith)

/-- **Lemma 4.2.** The condition on `L` says that `L ≥ (n / 8) ln (8 n / δ²)`. -/
theorem close_unif_of_monomials {L : ℕ} (hμ : 0 ≤ μ) (noisy : 2 * exp (-μ) ≤ δ) (hδ : δ ≤ 1)
    (hL : n * exp (-(8 * L / n)) ≤ δ ^ 2 / 8) : Close (δ / 2) (poisson n μ ⋆ monomials n (2 * L)) (unif (R n)) := by
  set ψ := poisson n μ ⋆ monomials n (2 * L)
  set z := exp (-(8 * L / n : ℝ))
  have z0 : 0 < z := exp_pos _
  have δ0 : 0 ≤ δ := by linarith [exp_pos (-μ)]
  have sq_le : δ ^ 2 ≤ 1 := pow_le_one₀ δ0 hδ
  have all : (1 + z) ^ n ≤ 1 + δ ^ 2 / 4 :=
    calc (1 + z) ^ n ≤ exp (δ ^ 2 / 8) := (one_add_pow_le_exp_mul (by linarith) n).trans (exp_le_exp.2 hL)
      _ ≤ 1 + δ ^ 2 / 8 + (δ ^ 2 / 8) ^ 2 := exp_le_one_add_add_sq (by linarith)
      _ ≤ 1 + δ ^ 2 / 4 := by nlinarith [sq_nonneg δ]
  have total : ∑ ξ, bias ψ ξ ^ 2 ≤ 1 + δ ^ 2 :=
    calc ∑ ξ, bias ψ ξ ^ 2 ≤ _ := sum_le_sum fun ξ _ => bias_sq_le hμ L ξ
      _ = (1 + exp (-μ) ^ 2) * (1 + z) ^ n := by
        rw [sum_add_distrib, ← mul_sum, Code.sum_pow_hammingDist, Code.sum_pow_hammingDist]
        simp [z, add_mul]
      _ ≤ (1 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 4) := by gcongr; linarith
      _ ≤ 1 + δ ^ 2 := by nlinarith [sq_nonneg δ]
  have nonzero : ∑ ξ ∈ univ.erase 0, (ψ.map R.ofTable.symm).bias ξ ^ 2 ≤ δ ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ _), Law.bias_zero, one_pow]
    exact sub_le_iff_le_add'.2 total
  have := (Law.close_unif_of_sum_bias_sq_le nonzero).map R.ofTable
  rwa [sqrt_sq δ0, unif_map, R.law_ofTable, R.map_ofTable] at this

end RingLPN
