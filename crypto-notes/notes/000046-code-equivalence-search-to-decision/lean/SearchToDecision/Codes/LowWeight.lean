import SearchToDecision.Codes.Monomial
import Shared.Probability.RandomLinear
import Shared.LinearAlgebra.Estimates

/-!
# Vectors of low weight

There are few of them, so a random code contains none.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ρ] [Fintype ι]

/-- At most one entry of `v` in `g` is nonzero. -/
def LowWeight (g : ℕ) (v : ι → F) : Prop := g * hammingNorm v ≤ card ι

variable (F ι) in
/-- The number of vectors of low weight. -/
def lowWeightCount (g : ℕ) : ℕ := Nat.card {v : ι → F // LowWeight g v}

theorem sum_pow_hammingNorm_le [DecidableEq ι] {x : ℝ} (hx : 0 ≤ x) :
    ∑ v : ι → F, x ^ hammingNorm v ≤ (1 + card F * x) ^ card ι := by
  have entry : ∑ a : F, x ^ (if a = 0 then 0 else 1) ≤ 1 + card F * x :=
    calc ∑ a : F, x ^ (if a = 0 then 0 else 1)
        ≤ ∑ a : F, ((if a = 0 then 1 else 0) + x) := Finset.sum_le_sum fun a _ => by split_ifs <;> simp [hx]
      _ = 1 + card F * x := by simp [Finset.sum_add_distrib]
  calc ∑ v : ι → F, x ^ hammingNorm v
      = ∏ _i : ι, ∑ a : F, x ^ (if a = 0 then 0 else 1) := by
        rw [Fintype.prod_sum]
        simp only [hammingNorm_eq_sum, Finset.prod_pow_eq_pow_sum]
    _ ≤ (1 + card F * x) ^ card ι := by grw [Finset.prod_const, Finset.card_univ, entry]

/-- Each vector of low weight contributes at least `x^(N/g)` to the weight enumerator. -/
theorem lowWeightCount_mul_le {g : ℕ} (hg : 0 < g) {x : ℝ} (x_nonneg : 0 ≤ x) (x_le : x ≤ 1) :
    lowWeightCount F ι g * x ^ (card ι / g) ≤ (1 + card F * x) ^ card ι := by
  classical
  calc lowWeightCount F ι g * x ^ (card ι / g)
      = ∑ v : ι → F, if LowWeight g v then x ^ (card ι / g) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, lowWeightCount, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
    _ ≤ ∑ v : ι → F, x ^ hammingNorm v := Finset.sum_le_sum fun v _ => by
        split_ifs with low
        · exact pow_le_pow_of_le_one x_nonneg x_le ((Nat.le_div_iff_mul_le hg).2 ((Nat.mul_comm ..).trans_le low))
        · positivity
    _ ≤ _ := sum_pow_hammingNorm_le x_nonneg

variable (F) in
/-- For a large constant `g`, there are at most `2^(N/b)` vectors of low weight. -/
theorem lowWeightCount_pow_le (b : ℕ) :
    ∀ᶠ g in Filter.atTop, ∀ (ι : Type) [Fintype ι], lowWeightCount F ι g ^ b ≤ 2 ^ card ι := by
  -- Evaluate the weight enumerator at a small power of 1/2.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (1 + card F * ((2 : ℝ) ^ j)⁻¹) ^ (2 * b) ≤ 2 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((2 * b : ℕ) * card F / Real.log 2) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ (Real.log_pos one_lt_two)] at hj
    refine ⟨j, (Real.one_add_pow_le_exp_mul (le_trans (b := 0) (by norm_num) (by positivity)) _).trans ?_⟩
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log two_pos)
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [Filter.eventually_gt_atTop (j * (2 * b))] with g hg ι _
  have count := lowWeightCount_mul_le (F := F) (ι := ι) (g := g) (by omega) (x := ((2 : ℝ) ^ j)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at count
  have exponent : j * (2 * b) * (card ι / g) ≤ card ι := (Nat.mul_le_mul_right _ hg.le).trans (Nat.mul_div_le _ _)
  have squared : ((lowWeightCount F ι g : ℝ) ^ b) ^ 2 ≤ (2 ^ card ι) ^ 2 :=
    calc ((lowWeightCount F ι g : ℝ) ^ b) ^ 2
        = (lowWeightCount F ι g : ℝ) ^ (2 * b) := (pow_mul' ..).symm
      _ ≤ ((1 + card F * ((2 : ℝ) ^ j)⁻¹) ^ card ι * (2 ^ j) ^ (card ι / g)) ^ (2 * b) := by gcongr
      _ = ((1 + card F * ((2 : ℝ) ^ j)⁻¹) ^ (2 * b)) ^ card ι * 2 ^ (j * (2 * b) * (card ι / g)) := by
        rw [mul_pow, pow_right_comm _ (card ι), pow_right_comm _ (card ι / g), ← pow_mul 2, ← pow_mul 2]
      _ ≤ 2 ^ card ι * 2 ^ card ι := by gcongr; exact one_le_two
      _ = (2 ^ card ι) ^ 2 := (sq _).symm
  exact_mod_cast le_of_pow_le_pow_left₀ two_ne_zero (by positivity) squared

theorem pr_lowWeight_word_le (g : ℕ) : ℙ[Y : Matrix ρ ι F, ∃ u ≠ 0, LowWeight g (u ᵥ* Y)] ≤
    lowWeightCount F ι g * ((card F : ℝ) ^ card ρ / (card F : ℝ) ^ card ι) := by
  classical
  have word (u : ρ → F) :
      ℙ[Y : Matrix ρ ι F, u ≠ 0 ∧ LowWeight g (u ᵥ* Y)] ≤ lowWeightCount F ι g / (card F : ℝ) ^ card ι := by
    by_cases hu : u = 0
    · rw [Law.pr_eq_zero _ fun _ h => h.1 hu]
      positivity
    · refine (Law.pr_mono _ fun _ h => h.2).trans_eq ?_
      rw [pr_unif_comp (law_vecMul hu) (LowWeight g), pr_unif', Nat.card_eq_fintype_card (α := ι → F), Fintype.card_fun,
        Nat.cast_pow, lowWeightCount]
  refine (Law.pr_exists_le_card_mul_const _ word).trans_eq ?_
  rw [Fintype.card_fun, Nat.cast_pow]
  ring

end SearchToDecision
