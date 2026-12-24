import ThresholdCircuits.LowerBounds.Division
import Shared.LinearAlgebra.Estimates

/-!
# Two rational approximations

A comparison with a threshold is nearly a quotient if no entry is close to the threshold. And by Newman's approximation,
any function of the signs of a few matrices is nearly a quotient if their entries range over few orders of magnitude.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

variable {n m R r : ℕ} {S : Bits n → Bits n → Prop}

/-- The answer to "is `|P|` at most `τ`, or at least `τ W`?" is close to `1 / (1 + (P² / τ² W) ^ D)`. -/
theorem isNearRatio_compare {P : Bits n → Bits n → ℝ} (rank : LowRank ℝ P R) (hr : R + 1 ≤ 2 ^ r) {τ W : ℝ} (hτ : 0 < τ)
    (hW : 0 < W) {answer : Bits n → Bits n → Bool}
    (gap : ∀ x y, S x y → if answer x y then |P x y| ≤ τ else τ * W ≤ |P x y|)
    (D : ℕ) : IsNearRatio S (fun x y => if answer x y then 1 else 0) (r * 2 * D + 1) (W⁻¹ ^ D) := by
  refine ⟨fun _ _ => 1, _, (LowRank.const _).mono Nat.one_le_two_pow,
    (((((rank.mono (R.le_succ.trans hr)).pow 2).const_mul (τ ^ 2 * W)⁻¹).pow D).add (.const 1)).mono
      (by rw [← pow_mul 2, ← pow_mul]; exact Nat.pow_lt_pow_succ one_lt_two), fun x y hS => ⟨by positivity, ?_⟩⟩
  have gap := gap x y hS
  have nonneg : 0 ≤ ((τ ^ 2 * W)⁻¹ * |P x y| ^ 2) ^ D := by positivity
  dsimp only
  rw [← sq_abs (P x y)]
  split_ifs at gap ⊢
  · have le : ((τ ^ 2 * W)⁻¹ * |P x y| ^ 2) ^ D ≤ ((τ ^ 2 * W)⁻¹ * τ ^ 2) ^ D := by gcongr
    rw [show (τ ^ 2 * W)⁻¹ * τ ^ 2 = W⁻¹ by field_simp] at le
    generalize ((τ ^ 2 * W)⁻¹ * |P x y| ^ 2) ^ D = t at le nonneg
    rw [show 1 / (t + 1) - 1 = -(t / (t + 1)) by field_simp; ring, abs_neg, abs_of_nonneg (by positivity)]
    exact (div_le_self nonneg (by linarith)).trans le
  · have le : ((τ ^ 2 * W)⁻¹ * (τ * W) ^ 2) ^ D ≤ ((τ ^ 2 * W)⁻¹ * |P x y| ^ 2) ^ D := by gcongr
    rw [show (τ ^ 2 * W)⁻¹ * (τ * W) ^ 2 = W by field_simp] at le
    rw [sub_zero, abs_of_nonneg (by positivity), one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by linarith)

/-- Newman's polynomial. -/
def newman (w : ℕ) (t : ℝ) : ℝ := ∏ j ∈ range (w + 1), (t + 2 ^ j) ^ 2

theorem newman_nonneg (w : ℕ) (t : ℝ) : 0 ≤ newman w t := prod_nonneg fun _ _ => sq_nonneg _

/-- Between `1` and `2 ^ w`, some power of 2 is close to `t`, and its factor is much smaller at `-t`. -/
theorem newman_neg_le {w : ℕ} {t : ℝ} (one : 1 ≤ t) (le : t ≤ 2 ^ w) : newman w (-t) ≤ 1 / 2 * newman w t := by
  obtain ⟨j, lower, upper⟩ := exists_nat_pow_near one one_lt_two
  have mem : j ∈ range (w + 1) :=
    mem_range.2 (Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ one_lt_two).1 (lower.trans le)))
  rw [newman, newman, ← mul_prod_erase _ _ mem, ← mul_prod_erase _ _ mem, ← mul_assoc]
  rw [pow_succ] at upper
  refine mul_le_mul (by nlinarith) (prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_)
    (prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
  linarith [mul_pos (one_pos.trans_le one) (pow_pos two_pos i : (0 : ℝ) < 2 ^ i)]

/-- If independent bits are each wrong with odds at most `δ`, a bounded function of them is nearly right on average. -/
theorem abs_mean_sub_le {q : Fin m → Bool → ℝ} {right : Fin m → Bool} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (nonneg : ∀ i b, 0 ≤ q i b) (pos : ∀ i, 0 < q i (right i)) (odds : ∀ i, q i (!right i) ≤ δ * q i (right i))
    {vote : (Fin m → Bool) → ℝ} (bounded : ∀ σ, |vote σ| ≤ 1) :
    ∑ σ : Fin m → Bool, ∏ i, q i (σ i) ≠ 0 ∧
      |(∑ σ, vote σ * ∏ i, q i (σ i)) / (∑ σ : Fin m → Bool, ∏ i, q i (σ i)) - vote right| ≤ 2 * m * δ := by
  have most : (1 - δ) ^ m * ∑ σ : Fin m → Bool, ∏ i, q i (σ i) ≤ ∏ i, q i (right i) := by
    rw [← Fintype.prod_sum q, show (1 - δ) ^ m = ∏ _i : Fin m, (1 - δ) by simp, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (by linarith) (sum_nonneg fun _ _ => nonneg _ _)) fun i _ => ?_
    rw [show ∑ b, q i b = q i (right i) + q i (!right i) by cases right i <;> simp [add_comm]]
    linarith [odds i, mul_nonneg hδ (nonneg i (!right i))]
  have weights (σ : Fin m → Bool) : 0 ≤ ∏ i, q i (σ i) := prod_nonneg fun _ _ => nonneg _ _
  have total : 0 < ∑ σ : Fin m → Bool, ∏ i, q i (σ i) :=
    (prod_pos fun i _ => pos i).trans_le (single_le_sum (fun σ _ => weights σ) (mem_univ right))
  refine ⟨total.ne', ?_⟩
  rw [div_sub' total.ne', abs_div, abs_of_pos total, div_le_iff₀ total, sum_mul, ← sum_sub_distrib]
  calc _ ≤ ∑ σ : Fin m → Bool, (2 * ∏ i, q i (σ i) - if σ = right then 2 * ∏ i, q i (σ i) else 0) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        rw [mul_comm _ (vote right), ← sub_mul, abs_mul, abs_of_nonneg (weights σ)]
        split_ifs with h
        · simp [h]
        · rw [sub_zero]
          exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (vote σ) (vote right), bounded σ, bounded right])
            (weights σ)
    _ ≤ _ := by
        rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum]
        linarith [mul_le_mul_of_nonneg_right (Real.one_sub_mul_le_one_sub_pow (hδ'.trans one_le_two) m) total.le]

/-- A function of the signs of `m` matrices, whose entries are between `1` and `2 ^ w` in absolute value, is nearly a
quotient. -/
theorem isNearRatio_signs {P : Fin m → Bits n → Bits n → ℝ} (rank : ∀ i, LowRank ℝ (P i) R) (hr : R + 1 ≤ 2 ^ r) {w : ℕ}
    {vote : (Fin m → Bool) → ℝ} (bounded : ∀ σ, |vote σ| ≤ 1) {φ : Bits n → Bits n → ℝ}
    (h : ∀ x y, S x y → φ x y = vote (fun i => 0 < P i x y) ∧ ∀ i, 1 ≤ |P i x y| ∧ |P i x y| ≤ 2 ^ w) (d : ℕ) :
    IsNearRatio S φ (m + r * 2 * (w + 1) * d * m) (2 * m * (1 / 2) ^ d) := by
  have weight (σ : Fin m → Bool) := LowRank.prod univ fun i => (LowRank.prod (range (w + 1)) fun j =>
    ((((rank i).const_mul (if σ i then 1 else -1)).add (.const (2 ^ j))).mono hr).pow 2).pow d
  refine ⟨_, _, (LowRank.sum univ fun σ => (weight σ).const_mul (vote σ)).mono (by simp [pow_add 2 m, pow_mul]),
    (LowRank.sum univ weight).mono (by simp [pow_add 2 m, pow_mul]), fun x y hS => ?_⟩
  obtain ⟨eq, size⟩ := h x y hS
  have right (t : ℝ) : (if decide (0 < t) then 1 else -1) * t = |t| := by
    by_cases h : 0 < t
    exacts [by simp [h, abs_of_pos h], by simp [h, abs_of_nonpos (not_lt.1 h)]]
  have wrong (t : ℝ) : (if !decide (0 < t) then 1 else -1) * t = -|t| := by
    rw [← right]; cases decide (0 < t) <;> simp
  rw [eq]
  refine abs_mean_sub_le (q := fun i b => newman w ((if b then 1 else -1) * P i x y) ^ d) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (fun _ _ => pow_nonneg (newman_nonneg _ _) _) (fun i => ?_)
      (fun i => ?_) bounded
  · simp only [right]
    exact pow_pos (prod_pos fun _ _ => by positivity) _
  · simp only [right, wrong, ← mul_pow]
    exact pow_le_pow_left₀ (newman_nonneg _ _) (newman_neg_le (size i).1 (size i).2) _

end ThresholdCircuits.LowerBounds
