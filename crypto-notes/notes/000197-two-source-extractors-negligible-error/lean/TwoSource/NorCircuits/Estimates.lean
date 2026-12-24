import TwoSource.NorCircuits.Circuit
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Binomial

/-!
# The numbers that go with each height, and what the hypothesis (Parameters) says about them
-/

noncomputable section

namespace TwoSource.NorCircuit.Parameters

open Finset Real

variable (P : Parameters) {i N : ℕ}

/-- The relative error in the mean of a node of height `i`. It grows by the factor `g` at each layer. -/
def η (i : ℕ) : ℝ := P.g ^ i / P.t

/-- The number of nodes of height `i` that can meet in one product. It grows by the factor `g` on the way down. -/
def T (i : ℕ) : ℕ := P.M * P.g ^ (P.H - i)

/-- The error for a product of nodes of height `i`. -/
def δ (i : ℕ) : ℝ := 2⁻¹ ^ (P.g * P.T i)

theorem le_g : 25 ≤ P.g := by
  by_contra h
  have := ((Nat.pow_le_pow_left P.balanced.three_le 16).trans P.g_ge).trans
    (Nat.pow_le_pow_right two_pos (not_le.1 h).le)
  norm_num at this

theorem le_g_real : (25 : ℝ) ≤ P.g := by exact_mod_cast P.le_g

theorem T_pos (i : ℕ) : 0 < P.T i := Nat.mul_pos P.M_pos (Nat.pow_pos (by have := P.le_g; omega))

theorem T_zero_le : P.T 0 ≤ P.t := P.t_ge

theorem T_top : P.T P.H = P.M := by simp [T]

theorem T_eq (hi : i < P.H) : P.T i = P.g * P.T (i + 1) := by
  rw [T, T, show P.H - i = P.H - (i + 1) + 1 by omega]
  ring

theorem t_pos : (0 : ℝ) < P.t := by exact_mod_cast (P.T_pos 0).trans_le P.T_zero_le

theorem η_succ (i : ℕ) : P.η (i + 1) = P.g * P.η i := by rw [η, η]; ring

theorem le_η (i : ℕ) : 1 / (P.t : ℝ) ≤ P.η i :=
  div_le_div_of_nonneg_right (one_le_pow₀ (by linarith [P.le_g_real])) P.t_pos.le

theorem η_pos (i : ℕ) : 0 < P.η i := (one_div_pos.2 P.t_pos).trans_le (P.le_η i)

theorem M_mul_η_le (hi : i ≤ P.H) : P.M * P.η i ≤ 1 := by
  rw [η, ← mul_div_assoc, div_le_one P.t_pos]
  exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := P.le_g; omega) hi)).trans P.t_ge

theorem η_le_one (hi : i ≤ P.H) : P.η i ≤ 1 :=
  (le_mul_of_one_le_left (P.η_pos i).le (by exact_mod_cast P.M_pos)).trans (P.M_mul_η_le hi)

theorem η_le_succ (i : ℕ) : 25 * P.η i ≤ P.η (i + 1) :=
  (mul_le_mul_of_nonneg_right P.le_g_real (P.η_pos i).le).trans (P.η_succ i).ge

theorem p_le_half : P.p ≤ 1 / 2 := by
  linarith [P.balanced.p_le, P.le_η 0, P.η_le_succ 0, P.η_le_one (i := 0 + 1) P.H_pos]

/-- Few children of a gate are 1: on average `p W ≤ ln W` of them, which is far below `g`. -/
theorem few_ones : P.p * P.W ≤ P.g / 20 := by
  have hW : (3 : ℝ) ≤ P.W := by exact_mod_cast P.balanced.three_le
  rcases le_total (P.p * P.W) 1 with small | large
  · linarith [P.le_g_real]
  have rare : log P.p ≤ -(P.W * P.p) := (log_le_iff_le_exp P.balanced.p_pos).2
    (P.balanced.gate_ge.trans (one_sub_pow_le_exp_neg_mul (by linarith [P.p_le_half]) _))
  have product := log_nonneg large
  have wide : log ((P.W : ℝ) ^ 16) ≤ log (2 ^ P.g) := log_le_log (by positivity) (by exact_mod_cast P.g_ge)
  have two : log 2 ≤ 3 / 4 := log_two_lt_d9.le.trans (by norm_num)
  rw [log_mul P.balanced.p_pos.ne' (by positivity)] at product
  rw [log_pow, log_pow] at wide
  push_cast at wide
  linarith [mul_le_mul_of_nonneg_left two P.g.cast_nonneg, P.le_g_real]

/-! ## One step of the expansion

The `T (i + 1)` gates of a product have `N ≤ W T (i + 1)` children, and we expand up to degree `T i`. -/

/-- The expansion has few terms. -/
theorem few_terms (hi : i < P.H) (hN : N ≤ P.T (i + 1) * P.W) : ∑ k ∈ range (P.T i + 1), N.choose k ≤ P.W ^ P.T i := by
  have three : 3 * max N (P.T i) ≤ P.W * P.T i := by
    have := P.le_g
    have := P.balanced.three_le
    rcases max_choice N (P.T i) with e | e <;> rw [e]
    · rw [P.T_eq hi]; nlinarith [Nat.mul_le_mul_right (P.T (i + 1) * P.W) P.le_g]
    · exact Nat.mul_le_mul_right _ this
  have base : exp 1 * (max N (P.T i) : ℕ) / P.T i ≤ P.W := by
    rw [div_le_iff₀ (by exact_mod_cast P.T_pos i)]
    exact (mul_le_mul_of_nonneg_right exp_one_lt_three.le (Nat.cast_nonneg _)).trans (by exact_mod_cast three)
  refine (sum_le_sum fun k _ => Nat.choose_le_choose k (le_max_left N (P.T i))).trans ?_
  exact_mod_cast (Nat.sum_choose_le_exp_mul_div_pow (le_max_right N (P.T i))).trans
    (pow_le_pow_left₀ (by positivity) base _)

/-- It is unlikely that `T i` independent children are 1 together. -/
theorem small_tail (hi : i < P.H) (hN : N ≤ P.T (i + 1) * P.W) :
    N.choose (P.T i) * (2 * P.p) ^ P.T i ≤ 3⁻¹ ^ P.T i := by
  have pos := P.balanced.p_pos
  have ones : N * P.p ≤ P.T i / 20 := by
    have hN' : (N : ℝ) ≤ P.T (i + 1) * P.W := by exact_mod_cast hN
    rw [P.T_eq hi, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hN' pos.le, mul_le_mul_of_nonneg_left P.few_ones (P.T (i + 1)).cast_nonneg]
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow _ _) (by positivity)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast P.T_pos i)]
  linarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (mul_nonneg N.cast_nonneg pos.le),
    (P.T i).cast_nonneg (α := ℝ)]

/-- The errors of all the terms, together with the tail, are within what the next height allows. -/
theorem errors_add_up (hi : i < P.H) (hN : N ≤ P.T (i + 1) * P.W) :
    (∑ k ∈ range (P.T i + 1), N.choose k : ℕ) * P.δ i + 2 * 3⁻¹ ^ P.T i ≤ P.δ (i + 1) := by
  have base : (P.W : ℝ) * 2⁻¹ ^ P.g ≤ 3⁻¹ := by
    have hW := P.balanced.three_le
    have : 3 * P.W ≤ 2 ^ P.g :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 16)).trans P.g_ge)
    have : (3 : ℝ) * P.W ≤ 2 ^ P.g := by exact_mod_cast this
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have terms : (∑ k ∈ range (P.T i + 1), N.choose k : ℕ) * P.δ i ≤ 3⁻¹ ^ P.T i :=
    calc _ ≤ (P.W : ℝ) ^ P.T i * P.δ i :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast P.few_terms hi hN) (by unfold δ; positivity)
      _ = ((P.W : ℝ) * 2⁻¹ ^ P.g) ^ P.T i := by rw [δ, pow_mul, mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) base _
  obtain ⟨a, ha⟩ : ∃ a, P.T i = 3 + a :=
    Nat.exists_eq_add_of_le (by rw [P.T_eq hi]; nlinarith [P.le_g, P.T_pos (i + 1)])
  have thrice : 3 * (3⁻¹ : ℝ) ^ P.T i ≤ P.δ (i + 1) := by
    have : (3⁻¹ : ℝ) ^ a ≤ 2⁻¹ ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
    rw [δ, ← P.T_eq hi, ha, pow_add, pow_add, ← mul_assoc]
    exact mul_le_mul (by norm_num) this (by positivity) (by positivity)
  linarith

end TwoSource.NorCircuit.Parameters
