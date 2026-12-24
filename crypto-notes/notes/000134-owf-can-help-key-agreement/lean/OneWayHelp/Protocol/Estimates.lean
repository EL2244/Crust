import OneWayHelp.Definitions.Helper
import Shared.LinearAlgebra.Estimates

/-! # The arithmetic of part (a) -/

noncomputable section
namespace OneWayHelp
open Filter

/-- Some step of a sequence is at least as large as the average step. -/
theorem exists_large_step (a : ℕ → ℝ) (n : ℕ) [NeZero n] : ∃ i : Fin n, a n - a 0 ≤ n * (a (i + 1) - a i) := by
  obtain ⟨i, mem, le⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (NeZero.ne n))
    (f := fun _ => a n - a 0) (g := fun i => n * (a (i + 1) - a i))
    (by rw [← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  exact ⟨⟨i, Finset.mem_range.1 mem⟩, le⟩

/-- A table has at least one cell. -/
theorem Param.one_le_cells (κ : Param) : (1 : ℝ) ≤ (κ.val : ℝ) ^ 8 := one_le_pow₀ (Nat.one_le_cast.2 NeZero.one_le)

namespace Basic

/-- The error of `κ⁹` copies. -/
theorem copies_error_le (κ : Param) {ℓ : ℕ} (le : ℓ ^ 2 ≤ κ.val) :
    (κ.val ^ 9 : ℕ) * (1 / 2 ^ (κ.val / 2) : ℝ) ≤ 1 / 2 ^ (ℓ + 10) := by
  obtain ⟨_, j, hj, rfl⟩ := κ
  have linear (j : ℕ) (hj : 10 ≤ j) : 100 * j ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => omega
  have := linear j hj
  have root : 4 * ℓ ≤ 2 ^ j := by
    rcases le_or_gt 4 ℓ with h | h
    · exact (Nat.mul_le_mul_right ℓ h).trans (pow_two ℓ ▸ le)
    · omega
  have key : (2 ^ j) ^ 9 * 2 ^ (ℓ + 10) ≤ 2 ^ (2 ^ j / 2) := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast key

/-- What amplification with `M` tries loses of an eavesdropper's success probability. -/
def slack (κ : Param) (M : ℕ) : ℝ := (1 - 1 / (10 * (κ.val : ℝ) ^ 8)) ^ κ.val ^ 9 + (κ.val : ℝ) ^ 9 / M

/-- With enough tries, it loses at most half of any inverse polynomial. -/
theorem slack_le (d : ℕ) : ∀ᶠ ℓ : ℕ in atTop, ∀ (κ : Param) (M : ℕ), ℓ ≤ κ.val → 4 * κ.val ^ 9 * ℓ ^ d < M →
    slack κ M * (ℓ : ℝ) ^ d ≤ 1 / 2 := by
  have decay := (tendsto_pow_const_mul_const_pow_of_lt_one d (Real.exp_pos (-1 / 10)).le
    (Real.exp_lt_one_iff.2 (by norm_num))).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [decay] with ℓ small κ M le tries
  have cells := κ.one_le_cells
  have first : (1 - 1 / (10 * (κ.val : ℝ) ^ 8)) ^ κ.val ^ 9 ≤ Real.exp (-1 / 10) ^ ℓ := by
    have tenth : (κ.val : ℝ) ^ 9 * (1 / (10 * (κ.val : ℝ) ^ 8)) = κ.val / 10 := by field_simp
    refine (Real.one_sub_pow_le_exp_neg_mul (div_le_one_of_le₀ (by linarith) (by linarith)) _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow, tenth]
    linarith [(Nat.cast_le (α := ℝ)).2 le]
  have second : (κ.val : ℝ) ^ 9 / M * (ℓ : ℝ) ^ d ≤ 1 / 4 := by
    have : 4 * (κ.val : ℝ) ^ 9 * (ℓ : ℝ) ^ d < M := by exact_mod_cast tries
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2 (Nat.zero_lt_of_lt tries))]
    linarith
  rw [slack, add_mul]
  linarith [mul_le_mul_of_nonneg_right first (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ d)]

/-- Suppose that at each large length where one adversary succeeds, one of two others does. Either the last of these
succeeds infinitely often, or the other succeeds at almost all the lengths where the first does. -/
theorem violated_or {s : Security} {u v w : ℕ → ℝ} {d d' k : ℕ} (hk : k ≠ 0) (h : s.Violated u d)
    (imp : ∀ᶠ ℓ : ℕ in atTop, 1 / (ℓ : ℝ) ^ d ≤ u ℓ → 2 * (1 / (ℓ : ℝ) ^ d') ≤ v ℓ + w (ℓ ^ k)) :
    s.Violated v d' ∨ Security.ordinary.Violated w d' := by
  refine or_iff_not_imp_right.2 fun rare => ?_
  obtain ⟨N, rare⟩ := eventually_atTop.1 (not_frequently.1 rare)
  have follows : ∀ᶠ ℓ : ℕ in atTop, 1 / (ℓ : ℝ) ^ d ≤ u ℓ → 1 / (ℓ : ℝ) ^ d' ≤ v ℓ := by
    filter_upwards [imp, eventually_gt_atTop N] with ℓ imp large succeeds
    have le := Nat.le_self_pow hk ℓ
    have pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 (by omega)
    have : 1 / ((ℓ ^ k : ℕ) : ℝ) ^ d' ≤ 1 / (ℓ : ℝ) ^ d' :=
      one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_left₀ pos.le (Nat.cast_le.2 le) _)
    linarith [imp succeeds, not_le.1 (rare (ℓ ^ k) (by omega))]
  cases s
  exacts [Frequently.mp h follows, Eventually.mp h follows]

end OneWayHelp.Basic
