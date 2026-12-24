import OrDegree.AnyFunction.ManyBlocks
import OrDegree.AnyFunction.FewBlocks
import OrDegree.AnyFunction.Addressing
import Shared.LinearAlgebra.GrowthTactic

/-!
# Corollary 1.3: the least probabilistic degree of a function of `n` variables

The paper cites Srinivasan and Venkitesh for the reduction of this question to the probabilistic degree of OR. Here the
corollary is proved directly from Theorem 1.2 and the classical construction.

If `f` has block sensitivity `s` and probabilistic degree `d`, then `log n = O(d log s)` (`FewBlocks`),
and by Theorem 1.2, `log s = O(d (log log n)²)` (`ManyBlocks`). So `d = Ω(√(log n) / log log n)`. An addressing function has
`d = O(√(log n))` (`Addressing`).
-/

namespace OrDegree

open Real Filter

variable (F : Type*) [Field F]

theorem logb_add_two_le (s : ℕ) : logb 2 (s + 2) ≤ logb 2 s + 2 := by
  obtain rfl | pos := s.eq_zero_or_pos
  · simp
  have one : (1 : ℝ) ≤ s := mod_cast pos
  calc logb 2 (s + 2) ≤ logb 2 (s * 2 ^ 2) := logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    _ = _ := by rw [logb_mul (by linarith) (by norm_num), logb_two_two_pow, Nat.cast_ofNat]

theorem logb_le_of_le_pow {n b e : ℕ} (pos : 0 < n) (h : n ≤ b ^ e) : logb 2 n ≤ e * logb 2 b := by
  rw [← logb_pow]
  exact logb_le_logb_of_le one_lt_two (mod_cast pos) (mod_cast h)

/-- The two bounds together. The parameter `t` is about `log log n`. -/
theorem sqrt_logb_le_pdeg [CharZero F] {n s t : ℕ} (pos : 0 < n) (hs : n < 2 ^ s) (ht : 256 * s < 2 ^ t)
    {f : (Fin n → Bool) → Bool} (hf : DependsOnAll f) : √(logb 2 n) ≤ 21000 * t * (pdeg F (1 / 3) f + 1) := by
  have s_pos : s ≠ 0 := by rintro rfl; omega
  have t_pos : t ≠ 0 := by rintro rfl; omega
  have one : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero t_pos))
  have few := logb_le_of_le_pow pos ((Fintype.card_fin n).ge.trans (card_le_of_dependsOnAll F hf))
  have many := logb_blockSensitivity_le F f (by rwa [Fintype.card_fin]) ht
  generalize pdeg F (1 / 3) f = d, blockSensitivity f = b at *
  push_cast at few many
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc logb 2 n ≤ 432 * (d + 1) * logb 2 (b + 2) := few
    _ ≤ 432 * (d + 1) * (950400 * t ^ 2 * (d + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [logb_add_two_le b]
    _ ≤ _ := by linarith [sq_nonneg (t * (d + 1) : ℝ)]

/-- A function that depends on all of its `n` variables has degree `Ω(√(log n) / log log n)`. -/
theorem eventually_sqrt_div_le_pdeg [CharZero F] : ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool, DependsOnAll f →
    √(logb 2 n) / logb 2 (logb 2 n) / 84000 ≤ pdeg F (1 / 3) f := by
  have large : ∀ᶠ n : ℕ in atTop, 42000 * (Nat.log 2 (256 * (Nat.log 2 n + 1)) + 1 : ℕ) ≤ √(logb 2 n) ∧
      (Nat.log 2 (256 * (Nat.log 2 n + 1)) + 1 : ℕ) ≤ 2 * logb 2 (logb 2 n) := by growth
  filter_upwards [large, eventually_gt_atTop 0] with n large pos f hf
  have bound := sqrt_logb_le_pdeg F pos (Nat.lt_pow_succ_log_self one_lt_two _) (Nat.lt_pow_succ_log_self one_lt_two _) hf
  have t_pos : (0 : ℝ) < (Nat.log 2 (256 * (Nat.log 2 n + 1)) + 1 : ℕ) := Nat.cast_pos.2 (Nat.add_one_pos _)
  rw [div_div, div_le_iff₀ (by linarith [large.2])]
  linarith [large.1, mul_le_mul_of_nonneg_left large.2 (pdeg F (1 / 3) f).cast_nonneg]

/-- Some function that depends on all of its `n` variables has degree `O(√(log n))`. -/
theorem eventually_exists_pdeg_le_sqrt : ∀ᶠ n : ℕ in atTop,
    ∃ f : (Fin n → Bool) → Bool, DependsOnAll f ∧ pdeg F (1 / 3) f ≤ 50 * √(logb 2 n) := by
  have large : ∀ᶠ n : ℕ in atTop, 2 * (Nat.sqrt (Nat.log 2 n) + 1) ≤ Nat.log 2 n ∧
      (49 * (Nat.sqrt (Nat.log 2 n) + 1) + 1 : ℕ) ≤ 50 * √(logb 2 n) := by growth
  filter_upwards [large, eventually_gt_atTop 0] with n large pos
  set r := Nat.sqrt (Nat.log 2 n) + 1
  have room : r * 2 ^ r < n :=
    calc r * 2 ^ r < 2 ^ r * 2 ^ r := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (2 * r) := by rw [two_mul, pow_add 2 r r]
      _ ≤ n := Nat.pow_le_of_le_log pos.ne' large.1
  have fits : n ≤ 2 ^ (r * r) := (Nat.lt_pow_of_log_lt one_lt_two (Nat.lt_succ_sqrt _)).le
  obtain ⟨f, hf, low⟩ := exists_dependsOnAll_pdeg_le F room fits
  exact ⟨f, hf, (Nat.cast_le.2 low).trans large.2⟩

/-- **Corollary 1.3, lower bound.** -/
theorem eventually_le_pdeg [CharZero F] {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    ∀ f : (Fin n → Bool) → Bool, DependsOnAll f → logb 2 n ^ (1 / 2 - δ) ≤ pdeg F (1 / 3) f := by
  have large : ∀ᶠ n : ℕ in atTop, logb 2 n ^ (1 / 2 - δ) ≤ √(logb 2 n) / logb 2 (logb 2 n) / 84000 := by growth
  filter_upwards [large, eventually_sqrt_div_le_pdeg F] with n large bound f hf using large.trans (bound f hf)

/-- **Corollary 1.3, upper bound.** -/
theorem eventually_exists_pdeg_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    ∃ f : (Fin n → Bool) → Bool, DependsOnAll f ∧ pdeg F (1 / 3) f ≤ logb 2 n ^ (1 / 2 + δ) := by
  have large : ∀ᶠ n : ℕ in atTop, 50 * √(logb 2 n) ≤ logb 2 n ^ (1 / 2 + δ) := by growth
  filter_upwards [large, eventually_exists_pdeg_le_sqrt F] with n large ⟨f, hf, low⟩ using ⟨f, hf, low.trans large⟩

end OrDegree
