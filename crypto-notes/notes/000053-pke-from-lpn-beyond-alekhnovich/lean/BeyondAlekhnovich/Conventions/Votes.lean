import BeyondAlekhnovich.Conventions.RareErrors
import Shared.Complexity.Circuit.Majority

/-!
# Decryption by majority

Twice in the proof a bit is encrypted by several LPN samples and recovered by a vote.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Finset

variable {N : ℕ} {η : ℝ}

/-- A minority of errors does no harm. -/
theorem majority_eq {e : Fin N → F2} (h : ¬N ≤ 2 * #{t | e t ≠ 0}) (s : F2) : (majority fun t => e t + s) = s := by
  by_contra wrong
  have outvoted := card_le_of_majority_ne wrong
  have total := card_filter_add_card_filter_not (s := univ) fun t => e t = 0
  simp only [add_eq_right, ne_eq, card_univ, Fintype.card_fin] at h outvoted total
  omega

theorem pr_half_wrong_le (hη : 0 ≤ η) :
    ((bernoulliBits (Fin N) η).pr fun e => N ≤ 2 * #{t | e t ≠ 0}) ≤ 2 ^ N * η ^ ((N + 1) / 2) :=
  le_trans (Law.pr_mono _ fun e h => by omega) <| (pr_many_le_choose (pr_error_le hη) univ ((N + 1) / 2)).trans <|
    mul_le_mul_of_nonneg_right (by rw [card_univ, Fintype.card_fin]; exact_mod_cast Nat.choose_le_two_pow ..) (by positivity)

theorem pr_half_wrong_le_inv_two_pow (hη : 0 ≤ η) (small : η ≤ 1 / 16) :
    ((bernoulliBits (Fin N) η).pr fun e => N ≤ 2 * #{t | e t ≠ 0}) ≤ 1 / 2 ^ N :=
  calc _ ≤ 2 ^ N * η ^ ((N + 1) / 2) := pr_half_wrong_le hη
    _ ≤ 2 ^ N * ((1 / 4) ^ 2) ^ ((N + 1) / 2) := by gcongr; linarith
    _ ≤ 2 ^ N * (1 / 4) ^ N := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    _ = 1 / 2 ^ N := by rw [← mul_pow, ← one_div_pow]; norm_num

end BeyondAlekhnovich
