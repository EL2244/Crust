import SearchToDecision.Main
import SearchToDecision.Sanity
import Shared.Cryptography.Spaces

/-!
# The theorems apply to a concrete field

Here is Corollary 1.3 for the field and the rate of LESS, with field elements written in binary, and Theorem 2.1 at the smallest
length of LESS (Section 4).
-/

noncomputable section
namespace SearchToDecision
open Complexity Cryptography

local instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩

theorem same_assumption_mod_127 : SearchIsHard (ZMod 127) (1 / 2) (99 / 100) ↔ DecisionIsHard (ZMod 127) (1 / 2) :=
  (same_assumption (ZMod 127) (by rw [ZMod.card]; norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

/-- To solve at length 252, ten guessed columns or fewer promise nothing, twelve promise 0.19, and fourteen promise 0.99. -/
theorem shortSuccess_mod_127 : (∀ t ≤ 5, ∀ ε, 0 < ε → ε ≤ 1 → shortSuccess 127 (251 - 2 * t) t ε < 0) ∧
    (∀ ε, 0 < ε → ε ≤ 1 → shortSuccess 127 239 6 ε < 0.2) ∧
    0.19 < shortSuccess 127 239 6 0.9999 ∧ 0.99 < shortSuccess 127 237 7 0.99 := by
  have small (n : ℕ) (long : 237 ≤ n) : Real.exp (-n) ≤ 1 / 10 ^ 9 := by
    have length : (237 : ℝ) ≤ n := Nat.ofNat_le_cast.2 long
    grw [Real.exp_neg, ← Real.pow_div_factorial_le_exp n n.cast_nonneg 5, ← length]
    norm_num [Nat.factorial]
  have best (n t : ℕ) {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1) : shortSuccess 127 n t ε ≤ 1 - 1024 * (n + 1) ^ 4 / 127 ^ t := by
    have : 1024 * ((n : ℝ) + 1) ^ 4 / 127 ^ t ≤ 1024 * (n + 1) ^ 4 / (127 ^ t * ε ^ 2) := by
      gcongr
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ pos.le le)
    have : (0 : ℝ) ≤ 2 / 127 ^ ((n + 1) / 2 - t) := by positivity
    have : 0 ≤ 2 * ((n : ℝ) + 1) ^ 2 * Real.exp (-n) := by positivity
    rw [shortSuccess]
    linarith
  refine ⟨fun t few ε pos le => (best _ t pos le).trans_lt ?_, fun ε pos le => (best _ _ pos le).trans_lt (by norm_num), ?_⟩
  · interval_cases t <;> norm_num
  have h₃ := small 239 (by omega)
  have h₄ := small 237 le_rfl
  simp only [shortSuccess]
  norm_num at *
  constructor <;> linarith

/-- The hypotheses of Theorem 2.1 can be met at these two lengths and advantages. -/
theorem short_hypotheses_mod_127 {n : ℕ} (length : n = 237 ∨ n = 239) :
    8 / (Fintype.card (ZMod 127) : ℝ) ^ ((n + 1) / 2 / 2) ≤ 0.99 ∧ ∃ S, Distinguishable (ZMod 127) n (n / 2) S 0.9999 := by
  refine ⟨by rw [ZMod.card]; rcases length with rfl | rfl <;> norm_num, ?_⟩
  obtain ⟨S, solvable⟩ := exists_solvable (ZMod 127) (Nat.div_le_self n 2)
  refine ⟨_, (solvable.distinguishable (Nat.div_le_self n 2) S.cast_nonneg).mono le_rfl ?_⟩
  have rare : coincidence (ZMod 127) n (n / 2) ≤ 1 / 2 ^ 14 := by
    refine (coincidence_le (Nat.div_le_self n 2)).trans ?_
    rw [ZMod.card, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc _ ≤ ((2 : ℝ) ^ 15) ^ n * 2 ^ 14 := by gcongr; rcases length with rfl | rfl <;> norm_num
      _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by rcases length with rfl | rfl <;> norm_num)
  linarith

end SearchToDecision
