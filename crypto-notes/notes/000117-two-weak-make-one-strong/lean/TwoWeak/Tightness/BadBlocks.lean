import TwoWeak.Statements.Amplification
import Shared.Cryptography.Efficient
import Shared.Cryptography.Noise.Sampling

/-!
# An easily recognized event of probability ε

Read a block as a number, and call it bad if it is one of `1, …, c - 1`, where `c` is within 1 of `ε N`.
-/

noncomputable section
namespace TwoWeak.Tightness
open Complexity Cryptography Finset
variable {n : ℕ → ℕ} {ε : ℕ → ℝ}

/-- An easily recognized set of nonzero blocks, whose share of all blocks is just below `ε`. -/
structure BadBlocks (n : ℕ → ℕ) (ε : ℕ → ℝ) : Type where
  bad : ∀ κ, Block (n κ) → Bool
  efficient : Efficient bad
  zero : ∀ κ, bad κ 0 = false
  share_le : ∀ κ, (unif _).pr (bad κ ·) ≤ ε κ
  le_share : ∀ κ, ε κ ≤ (unif _).pr (bad κ ·) + (1 / 2 ^ n κ + 1 / 2 ^ n κ)

/-- The number whose binary digits are the block. -/
def number {n : ℕ} (u : Block n) : ℕ := num fun i => if u i then 1 else 0

theorem pr_number_mem (n c : ℕ) :
    ((unif (Block n)).pr fun u => 0 < number u ∧ number u < c) = (min (c - 1) (2 ^ n - 1) : ℕ) / 2 ^ n := by
  have injective : Function.Injective (number (n := n)) := fun u v same => funext fun i => by
    have digit := congrFun (num_injective same) i
    revert digit
    cases u i <;> cases v i <;> decide
  have all : univ.image (number (n := n)) = range (2 ^ n) :=
    eq_of_subset_of_card_le (image_subset_iff.2 fun _ _ => mem_range.2 (num_lt _)) (by simp [card_image_of_injective _ injective])
  have bad : (univ.image (number (n := n))).filter (fun k => 0 < k ∧ k < c) = Ioc 0 (min (c - 1) (2 ^ n - 1)) := by
    ext k
    simp only [all, mem_filter, mem_range, mem_Ioc]
    omega
  have count := congrArg card bad
  rw [filter_image, card_image_of_injective _ injective, Nat.card_Ioc, Nat.sub_zero] at count
  rw [pr_unif, count]
  simp

theorem nonempty_badBlocks {m : ℕ → ℕ} (params : Parameters n m ε) (digits : HasComputableDigits n ε) :
    Nonempty (BadBlocks n ε) := by
  have length := params.blockLength.polyTime
  obtain ⟨c, hc, near⟩ := digits
  have binary : BTime (ext enc fun κ => Block (n κ)) fun p => number p.2 := Noise.btime_num (by polytime) (by polytime)
  refine ⟨fun κ u => 0 < number u ∧ number u < (c κ).val, efficient_iff.2 (by polytime), fun κ => ?_, fun κ => ?_, fun κ => ?_⟩
  · simp [number, num, show (0 : Bool) = false from rfl]
  · simp only [decide_eq_true_eq]
    rw [pr_number_mem, div_le_iff₀ (by positivity)]
    refine (Nat.cast_le.2 (min_le_left _ _)).trans ?_
    obtain zero | pos := (c κ).val.eq_zero_or_pos
    · simpa [zero] using mul_nonneg (params.ε_nonneg κ) (by positivity : (0 : ℝ) ≤ 2 ^ n κ)
    · rw [Nat.cast_pred pos]
      linarith [(abs_le.1 (near κ)).1]
  · simp only [decide_eq_true_eq]
    rw [pr_number_mem, ← add_div, ← add_div, le_div_iff₀ (by positivity)]
    obtain small | large := le_total ((c κ).val - 1) (2 ^ n κ - 1)
    · have : ((c κ).val : ℝ) ≤ ((c κ).val - 1 : ℕ) + 1 := by exact_mod_cast le_tsub_add
      rw [min_eq_left small]
      linarith [(abs_le.1 (near κ)).2]
    · rw [min_eq_right large, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      linarith [mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 ^ n κ) (params.ε_le_one κ)]

end TwoWeak.Tightness
