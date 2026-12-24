import Shared.Probability.Extractors.Time

/-!
# Designs

A seed has `n` rows of `b + 1` bits, and a `Choice n b` picks one bit from each row. A design is a family of such choices,
any two of which share few bits. The library's greedy search, which fixes one row of one choice at a time, finds a design
in polynomial time.
-/

noncomputable section
namespace PerfectCorrectness.Generator
open Complexity Finset WeakDesign

/-- The bits that any two choices share can take at most `B` values. -/
def IsDesign {ι : Type} {n b : ℕ} (D : ι → Choice n b) (B : ℕ) : Prop := ∀ i j, i ≠ j → 2 ^ #{r | D i r = D j r} ≤ B

/-- With about `n / log t` bits in each row, the greedy design has overlaps of `O(log (M t))` bits. -/
theorem isDesign_weakDesign (M n : ℕ) {t : ℕ} (two : 2 ≤ t) : IsDesign (weakDesign M n (n / Nat.log 2 t)) (M * t ^ 2) := by
  have growth : Real.exp (n / ((n / Nat.log 2 t : ℕ) + 1)) ≤ (t ^ 2 : ℕ) := calc
    _ ≤ Real.exp (Nat.log 2 t * 1) := by
      rw [Real.exp_le_exp, mul_one, div_le_iff₀ (by positivity)]
      exact_mod_cast (Nat.lt_mul_div_succ n (Nat.log_pos one_lt_two two)).le
    _ ≤ (2 ^ 2) ^ Nat.log 2 t := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) _
    _ ≤ _ := by
      rw [pow_right_comm]
      exact_mod_cast Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
  have ordered (i j : Fin M) (lt : i < j) :
      2 ^ #{r | weakDesign M n (n / Nat.log 2 t) i r = weakDesign M n (n / Nat.log 2 t) j r} ≤ M * t ^ 2 := by
    have total : load (weakDesign M n (n / Nat.log 2 t)) j ≤ M * t ^ 2 := by
      exact_mod_cast (load_weakDesign_le M n _ j).trans (mul_le_mul_of_nonneg_left growth M.cast_nonneg)
    exact (single_le_sum (f := fun i => 2 ^ #{r | weakDesign M n (n / Nat.log 2 t) i r = weakDesign M n _ j r})
      (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ i, lt⟩)).trans total
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ordered i j lt
  · simpa only [eq_comm] using ordered j i lt

end PerfectCorrectness.Generator
