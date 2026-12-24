import ShannonKEM.DecryptionFailures.OneBlock.Moments.GroupedSums
/-! A sum over inner messages is at most their number times the greatest term. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Low
open Classical Counting Tables
variable {C : Type}
/-- A sum of at most `N` terms of at most `z` each is at most `N z`. The flag `b` is false only if
there are no terms. -/
theorem flat_le [Fintype C] {S : C → Prop} {f : C → ℚ} {b : Bool} {N : ℕ} {z : ℚ} (z0 : 0 ≤ z) (q : ∀ c, S c → b = true ∧ f c ≤ z) (r : cn S ≤ N) : (∑ c, ind (S c) * f c) ≤ (cond b N 0 : ℕ) * z := by
  cases b with
  | false => exact le_of_eq ((Fintype.sum_eq_zero _ fun c => by rw [ind_neg fun s => Bool.noConfusion (q c s).1, Rat.zero_mul]).trans (Rat.zero_mul _).symm)
  | true =>
    refine Rat.le_trans (Finset.sum_le_sum (g := fun c => ind (S c) * z) fun c _ => ?_) (by rw [← Finset.sum_mul, ← cn_eq]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 r) z0)
    by_cases s : S c
    · exact mul_le_mul_of_nonneg_left (q c s).2 (ind_nonneg _)
    · rw [ind_neg s, Rat.zero_mul, Rat.zero_mul]
end ShannonKEM.ReedSolomon.Low
