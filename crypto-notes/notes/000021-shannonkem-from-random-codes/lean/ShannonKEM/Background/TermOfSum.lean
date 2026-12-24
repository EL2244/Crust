import ShannonKEM.Background.ComputableSums
/-! This file proves `term_le`: if `f` is a sequence of nonnegative rational numbers and `t < T`,
then the term `f t` is at most the sum of the first `T` terms. -/
noncomputable section
namespace ShannonKEM.Evaluation
open Counting
theorem term_le {f : ℕ → ℚ} (h : ∀ j, 0 ≤ f j) {t : ℕ} : ∀ T, t < T → f t ≤ ∑ i ∈ Finset.range T, f i :=
  fun _ q => Finset.single_le_sum (fun j _ => h j) (Finset.mem_range.2 q)
end ShannonKEM.Evaluation
