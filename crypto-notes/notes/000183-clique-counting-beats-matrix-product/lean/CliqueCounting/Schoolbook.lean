import CliqueCounting.Counting

/-!
# Schoolbook multiplication (Remark 5.2)

The count of operations is the case `τ = 3` of `BlackBox`. Here are the running times. A word RAM has no black box, so as bare
statements they would also follow from Strassen's algorithm. Their point is the proof: this file does not import any fast method
of multiplying matrices.
-/

namespace CliqueCounting

open Filter Grid

/-- With schoolbook multiplication, overcounting and subtracting is faster than exhaustive search by a power of `n`. -/
theorem schoolbook : 0 < η (1 / 2) ∧ (∀ K : ℕ, 2 ≤ K → ∀ β : ℝ, 3 * K - η (1 / 2) < β → CountsCliques (3 * K) β) ∧
    ∀ᶠ k : ℕ in atTop, CountsCliques k ((1 - η (1 / 2) / 7) * k) := by
  have pos : 0 < η (1 / 2) := η_pos one_half_pos
  have small : η (1 / 2) < 1 / 2 := η_lt_half one_half_pos one_half_lt_one
  have saves : Saves 1 (η (1 / 2)) := mul_one (η (1 / 2)) ▸ saves one_half_pos one_half_lt_one (by norm_num)
  refine ⟨pos, fun K hK β lt => ?_, ?_⟩
  · have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    exact (saves.sums (onGraphs _).multiplies_three (by norm_num) hK le_rfl).countsCliques (by linarith) (by linarith)
  · filter_upwards [eventually_grouped (a := 2 * 3 - η (1 / 2)) (s := η (1 / 2) / 42) (by linarith) (by linarith)]
      with k ⟨groups, cost⟩
    have one : (1 : ℝ) ≤ (k / 6 : ℕ) := by exact_mod_cast groups
    have sums := saves (onGraphs _).multiplies_three (by norm_num) le_rfl (k / 6) (k % 6) le_rfl
    rw [Nat.div_add_mod k 6, Nat.cast_ofNat] at sums
    exact sums.countsCliques (by nlinarith [(k % 6).cast_nonneg (α := ℝ)]) (by linarith)

end CliqueCounting
