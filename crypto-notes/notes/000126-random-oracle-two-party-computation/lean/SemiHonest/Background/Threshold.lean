import Shared.Probability.Basic

/-!
# A random threshold

A uniform threshold in an interval of length `w` falls between `u` and `v` with probability at most `|u - v| / w`. Our laws have
finite support, so the threshold is drawn from a fine grid, at the cost of an error that is as small as we like.
-/

namespace SemiHonest
open Classical Finset

private theorem card_between_le {u v : ℝ} (le : u ≤ v) (s : Finset ℕ) :
    (#(s.filter fun j : ℕ => u ≤ j ∧ j < v) : ℝ) ≤ v - u + 1 := by
  refine le_trans (Nat.cast_le.2 ?_) (Nat.ceil_lt_add_one (sub_nonneg.2 le)).le
  calc _ ≤ #(Ico ⌈u⌉₊ ⌈v⌉₊) := card_le_card fun j hj => by simpa [Nat.lt_ceil] using (mem_filter.1 hj).2
    _ ≤ ⌈v - u⌉₊ := by simpa using Nat.ceil_add_le (v - u) u

theorem exists_threshold (a : ℝ) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∃ θ : Law ℝ, (∀ r ∈ θ.support, a ≤ r ∧ r ≤ a + w) ∧ ∀ u v, (θ.pr fun r => ¬(u ≤ r ↔ v ≤ r)) ≤ |u - v| / w + ε := by
  obtain ⟨N, large⟩ := exists_nat_gt (1 / ε)
  have pos : (0 : ℝ) < N := lt_trans (by positivity) large
  have grid : (range N).Nonempty := ⟨0, mem_range.2 (by exact_mod_cast pos)⟩
  refine ⟨(unifOn _ grid).map fun j : ℕ => a + j * (w / N), fun r hr => ?_, fun u v => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Law.mem_support_map.1 hr
    rw [support_unifOn, mem_range] at hj
    refine ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ pos, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) hw.le
  · wlog le : u ≤ v generalizing u v
    · rw [abs_sub_comm]
      exact (Law.pr_congr _ fun r => not_congr Iff.comm).trans_le (this v u (not_le.1 le).le)
    have step : 0 < w / N := by positivity
    rw [Law.pr_map]
    refine (Law.pr_mono _ (E' := fun j : ℕ => (u - a) / (w / N) ≤ j ∧ j < (v - a) / (w / N)) fun j hj => ?_).trans ?_
    · rw [div_le_iff₀ step, lt_div_iff₀ step]
      constructor <;> by_contra! h <;> exact hj ⟨fun _ => by linarith, fun _ => by linarith⟩
    rw [Law.pr_eq, ex_unifOn, sum_boole, card_range, div_le_iff₀ pos, abs_of_nonpos (by linarith)]
    refine (card_between_le (div_le_div_of_nonneg_right (by linarith) step.le) _).trans ?_
    have : (v - a) / (w / N) - (u - a) / (w / N) = -(u - v) / w * N := by field_simp; ring
    linarith [(div_lt_iff₀ hε).1 large]

end SemiHonest
