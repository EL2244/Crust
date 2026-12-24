import ParityThreshold.Threshold

/-!
# The subcube cannot be much larger

Evenly spaced thresholds cut the possible counts into `m + 1` equal ranges. If all of them are constant on a subcube, then the
count stays within one range.
-/

namespace ParityThreshold

open Finset

variable {ι : Type} [Fintype ι]

/-- On a subcube of dimension `k`, the count of ones takes two values that differ by `k`. -/
theorem exists_counts (a : ι → Bool) (S : Finset ι) :
    ∃ x ∈ subcube a S, ∃ y ∈ subcube a S, #{i | y i} = #{i | x i} + #S := by
  classical
  refine ⟨fun i => if i ∈ S then false else a i, fun i hi => ite_eq_right hi,
    fun i => if i ∈ S then true else a i, fun i hi => ite_eq_right hi, ?_⟩
  rw [← card_union_of_disjoint (disjoint_right.2 fun i hi => by simp [hi])]
  exact congrArg card (ext fun i => by by_cases hi : i ∈ S <;> simp [hi])

/-- **The dimension is optimal.** Put `m` evenly spaced thresholds on the count. -/
theorem subcube_is_optimal : SubcubeIsOptimal := by
  intro n m
  refine ⟨fun g x => decide ((g + 1) * (n + 1) ≤ #{i | x i} * (m + 1)), fun g => ?_, fun a S constant => ?_⟩
  · refine ⟨fun _ => 1, (g + 1) * (n + 1) / (m + 1), fun x => ?_⟩
    rw [decide_eq_true_iff, weightedSum_one, div_le_iff₀ (by positivity)]
    norm_cast
  obtain ⟨x, hx, y, hy, counts⟩ := exists_counts a S
  have top : #{i | y i} * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right _ (card_finset_fin_le _)
  -- The smallest count lies between thresholds number `g` and `g + 1`, and so does the largest.
  obtain ⟨g, above, below⟩ : ∃ g, g * (n + 1) ≤ #{i | x i} * (m + 1) ∧ #{i | x i} * (m + 1) < (g + 1) * (n + 1) :=
    ⟨_, Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul n.succ_pos).1 (Nat.lt_succ_self _)⟩
  have below' : #{i | y i} * (m + 1) < (g + 1) * (n + 1) := by
    rcases lt_or_ge g m with h | h
    · have same := decide_eq_decide.1 ((constant ⟨g, h⟩ y hy).trans (constant ⟨g, h⟩ x hx).symm)
      exact not_le.1 (mt same.1 (not_le.2 below))
    · linarith [Nat.mul_le_mul_right (n + 1) h, m.zero_le]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (by rw [counts] at below'; linarith : #S * (m + 1) ≤ n)

end ParityThreshold
