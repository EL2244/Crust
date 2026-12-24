import ConstantNoise.Failure.Choices

/-! # The kernel goes through the admissible tuples of classes -/

namespace ConstantNoise.Failure

/-- The decoder has exactly 737,568 choices. -/
theorem length_choices : choices.length = 737568 := by
  simp only [choices, rankLists, List.length_flatMap, List.length_map, apply_ite List.length, length_picks, length_ranksOf]
  decide +kernel

theorem delete_zero_listed : ∀ extra ≤ 2, ∀ cs ∈ admissibleTuples (extra + 1),
    entry cs 2 = 0 → Accepted (cs.drop 3) (entry cs 0) (entry cs 1) := by
  decide +kernel

/-- An admissible tuple remains admissible if a first entry 0 is deleted. With `admissible_of_le`, this is the paper's
lemma on the rule. Only the paper's route to the failure probability needs it. -/
theorem Accepted.delete_zero {c : List ℕ} {c₄ c₅ : ℕ} (h : Accepted (0 :: c) c₄ c₅) (short : c.length ≤ 2) :
    Accepted c c₄ c₅ :=
  delete_zero_listed c.length short _ (mem_admissibleTuples h (Nat.succ_le_succ short)) rfl

end ConstantNoise.Failure
