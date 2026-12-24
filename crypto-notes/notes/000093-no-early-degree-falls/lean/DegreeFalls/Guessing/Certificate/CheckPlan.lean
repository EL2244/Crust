import DegreeFalls.Guessing.Certificate.Tables

/-!
# The kernel checks the limits and looks up every case

Of the margin of `240` forms, `225` give the probability of failure and `15` pay for the number of cases. Binomial
coefficients are first written as quotients, since Pascal's rule would be too slow.
-/

namespace DegreeFalls.MinRank.Certificate

theorem check_limits : plan.HasValidLimits 1176 284 214 := by
  simp only [Plan.HasValidLimits, cheap, Set.mem_ofPred_eq, monomialsUpTo, Nat.choose_eq_fast_choose]
  decide +kernel

theorem few_cases : (plan.cases 214).length ≤ 2 ^ 15 := by
  rw [Plan.cases, List.length_flatMap]
  decide +kernel

theorem check_cases : (plan.cases 214).all (Case.isServed 9764 1176 284 (225 + 15) (smallRuns ++ largeRuns)) := by
  delta Case.isServed Case.weight minorsSize monomialsUpTo numChoices
  rewrite [Nat.choose_eq_fast_choose]
  decide +kernel

end DegreeFalls.MinRank.Certificate
