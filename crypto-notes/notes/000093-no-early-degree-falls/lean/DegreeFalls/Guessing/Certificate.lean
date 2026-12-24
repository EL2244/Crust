import DegreeFalls.Guessing.Certificate.CheckLargeRuns
import DegreeFalls.Guessing.Certificate.CheckPlan
import DegreeFalls.Guessing.Certificate.CheckSmallRuns
import DegreeFalls.Guessing.Certificate.Strips

/-!
# The parameters of Theorem 9.2

About five thousand cases cover all affordable guesses, and sixteen runs of the recursion (10.1) give each of them the
sufficient condition. Where the paper relies on a program in floating point, Lean's kernel does this computation in
exact arithmetic. The program is in `Certificate/Checker.lean` and its input in `Certificate/Tables.lean`.
-/

namespace DegreeFalls.MinRank

/-- What a certificate establishes, at any size. -/
theorem Plan.pr_not_withstandsGuessing_le {M K r θ t e : ℕ} {plan : Plan} {runs : List Run}
    (limits : plan.HasValidLimits K r θ) (checked : ∀ run ∈ runs, run.check) (few : (plan.cases θ).length ≤ 2 ^ e)
    (served : ∀ c ∈ plan.cases θ, c.isServed M K r (t + e) runs) :
    (unif (Bilinears M K r)).pr (fun f => ¬ WithstandsGuessing θ f) ≤ 1 / 2 ^ t :=
  (Law.pr_mono _ fun _ => mt (Plan.withstandsGuessing limits)).trans <|
    pr_not_all_hold_le few fun c mem => Case.hasMargin_of_isServed checked (served c mem)

open Certificate in
/-- **Proposition 11.2 for the parameters of Theorem 9.2,** in terms of regularity. -/
theorem pr_not_withstandsGuessing_le :
    (unif (Bilinears 9764 1176 284)).pr (fun f => ¬ WithstandsGuessing 214 f) ≤ 1 / 2 ^ 225 :=
  Plan.pr_not_withstandsGuessing_le check_limits (List.forall_mem_append.2 ⟨check_smallRuns, check_largeRuns⟩) few_cases
    (List.all_eq_true.1 check_cases)

end DegreeFalls.MinRank
