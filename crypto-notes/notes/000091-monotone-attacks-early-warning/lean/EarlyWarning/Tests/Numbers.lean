import EarlyWarning.Statements.Tests
import EarlyWarning.Tests.Soundness
import Shared.LinearAlgebra.Numerical

/-!
# Evaluating the bounds

The detection levels are computed in `code/numbers/levels.py`. Here the kernel evaluates the same bounds, with interval arithmetic.
-/

noncomputable section
namespace EarlyWarning.Tests
open Real

/-- The bound of Theorem 6.2 on the success of an `(s, a)`-monotone attack. -/
def scalingBound (s a : ℝ) (v : ℕ) : ℝ := 2 ^ (-a - (s - a) / t * v)

/-- The bound of Theorem 6.5. -/
def warningBound (plan : Plan) (s a : ℝ) : ℝ :=
  binomialTail plan.N (2 ^ (-a) * survival ((s - a) / t) 0 plan.generations) plan.N₀

/-- The bound of Lemma 6.7. -/
def falseWarningBound (plan : Plan) (p : ℕ → ℝ) (θ : ℝ) : ℝ :=
  binomialTail plan.N (markingBound p plan.generations) plan.N₀ + exp (plan.N * momentBound p θ plan.generations 1 - θ * plan.B)

/-! ## Numbers of calls -/

theorem affordableCalls_eq {budget g : ℝ} {n : ℕ} (le : n ≤ (2 : ℝ) ^ (budget - g)) (lt : (2 : ℝ) ^ (budget - g) < n + 1) :
    affordableCalls budget g = n := (Nat.floor_eq_iff (by positivity)).2 ⟨le, lt⟩

theorem affordableCalls_eq_pow {budget g : ℝ} (n : ℕ) (h : budget - g = n) : affordableCalls budget g = 2 ^ n :=
  affordableCalls_eq (by simp [h]) (by simp [h])

theorem calls_60_30 : affordableCalls 60 30 = 2 ^ 30 := affordableCalls_eq_pow 30 (by norm_num)
theorem calls_60_40 : affordableCalls 60 40.5 = 741455 := affordableCalls_eq (by numerical) (by numerical)
theorem calls_60_44 : affordableCalls 60 44 = 2 ^ 16 := affordableCalls_eq_pow 16 (by norm_num)
theorem calls_70_40 : affordableCalls 70 40.5 = 759250124 := affordableCalls_eq (by numerical) (by numerical)

/-! ## Challenge tests -/

/-- The inequalities by which the challenge test with the parameters `(v, N₀)` attains a level. -/
structure ChallengeWorks (v N₀ : ℕ) (budget g level : ℝ) : Prop where
  errors : 1 ≤ v ∧ v ≤ 122
  warning : 0.97 ≤ binomialTail (affordableCalls budget g) (scalingBound (level - g) 0.001 v) N₀
  falseWarning : binomialTail (affordableCalls budget g) (2 ^ (g - v)) N₀ ≤ 1 / 2 ^ 20

/-- Proves `ChallengeWorks` for numerals, given the number of affordable calls. -/
local macro "evaluate_challenge" calls:term : tactic => `(tactic| exact
  { errors := by decide
    warning := by rw [$calls:term, scalingBound, t_eq, binomialTail_eq]; numerical 64
    falseWarning := by rw [$calls:term, binomialTail_eq]; numerical 64 })

theorem fast_challenge_works : ChallengeWorks 58 18 60 30 197 := by evaluate_challenge calls_60_30
theorem main_challenge_works : ChallengeWorks 62 6 60 40.5 139 := by evaluate_challenge calls_60_40
theorem slow_challenge_works : ChallengeWorks 64 4 60 44 121 := by evaluate_challenge calls_60_44
theorem large_challenge_works : ChallengeWorks 72 6 70 40.5 178 := by evaluate_challenge calls_70_40

theorem main_challenge_uneven : 0.97 ≤ binomialTail (affordableCalls 60 40.5) (scalingBound (134 - 40.5) 1 62) 6 := by
  rw [calls_60_40, scalingBound, t_eq, binomialTail_eq]
  numerical

/-! ## Splitting tests -/

/-- The inequalities by which a splitting test attains a level. It uses at most `n` errors, and is quiet on attacks that
solve `v` errors with probability at most `2 ^ (baseline - v)`. -/
structure PlanWorks (plan : Plan) (budget g level θ : ℝ) (baseline : ℝ := g) (n : ℕ := 122) : Prop where
  valid : plan.IsValid
  calls : plan.N + plan.B = affordableCalls budget g
  errors : ∀ gen ∈ plan.generations, gen.errors ≤ n
  θ_nonneg : 0 ≤ θ
  warning : 0.97 ≤ warningBound plan (level - g) 0.001
  falseWarning : falseWarningBound plan (fun v => 2 ^ (baseline - v)) θ ≤ 1 / 2 ^ 20

theorem baseline_eq (g : ℝ) : (fun v : ℕ => (2 : ℝ) ^ (g - v)) = fun v => 2 ^ g / 2 ^ v :=
  funext fun v => by rw [rpow_sub two_pos, rpow_natCast]

/-- Proves `PlanWorks` for a plan whose parameters are numerals, given the number of affordable calls. -/
local macro "evaluate_plan" calls:term : tactic => `(tactic| exact
  { valid := ⟨by decide, by rw [t_eq]; decide, rfl, rfl⟩
    calls := Eq.trans (by decide) (Eq.symm $calls)
    errors := by decide
    θ_nonneg := by norm_num
    warning := by rw [warningBound, t_eq, binomialTail_eq]; numerical 48
    falseWarning := by rw [baseline_eq, falseWarningBound, binomialTail_eq]; numerical 64 })

theorem fastPlan_works : PlanWorks fastPlan (budget := 60) (g := 30) (level := 285) (θ := 8.1e-8) := by
  rw [fastPlan, calls_60_30]
  evaluate_plan calls_60_30

theorem mainPlan_works : PlanWorks mainPlan (budget := 60) (g := 40.5) (level := 178) (θ := 3.3e-4) := by
  rw [mainPlan, calls_60_40]
  evaluate_plan calls_60_40

theorem slowPlan_works : PlanWorks slowPlan (budget := 60) (g := 44) (level := 148) (θ := 1.8e-3) := by
  rw [slowPlan, calls_60_44]
  evaluate_plan calls_60_44

theorem exchangePlan_works :
    PlanWorks exchangePlan (budget := 60) (g := 40.5) (level := 167) (θ := 2.1e-4) (baseline := 45.5) (n := 120) := by
  rw [exchangePlan, calls_60_40]
  evaluate_plan calls_60_40

/-- The parameters for a budget of `2 ^ 70` steps. The paper leaves them to `code/numbers/levels.py`. -/
def largePlan : Plan where
  generations := [⟨54, 1, ⊤⟩, ⟨60, 7, ⊤⟩, ⟨72, 43, ⊤⟩, ⟨93, 122, 5479⟩, ⟨101, 16, 1408⟩, ⟨111, 18, 78⟩, ⟨132, 256, 368⟩,
    ⟨137, 19, 0⟩]
  N := 1369787
  N₀ := 1
  B := 2 ^ 21 - 1369787

theorem largePlan_works : PlanWorks largePlan (budget := 70) (g := 49) (level := 178) (θ := 8.774e-5) (n := 137) := by
  evaluate_plan affordableCalls_eq_pow 21 (by norm_num)

theorem mainPlan_uneven : 0.97 ≤ warningBound mainPlan (171 - 40.5) 1 := by
  rw [warningBound, t_eq, binomialTail_eq]
  numerical 48

/-! ## Iterations between `2 ^ 30` and `2 ^ 40.5` steps

The main plan has a little to spare, and faster iterations pay for more of its trees. -/

theorem mainPlan_to_spare : PlanWorks mainPlan (budget := 60) (g := 40.5) (level := 178.75) (θ := 3.3e-4) :=
  { mainPlan_works with warning := by rw [warningBound, t_eq, binomialTail_eq]; numerical 48 }

theorem more_trees_work :
    PlanWorks ⟨mainPlan.generations, 790000, 2, 456974⟩ (budget := 60) (g := 39.75) (level := 182.75) (θ := 3.3e-4) := by
  evaluate_plan affordableCalls_eq (n := 1246974) (by numerical) (by numerical)

theorem many_trees_work :
    PlanWorks ⟨mainPlan.generations, 21000000, 2, 12554432⟩ (budget := 60) (g := 35) (level := 183) (θ := 3.3e-4) := by
  evaluate_plan affordableCalls_eq_pow 25 (by norm_num)

end EarlyWarning.Tests
