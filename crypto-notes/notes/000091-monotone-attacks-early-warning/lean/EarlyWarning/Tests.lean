import EarlyWarning.Tests.Detection
import EarlyWarning.Tests.Numbers

/-!
# What the tests detect (Sections 6.1 to 6.3)

| Step | Where |
|-|-|
| Lemma 6.1, Shearer's inequality | `shearer` in `Tests/Shearer` |
| The use of Jensen's inequality in Theorems 6.2 and 6.5 | `DecaysGently.le_ex` in `Tests/Averaging` |
| Lemma 6.6, `Ψ` is convex | `decaysGently_survival` in `Tests/Convexity` |
| Theorem 6.5 for a fixed `ρ` | `survival_le_reaches` and `unmarked_le` in `Tests/Detection` |
| Lemma 6.7 for one tree | `marked_le` and `moment_le` in `Tests/Soundness` |
| The numbers | `Tests/Numbers` |
-/

noncomputable section
namespace EarlyWarning
open Real Tests

/-! ## Fewer errors -/

/-- By Shearer's inequality the first `v` errors of a list in `S` are spread out, and they lie in `S` themselves. -/
theorem fewer_errors_are_easier : FewerErrorsAreEasier := by
  classical
  intro Ω _ _ S closed v n one le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  have hv : (0 : ℝ) < v := Nat.cast_pos.2 one
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [add_zero, div_self hv.ne', rpow_one]
  rcases (density_nonneg S (v + m)).eq_or_lt with zero | pos
  · rw [← zero, zero_rpow (by positivity)]
    exact density_nonneg S v
  have spread := (decaysGently_rpow le_rfl (Nat.cast_nonneg m)).le_ex_next_errors (G := fun z => if z ∈ S then 1 else 0) hm
    closed.reorderable pos (fun _ => by split_ifs <;> norm_num) fun z _ hz => by simp [closed.mem_of_density_pos hz]
  refine le_trans (le_of_eq ?_) (spread.trans_eq (Law.pr_eq _ _).symm)
  rw [← two_rpow_logb pos, ← rpow_mul zero_le_two, mul_zero, rpow_zero, mul_one, rate]
  congr 1
  ring

/-- **Theorem 6.2.** Average the last inequality over `ρ`. -/
theorem scaling : Scaling := by
  intro Ω Setup Input Output _ _ P A s a ⟨_, le, S, closed, solves, mean, varies⟩ v one short
  have fixed (ρ : Setup) (pos : 0 < density (S ρ) t) :
      2 ^ (-(-logb 2 (density (S ρ) t) / t) * v) ≤ (randomList Ω v).pr (P.Solves A ρ) :=
    calc _ = density (S ρ) t ^ (v / t : ℝ) := by
          rw [neg_div, neg_neg, div_mul_eq_mul_div, mul_div_assoc, rpow_mul zero_le_two, two_rpow_logb pos]
      _ ≤ density (S ρ) v := fewer_errors_are_easier Ω (S ρ) (closed ρ) v t one short
      _ ≤ _ := Law.pr_mono _ (solves ρ)
  rw [sub_eq_add_neg (-a), rpow_add two_pos, ← neg_mul]
  exact (decaysGently_rpow (Nat.cast_nonneg v) (Nat.cast_le.2 short)).le_ex (Nat.cast_pos.2 (by omega))
    (fun _ => density_nonneg _ _) (fun _ => density_le_one _ _) (fun _ => Law.pr_nonneg _ _) (fun ρ _ => fixed ρ) mean varies le

/-! ## The splitting test -/

/-- **Theorem 6.5.** -/
theorem splitting_warns : SplittingWarns := by
  intro Ω Setup Input Output _ _ P A s a ⟨_, le, S, closed, solves, mean, varies⟩ plan valid
  -- Step 1: for a fixed `ρ`, a tree is marked with probability at least `Γ₀(σ / t)`.
  have fixed (ρ : Setup) (pos : 0 < density (S ρ) t) :
      survival (rate (S ρ) t) 0 plan.generations ≤ warns (P.grow ρ plan.generations [[]]) A :=
    (survival_le_reaches (closed ρ) valid.admissible (x := []) rfl (zero_add t) pos).trans
      ((sub_le_sub_iff_left 1).1 ((unmarked_le (closed ρ) (solves ρ) valid.last_threshold [[]]).trans_eq (by simp)))
  -- Step 2: the mean over `ρ`.
  have convex := decaysGently_survival valid.admissible
  rw [Nat.cast_zero, sub_zero] at convex
  have marked : 2 ^ (-a) * survival ((s - a) / t) 0 plan.generations ≤ warns (P.growTree plan.generations) A :=
    convex.le_ex (G := fun ρ => warns (P.grow ρ plan.generations [[]]) A) (Nat.cast_pos.2 valid.admissible.lt)
      (fun _ => density_nonneg _ _) (fun _ => density_le_one _ _) (fun _ => Law.pr_nonneg _ _) (fun ρ _ => fixed ρ)
      mean varies le
  -- The trees are independent, and running out of calls is a warning too.
  calc _ ≤ binomialTail plan.N (warns (P.growTree plan.generations) A) plan.N₀ := binomialTail_mono marked _ _
    _ = _ := (Procedure.warns_atLeast A _ _ _).symm
    _ ≤ _ := Procedure.warns_le_warns_stopAfter A _ _

variable {Ω Setup Input Output : Type} [Finite Ω] [Nonempty Ω] {P : Problem Ω Setup Input Output} {A : Input → Output}

/-- **Lemma 6.7.** A warning needs `N₀` marked trees, or too many calls. -/
theorem splitting_false_warning {plan : Plan} (valid : plan.IsValid) {p : ℕ → ℝ}
    (weak : ∀ gen ∈ plan.generations, P.success A gen.errors ≤ p gen.errors) {θ : ℝ} (hθ : 0 ≤ θ) :
    warns (P.splittingTest plan) A ≤ falseWarningBound plan p θ := by
  refine (Procedure.warns_stopAfter_le A _ _ hθ).trans (add_le_add ?_ ?_)
  · rw [Procedure.warns_atLeast]
    exact binomialTail_mono (marked_le valid weak) _ _
  · rw [Procedure.moment_atLeast, div_le_iff₀ (exp_pos _), ← exp_add]
    refine (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => (exp_pos _).le) (moment_le valid weak hθ) _).trans_eq ?_
    rw [← exp_nat_mul, Nat.cast_add]
    congr 1
    ring

/-! ## Detection levels -/

/-- What Theorem 6.8 shows of a test, with the addition that its soundness needs the baseline only up to `n` errors. -/
structure Problem.AttainsWithFewErrors (P : Problem Ω Setup Input Output) (test : Test Input Output) (budget g level : ℝ)
    (baseline : ℝ := g) (n : ℕ := 122) : Prop where
  calls : test.CallsAtMost (affordableCalls budget g)
  quiet : ∀ A, (∀ v ≤ n, P.success A v ≤ 2 ^ (baseline - v)) → IsQuietOn test A
  detects : ∀ A, P.MonotoneWorkFactorLE A g level → Detects test A

variable {budget g level : ℝ}

theorem Problem.AttainsWithFewErrors.attains {test : Test Input Output} {n : ℕ}
    (h : P.AttainsWithFewErrors test budget g level g n) (le : n ≤ 384 := by decide) : P.Attains test budget g level :=
  ⟨⟨h.calls, fun A within => h.quiet A fun v hv => within v (by rw [t_eq]; omega)⟩, h.detects⟩

/-- The number of solved challenges is binomial. -/
theorem warns_challengeTest (N v N₀ : ℕ) : warns (P.challengeTest N v N₀) A = binomialTail N (P.success A v) N₀ := by
  classical
  rw [Problem.challengeTest, Procedure.warns_atLeast]
  congr 1
  exact P.setup.ex_congr fun ρ => (randomList Ω v).pr_congr (E := fun x => decide (A (P.input ρ x) = P.solution ρ x) = true)
    fun _ => decide_eq_true_iff

/-- The challenge test detects by Theorem 6.2. -/
theorem le_warns_challengeTest {s a : ℝ} (monotone : P.IsMonotone A s a) {v : ℕ} (errors : 1 ≤ v ∧ v ≤ 122) (N N₀ : ℕ) :
    binomialTail N (scalingBound s a v) N₀ ≤ warns (P.challengeTest N v N₀) A := by
  rw [warns_challengeTest]
  exact binomialTail_mono (scaling _ _ _ _ P A s a monotone v errors.1 (by rw [t_eq]; omega)) _ _

variable (P)

theorem Tests.ChallengeWorks.test {v N₀ : ℕ} (h : ChallengeWorks v N₀ budget g level) :
    P.AttainsWithFewErrors (P.challengeTest (affordableCalls budget g) v N₀) budget g level where
  calls := Procedure.CallsAtMost.atLeast (trial := P.challenge v) (fun _ _ _ _ _ => trivial) _ _
  quiet _ weak := (warns_challengeTest _ _ _).trans_le ((binomialTail_mono (weak v h.errors.2) _ _).trans h.falseWarning)
  detects _ monotone := h.warning.trans (le_warns_challengeTest monotone h.errors _ _)

theorem Tests.PlanWorks.test {plan : Plan} {θ baseline : ℝ} {n : ℕ} (h : PlanWorks plan budget g level θ baseline n) :
    P.AttainsWithFewErrors (P.splittingTest plan) budget g level baseline n where
  calls := h.calls ▸ Procedure.callsAtMost_stopAfter _ _ _
  quiet _ weak := (splitting_false_warning (p := fun v => 2 ^ (baseline - v)) h.valid
    (fun gen mem => weak _ (h.errors gen mem)) h.θ_nonneg).trans h.falseWarning
  detects A monotone := h.warning.trans (splitting_warns _ _ _ _ P A _ _ monotone plan h.valid)

theorem warns_at_178 : WarnsAt178 := fun _ _ => (mainPlan_works.test _).attains

/-- The tests of Table 1 use at most 122 errors. -/
theorem attains_of_mem_tableOfLevels {Coins : Type} {coins : Law Coins} {test} (h : (test, g, level) ∈ tableOfLevels coins) :
    (decoding coins).AttainsWithFewErrors test 60 g level := by
  simp only [tableOfLevels, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  exacts [fast_challenge_works.test _, fastPlan_works.test _, main_challenge_works.test _, mainPlan_works.test _,
    slow_challenge_works.test _, slowPlan_works.test _]

/-- **Theorem 6.8.** -/
theorem detection_levels : DetectionLevels := fun _ _ _ _ _ h => (attains_of_mem_tableOfLevels h).attains

theorem levels_for_uneven_luck : LevelsForUnevenLuck := fun _ _ A =>
  ⟨fun monotone => main_challenge_uneven.trans (le_warns_challengeTest monotone (by decide) _ _),
    fun monotone => mainPlan_uneven.trans (splitting_warns _ _ _ _ _ A _ _ monotone mainPlan mainPlan_works.valid)⟩

theorem levels_with_larger_budget : LevelsWithLargerBudget :=
  ⟨affordableCalls 70 40.5, 72, 6, largePlan, largePlan_works.valid,
    fun _ _ => ⟨(large_challenge_works.test _).attains, (largePlan_works.test _).attains⟩⟩

/-- The parameters of Table 2 meet the conditions of Definition 6.4. -/
theorem plans_are_valid : fastPlan.IsValid ∧ mainPlan.IsValid ∧ slowPlan.IsValid ∧ exchangePlan.IsValid :=
  ⟨fastPlan_works.valid, mainPlan_works.valid, slowPlan_works.valid, exchangePlan_works.valid⟩

/-! ## Faster iterations -/

variable {P} in
/-- A test also serves faster iterations. It detects them at the same success probability, and so at a lower work factor. -/
theorem Problem.Attains.faster {test : Test Input Output} {g₀ level₀ : ℝ} (h : P.Attains test budget g₀ level₀)
    (faster : g ≤ g₀) (lower : level - g ≤ level₀ - g₀) : P.Attains test budget g level := by
  have mono {x y : ℝ} (le : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y := rpow_le_rpow_of_exponent_le one_le_two le
  obtain ⟨⟨calls, quiet⟩, detects⟩ := h
  exact ⟨⟨calls.mono (Nat.floor_le_floor (mono (by linarith))),
      fun A within => quiet A fun v hv => (within v hv).trans (mono (by linarith))⟩,
    fun A ⟨nonneg, le, S, closed, solves, mean, varies⟩ =>
      detects A ⟨nonneg, le.trans lower, S, closed, solves, (mono (neg_le_neg lower)).trans mean, varies⟩⟩

/-- Four plans cover all `g ≤ 40.5`. -/
theorem warns_at_178_if_faster : WarnsAt178IfFaster := by
  intro g _ fast
  obtain ⟨plan, g₀, level₀, θ, works, slow, faster, lower⟩ :
      ∃ plan g₀ level₀ θ, PlanWorks plan 60 g₀ level₀ θ ∧ 30 ≤ g₀ ∧ g ≤ g₀ ∧ 178 - g ≤ level₀ - g₀ := by
    rcases le_total g 30 with h | _
    · exact ⟨_, _, _, _, fastPlan_works, le_rfl, h, by linarith⟩
    rcases le_total g 35 with h | _
    · exact ⟨_, _, _, _, many_trees_work, by norm_num, h, by linarith⟩
    rcases le_total g 39.75 with h | _
    · exact ⟨_, _, _, _, more_trees_work, by norm_num, h, by linarith⟩
    · exact ⟨_, _, _, _, mainPlan_to_spare, by norm_num, fast, by linarith⟩
  have few : affordableCalls 60 g₀ ≤ affordableCalls 60 30 :=
    Nat.floor_le_floor (rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_left slow _))
  exact ⟨plan, works.valid, works.calls.trans_le (few.trans_eq calls_60_30),
    fun _ _ => ((works.test _).attains (by decide)).faster faster lower⟩

/-! ## What Sections 7 and 9.4 use -/

theorem quiet_of_mem_tableOfLevels {Coins : Type} {coins : Law Coins} {test} (h : (test, g, level) ∈ tableOfLevels coins)
    {A : Decoder Coins} (weak : ∀ v ≤ 122, (decoding coins).success A v ≤ 2 ^ (g - v)) : IsQuietOn test A :=
  (attains_of_mem_tableOfLevels h).quiet A weak

theorem exchangePlan_calls : (P.splittingTest exchangePlan).CallsAtMost (affordableCalls 60 40.5) :=
  (exchangePlan_works.test P).calls

variable {P}

theorem exchangePlan_detects (monotone : P.MonotoneWorkFactorLE A 40.5 167) : Detects (P.splittingTest exchangePlan) A :=
  (exchangePlan_works.test P).detects A monotone

theorem exchangePlan_quiet (weak : ∀ v ≤ 120, P.success A v ≤ 2 ^ (45.5 - v : ℝ)) :
    IsQuietOn (P.splittingTest exchangePlan) A :=
  (exchangePlan_works.test P).quiet A weak

end EarlyWarning
