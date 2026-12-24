import AverageThreeSum.Method.Planted

/-!
# The success of an algorithm that never misses a solution

Such an algorithm solves each of the seven random problems, with a success that depends only on the number of solutions
of a random instance. The problems with a target are the planted ones again, if the target counts as part of the
instance.
-/

noncomputable section
namespace AverageThreeSum

variable {X Y J Γ : Type} [AddCommGroup Γ] {sum : X → J → Γ} {f : X → Option J}

/-- A function, as an algorithm that tosses no coins. -/
abbrev withoutCoins (f : X → Y) (x : X) : Law Y := .pure (f x)

/-- The function `f` returns a solution if there is one, and gives up otherwise. -/
structure AlwaysFinds (sum : X → J → Γ) (f : X → Option J) : Prop where
  sound : ∀ h, ∀ j ∈ f h, sum h j = 0
  complete : ∀ h j, sum h j = 0 → (f h).isSome

theorem pr_cond_eq_one {μ : Law X} {E F : X → Prop} (pos : 0 < μ.pr E) (imp : ∀ h, E h → F h) :
    (μ.cond E).pr F = 1 := by
  rw [Law.pr_cond pos, μ.pr_congr fun h => and_iff_left_of_imp (imp h), div_self pos.ne']

namespace AlwaysFinds
variable (finds : AlwaysFinds sum f)
include finds

theorem isSome_iff (h : X) : (f h).isSome ↔ ∃ j, sum h j = 0 :=
  ⟨fun some => (Option.isSome_iff_exists.1 some).imp (finds.sound h), fun ⟨j, zero⟩ => finds.complete h j zero⟩

theorem pr_accepts (μ : Law X) :
    (μ.bind (withoutCoins fun h => (f h).isSome)).pr (· = true) = μ.pr fun h => ∃ j, sum h j = 0 :=
  μ.pr_congr finds.isSome_iff

theorem findsSolution_eq (μ : Law X) : findsSolution sum μ (withoutCoins f) = μ.pr fun h => ∃ j, sum h j = 0 := by
  refine μ.pr_congr (E := fun h => ∃ j ∈ f h, sum h j = 0) fun h => ⟨fun ⟨j, _, zero⟩ => ⟨j, zero⟩, fun solvable => ?_⟩
  obtain ⟨j, found⟩ := Option.isSome_iff_exists.1 ((finds.isSome_iff h).2 solvable)
  exact ⟨j, found, finds.sound h j found⟩

end AlwaysFinds

variable [AddCommGroup X] [Finite X] [Finite Γ]

theorem FreeSums.planted_solvable (free : FreeSums sum) (j : J) :
    ((planted sum j).pr fun h => ∃ j, sum h j = 0) = 1 :=
  pr_cond_eq_one (free.pr_solution j ▸ one_div_pos.2 (Nat.cast_pos.2 Nat.card_pos)) fun _ zero => ⟨j, zero⟩

/-! ## A target as part of the instance -/

variable (sum) in
/-- Now `j` is a solution if its sum is the target. -/
def lessTarget (p : X × Γ) (j : J) : Γ := sum p.1 j - p.2

omit [Finite X] [Finite Γ] in
theorem FreeSums.lessTarget (free : FreeSums sum) : FreeSums (lessTarget sum) where
  add p p' j := by simp only [AverageThreeSum.lessTarget, Prod.fst_add, Prod.snd_add, free.add]; abel
  one j σ := let ⟨h, eq⟩ := free.one j σ; ⟨(h, 0), (sub_zero _).trans eq⟩
  two j j' ne σ := let ⟨h, eq, eq'⟩ := free.two j j' ne σ; ⟨(h, 0), (sub_zero _).trans eq, (sub_zero _).trans eq'⟩

/-- To plant `j` is to take its sum as the target. -/
theorem FreeSums.planted_lessTarget (free : FreeSums sum) (j : J) :
    planted (AverageThreeSum.lessTarget sum) j = law fun h => (h, sum h j) := by
  have zero : sum 0 j = 0 := by simpa using free.add 0 0 j
  rw [← free.lessTarget.law_sub j (fun σ => (0, -σ)) fun σ => by simp [AverageThreeSum.lessTarget, zero],
    ← law_fst (Ξ := Γ) fun h => (h, sum h j)]
  exact congrArg law (funext fun p => Prod.ext (sub_zero _) (by simp [AverageThreeSum.lessTarget]))

omit [AddCommGroup X] [Finite X] [Finite Γ] in
theorem AlwaysFinds.target_zero {f : X × Γ → Option J} (finds : AlwaysFinds (lessTarget sum) f) :
    AlwaysFinds sum fun h => f (h, 0) :=
  ⟨fun h j found => sub_eq_zero.1 (finds.sound (h, 0) j found),
    fun h j zero => finds.complete (h, 0) j (sub_eq_zero.2 zero)⟩

/-! ## The seven problems -/

namespace AlwaysFinds
variable [Fintype J] [Nonempty J] [Written X]

theorem success_plantedDecision (finds : AlwaysFinds sum f) (free : FreeSums sum) :
    (plantedDecision sum).success (withoutCoins fun h => (f h).isSome) = (unif X).pr fun h => ¬ ∃ j, sum h j = 0 := by
  simp only [finds.pr_accepts, free.planted_solvable, Fintype.expect_one, Law.pr_not]

theorem success_decisionWithTarget [Written Γ] {f : X × Γ → Option J} (finds : AlwaysFinds (lessTarget sum) f)
    (free : FreeSums sum) : (decisionWithTarget sum).success (withoutCoins fun p => (f p).isSome) =
      (unif Γ).ex fun σ => (unif X).pr fun h => ¬ ∃ j, sum h j = σ := by
  have planted := finds.success_plantedDecision free.lessTarget
  simp only [free.planted_lessTarget, lessTarget, sub_eq_zero] at planted
  exact planted.trans ((ex_unif_pair _).trans (Law.ex_comm ..))

variable [Written J]

theorem success_plantedSearch (finds : AlwaysFinds sum f) (free : FreeSums sum) :
    (plantedSearch sum).success (withoutCoins f) = 1 := by
  simp only [finds.findsSolution_eq, free.planted_solvable, Fintype.expect_one]

theorem success_uniqueSearch (finds : AlwaysFinds sum f) (free : FreeSums sum) (few : Fintype.card J < Nat.card Γ) :
    (uniqueSearch sum).success (withoutCoins f) = 1 := by
  have sparse : density J Γ < 1 := (div_lt_one (Nat.cast_pos.2 Nat.card_pos)).2 (Nat.cast_lt.2 few)
  have possible := (mul_pos density_pos (sub_pos.2 sparse)).trans_le free.le_pr_unique
  exact (finds.findsSolution_eq _).trans (pr_cond_eq_one possible fun _ => ExistsUnique.exists)

theorem le_success_plantedRecovery (finds : AlwaysFinds sum f) (free : FreeSums sum) {μ : ℝ}
    (sparse : density J Γ ≤ μ) : 1 / (1 + μ) ≤ (plantedRecovery sum).success (withoutCoins f) := by
  simpa only [one_pow] using free.recovery_of_plantedSearch sparse one_pos (finds.success_plantedSearch free).ge

theorem le_success_searchWithTarget [Written Γ] {f : X × Γ → Option J} (finds : AlwaysFinds (lessTarget sum) f)
    (free : FreeSums sum) {μ : ℝ} (sparse : density J Γ ≤ μ) :
    1 / (1 + μ) ≤ (searchWithTarget sum 1).success (withoutCoins fun p _ => f p) := by
  classical
  simpa [free.planted_lessTarget, Law.pr_eq] using finds.le_success_plantedRecovery free.lessTarget sparse

theorem le_success_search (finds : AlwaysFinds sum f) (free : FreeSums sum) {μ μ' : ℝ}
    (range : density J Γ ∈ Set.Icc μ μ') : μ * (1 / (1 + μ')) ≤ (search sum).success (withoutCoins f) := by
  have pos : 0 < μ' := density_pos.trans_le range.2
  exact (mul_le_mul range.1 (finds.le_success_plantedRecovery free range.2) (by positivity) density_pos.le).trans
    (free.findsSolution_unif _).ge

end AlwaysFinds
end AverageThreeSum
