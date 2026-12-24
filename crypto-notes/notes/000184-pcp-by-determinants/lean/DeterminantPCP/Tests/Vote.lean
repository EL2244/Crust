import DeterminantPCP.Directions.Mixing
import DeterminantPCP.Tests.Plurality

/-!
# Repairing a table by repeated votes

Steps 1 to 3 of Lemma 7.2. A *rule* is a direction with `d + 1` offsets along it. Suppose that each rule of some family
fails at few points, and that the steps from a point to the neighbors which the rules read have small bias. Let the
rules vote on the value at each point. This changes few values and halves the failures, so voting again and again ends
at a nearby table that obeys all the rules everywhere.
-/

noncomputable section

namespace DeterminantPCP.Vote

variable {F X Y : Type} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] {d : ℕ}

variable (F X) in
/-- A direction, and offsets along it. -/
abbrev Rule (d : ℕ) : Type := X × (Fin (d + 1) → F)

/-- The difference between a table and what a rule predicts for it. -/
def error (ρ : Rule F X d) (g : X → Y) (x : X) : Y := g x - predict ρ.1 ρ.2 g x

/-! ## The grid spanned by two rules -/

theorem predict_comm (π ρ : Rule F X d) (g : X → Y) (x : X) :
    predict π.1 π.2 (predict ρ.1 ρ.2 g) x = predict ρ.1 ρ.2 (predict π.1 π.2 g) x := by
  simp only [predict, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smul_comm, add_right_comm]

theorem predict_error (π ρ : Rule F X d) (g : X → Y) (x : X) :
    predict π.1 π.2 (error ρ g) x = predict π.1 π.2 g x - predict π.1 π.2 (predict ρ.1 ρ.2 g) x := by
  simp only [predict, error, smul_sub, Finset.sum_sub_distrib]

/-- The rule `ρ` fails at one of the neighbors of `x` that `π` reads. -/
def FailsNear (g : X → Y) (ρ : Rule F X d) (x : X) (π : Rule F X d) : Prop := ∃ i, error ρ g (x + π.2 i • π.1) ≠ 0

/-- If the rows of the grid obey `ρ`, then so does the row that `π` predicts from them. -/
theorem prediction_obeys {g : X → Y} {π ρ : Rule F X d} {x : X} (h : ¬ FailsNear g ρ x π) :
    predict π.1 π.2 g x = predict ρ.1 ρ.2 (predict π.1 π.2 g) x := by
  rw [← predict_comm, ← sub_eq_zero, ← predict_error]
  exact Finset.sum_eq_zero fun i _ => by rw [not_not.1 (not_exists.1 h i), smul_zero]

/-- If the columns also obey `π`, then the two rules cast the same vote. -/
theorem same_vote {g : X → Y} {π ρ : Rule F X d} {x : X} (rows : ¬ FailsNear g ρ x π) (columns : ¬ FailsNear g π x ρ) :
    predict π.1 π.2 g x = predict ρ.1 ρ.2 g x := by
  rw [prediction_obeys rows, prediction_obeys columns, predict_comm]

/-! ## One vote -/

variable (R : Law (Rule F X d)) (g : X → Y)

/-- The step from a point to a random neighbor that a random rule reads. -/
def neighbor : Law X := (unif (Fin (d + 1))).bind fun i => R.map fun π => π.2 i • π.1

/-- The table of the most popular predictions. -/
def vote (x : X) : Y := plurality R fun π => predict π.1 π.2 g x

/-- The fraction of the neighbors of `x` at which the rule `ρ` fails. -/
def localFailure (ρ : Rule F X d) (x : X) : ℝ := (neighbor R).pr fun y => error ρ g (x + y) ≠ 0

/-- The union bound (7.3). -/
theorem pr_failsNear_le (ρ : Rule F X d) (x : X) : R.pr (FailsNear g ρ x) ≤ (d + 1) * localFailure R g ρ x := by
  refine (R.pr_exists_le _).trans_eq ?_
  rw [sum_eq_card_mul_ex_unif, Fintype.card_fin, Nat.cast_succ]
  rfl

/-- Where failures are rare among the neighbors, the vote is nearly unanimous (7.4). -/
theorem pr_dissent_le (x : X) :
    R.pr (fun π => predict π.1 π.2 g x ≠ vote R g x) ≤ 2 * (d + 1) * R.ex fun ρ => localFailure R g ρ x := calc
  _ ≤ R.ex fun ρ => R.pr fun π => predict π.1 π.2 g x ≠ predict ρ.1 ρ.2 g x := pr_ne_plurality_le_pr_ne _ _
  _ ≤ R.ex fun ρ => R.pr (FailsNear g ρ x) + R.pr fun π => FailsNear g π x ρ :=
    R.ex_mono fun ρ => R.pr_le_add fun π differ => by_contra fun h => differ (same_vote (not_or.1 h).1 (not_or.1 h).2)
  _ = 2 * R.ex fun ρ => R.pr (FailsNear g ρ x) := by
    rw [Law.ex_add, two_mul]
    exact congrArg _ (R.ex_comm R _)
  _ ≤ _ := by
    rw [mul_assoc, ← R.ex_const_mul (d + 1)]
    exact mul_le_mul_of_nonneg_left (R.ex_mono fun ρ => pr_failsNear_le R g ρ x) zero_le_two

/-- Suppose that the vote is nearly unanimous at the points where `ρ` is checked, and that `ρ` seldom fails nearby. Then one
rule agrees with the vote at all these points and sees no failure of `ρ`. So the results of the vote obey `ρ`. -/
theorem vote_obeys {ρ : Rule F X d} {x : X} {c : ℝ} (hc : (d + 3) * c < 1) (seldom : R.pr (FailsNear g ρ x) ≤ c)
    (center : R.pr (fun π => predict π.1 π.2 g x ≠ vote R g x) ≤ c)
    (others : ∀ i, R.pr (fun π => predict π.1 π.2 g (x + ρ.2 i • ρ.1) ≠ vote R g (x + ρ.2 i • ρ.1)) ≤ c) :
    error ρ (vote R g) x = 0 := by
  have union := R.pr_exists_le_card_mul_const others
  rw [Fintype.card_fin, Nat.cast_succ] at union
  obtain ⟨π, -, hπ⟩ := R.exists_not_of_pr_lt_one <|
    ((R.pr_or_le _ _).trans (add_le_add seldom ((R.pr_or_le _ _).trans (add_le_add center union)))).trans_lt (by linarith)
  simp only [not_or, not_exists, ne_eq, not_not] at hπ
  rw [error, sub_eq_zero, ← hπ.2.1, prediction_obeys hπ.1]
  exact Finset.sum_congr rfl fun i _ => by rw [hπ.2.2 i]

variable [Fintype X]

/-- Each of the rules fails on at most a fraction `δ` of the points. -/
def FailsAtMost (δ : ℝ) : Prop := ∀ ρ ∈ R.support, (unif X).pr (error ρ g · ≠ 0) ≤ δ

variable {R g} {c δ : ℝ}

/-- The fraction of the table that a vote changes is proportional to the rate of failure. -/
theorem FailsAtMost.pr_ne_vote_le (h : FailsAtMost R g δ) : (unif X).pr (fun x => g x ≠ vote R g x) ≤ 2 * δ := by
  refine (pr_table_ne_plurality_le R (unif X) g _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine (Law.ex_comm _ R _).trans_le (R.ex_le_const_support fun ρ hρ => le_trans ?_ (h ρ hρ))
  exact (unif X).pr_mono (E := fun x => predict ρ.1 ρ.2 g x ≠ g x) fun x ne => sub_ne_zero.2 ne.symm

/-- Because the neighbors mix, few points see many failures of a rule, or of a mixture `μ` of rules (7.2). -/
theorem pr_localFailure_le (hc : 0 < c) (mixes : BiasAtMost (neighbor R) (c ^ 3 / 2)) (hδ : δ ≤ c ^ 2 / 2)
    {μ : Law (Rule F X d)} (h : FailsAtMost μ g δ) :
    (unif X).pr (fun x => c ^ 2 < μ.ex fun ρ => localFailure R g ρ x) ≤ c ^ 2 * δ := by
  let b (x : X) : ℝ := μ.pr (error · g x ≠ 0)
  have mean : (unif X).ex b ≤ δ := (Law.ex_comm _ μ _).trans_le (μ.ex_le_const_support h)
  have swap (x : X) : μ.ex (fun ρ => localFailure R g ρ x) = average (neighbor R) b x := μ.ex_comm _ _
  simp only [swap]
  refine (mixes.pr_large_average_le (fun _ => ⟨μ.pr_nonneg _, μ.pr_le_one _⟩) (pow_pos hc 2) (mean.trans hδ)).trans ?_
  rw [show 2 * (c ^ 3 / 2) / c ^ 2 = c by field_simp]
  exact mul_le_mul_of_nonneg_left mean (sq_nonneg c)

theorem FailsAtMost.nonneg (h : FailsAtMost R g δ) : 0 ≤ δ :=
  let ⟨ρ, hρ⟩ := R.support_nonempty
  (Law.pr_nonneg _ _).trans (h ρ hρ)

/-- **One vote halves the rate of failure.** -/
theorem FailsAtMost.halve (h : FailsAtMost R g δ) (pos : 0 < c) (hc : (d + 2) * c = 1 / 4)
    (mixes : BiasAtMost (neighbor R) (c ^ 3 / 2)) (hδ : δ ≤ c ^ 2 / 2) : FailsAtMost R (vote R g) (δ / 2) := by
  intro ρ hρ
  have small : c ≤ 1 / 8 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) pos.le]
  have square : 2 * (d + 1) * c ^ 2 ≤ c := by linarith [congrArg (· * c) hc, sq_nonneg c]
  -- Call a point disturbed if many rules fail near it. At the other points the vote is nearly unanimous.
  let Disturbed (x : X) : Prop := c ^ 2 < R.ex fun ρ => localFailure R g ρ x
  have calm (x : X) (hx : ¬ Disturbed x) : R.pr (fun π => predict π.1 π.2 g x ≠ vote R g x) ≤ c :=
    (pr_dissent_le R g x).trans ((mul_le_mul_of_nonneg_left (not_lt.1 hx) (by positivity)).trans square)
  have cause (x : X) (fails : error ρ (vote R g) x ≠ 0) :
      c ^ 2 < localFailure R g ρ x ∨ Disturbed x ∨ ∃ i, Disturbed (x + ρ.2 i • ρ.1) := by
    by_contra none
    simp only [not_or, not_exists, not_lt] at none
    refine fails (vote_obeys R g (c := c) (by linarith) ?_ (calm x none.2.1) fun i => calm _ (none.2.2 i))
    linarith [pr_failsNear_le R g ρ x, mul_le_mul_of_nonneg_left none.1 (show (0 : ℝ) ≤ d + 1 by positivity)]
  -- Each of these `d + 3` causes of failure has probability at most `c² δ`.
  have near : (unif X).pr (c ^ 2 < localFailure R g ρ ·) ≤ c ^ 2 * δ :=
    pr_localFailure_le pos mixes hδ (μ := Law.pure ρ) fun π hπ => h π (by simp_all [Law.support_pure])
  have center : (unif X).pr Disturbed ≤ c ^ 2 * δ := pr_localFailure_le pos mixes hδ h
  have others := (unif X).pr_exists_le_card_mul_const fun i =>
    (pr_unif_comp (law_add_right (ρ.2 i • ρ.1)) Disturbed).trans_le center
  refine ((Law.pr_le_add _ cause).trans (add_le_add near ((Law.pr_or_le _ _ _).trans (add_le_add center others)))).trans ?_
  have total : (d + 3) * c ^ 2 ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_left small pos.le]
  rw [Fintype.card_fin, Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_right total h.nonneg]

/-! ## Voting until no failure is left -/

/-- **The repair.** Some nearby table obeys every rule at every point. -/
theorem FailsAtMost.exists_repair (h : FailsAtMost R g δ) (pos : 0 < c) (hc : (d + 2) * c = 1 / 4)
    (mixes : BiasAtMost (neighbor R) (c ^ 3 / 2)) (hδ : δ ≤ c ^ 2 / 2) :
    ∃ g' : X → Y, (unif X).pr (fun x => g x ≠ g' x) ≤ 4 * δ ∧ ∀ ρ ∈ R.support, predict ρ.1 ρ.2 g' = g' := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ * Fintype.card X) one_lt_two
  induction n generalizing g δ with
  | zero =>
    -- Each rule fails at less than one point.
    refine ⟨g, by simpa using h.nonneg, fun ρ hρ => funext fun x => by_contra fun ne => ?_⟩
    have one := ((unif X).mass_le_pr (E := (error ρ g · ≠ 0)) (sub_ne_zero.2 (Ne.symm ne))).trans (h ρ hρ)
    rw [mass_unif, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at one
    linarith
  | succ n ih =>
    obtain ⟨g', close, obeys⟩ := ih (h.halve pos hc mixes hδ) (by linarith [h.nonneg]) (by rw [pow_succ] at hn; linarith)
    have triangle := (unif X).pr_le_add (E := fun x => g x ≠ g' x) (F := fun x => g x ≠ vote R g x)
      (G := fun x => vote R g x ≠ g' x) fun x ne => not_and_or.1 fun same => ne (same.1.trans same.2)
    exact ⟨g', by linarith [h.pr_ne_vote_le], obeys⟩

end DeterminantPCP.Vote
