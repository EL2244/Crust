import Shared.Probability.Basic

/-!
# Plurality values

A cheater's table is repaired by a vote. These are the two inequalities (5.1) about its winner.
-/

noncomputable section

namespace DeterminantPCP

variable {Ω Y : Type} (μ : Law Ω) (ξ : Ω → Y)

theorem exists_plurality : ∃ y, ∀ a, μ.pr (ξ · = a) ≤ μ.pr (ξ · = y) := by
  obtain ⟨ω, -, best⟩ := μ.support.exists_max_image (fun ω => μ.pr (ξ · = ξ ω)) μ.support_nonempty
  refine ⟨ξ ω, fun a => ?_⟩
  rcases le_or_gt (μ.pr (ξ · = a)) 0 with never | sometimes
  · exact never.trans (μ.pr_nonneg _)
  · obtain ⟨ω', hω', rfl⟩ := Law.pr_pos_iff.1 sometimes
    exact best ω' hω'

/-- A most likely value of the random variable `ξ`. -/
def plurality : Y := (exists_plurality μ ξ).choose

/-- No guess is wrong less often than the plurality value. -/
theorem pr_ne_plurality_le (a : Y) : μ.pr (ξ · ≠ plurality μ ξ) ≤ μ.pr (ξ · ≠ a) := by
  have : μ.pr (ξ · = a) ≤ μ.pr (ξ · = plurality μ ξ) := (exists_plurality μ ξ).choose_spec a
  simp only [ne_eq, μ.pr_not]
  linarith

/-- A vote differs from the winner no more often than two independent votes differ. -/
theorem pr_ne_plurality_le_pr_ne : μ.pr (ξ · ≠ plurality μ ξ) ≤ μ.ex fun ω' => μ.pr (ξ · ≠ ξ ω') :=
  (μ.ex_const _).ge.trans (μ.ex_mono fun ω' => pr_ne_plurality_le μ ξ (ξ ω'))

/-- A value that does not win gets at most half of the votes. -/
theorem half_le_pr_ne {a : Y} (ha : a ≠ plurality μ ξ) : 1 / 2 ≤ μ.pr (ξ · ≠ a) := by
  have : μ.pr (ξ · = a) ≤ μ.pr (ξ · ≠ plurality μ ξ) := μ.pr_mono fun ω h => h ▸ ha
  linarith [pr_ne_plurality_le μ ξ a, show μ.pr (ξ · ≠ a) = _ from μ.pr_not _]

/-- If a vote is held at each place of a table, few places change unless many votes disagree with the table. -/
theorem pr_table_ne_plurality_le {X : Type} (ν : Law X) (f : X → Y) (vote : X → Ω → Y) :
    ν.pr (fun x => f x ≠ plurality μ (vote x)) ≤ 2 * ν.ex fun x => μ.pr (vote x · ≠ f x) := by
  rw [← ν.ex_const_mul]
  exact ν.pr_le_ex (fun x => mul_nonneg zero_le_two (μ.pr_nonneg _)) fun x hx => by linarith [half_le_pr_ne μ (vote x) hx]

end DeterminantPCP
