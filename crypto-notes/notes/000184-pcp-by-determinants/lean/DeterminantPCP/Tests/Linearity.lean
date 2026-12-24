import DeterminantPCP.Statements
import DeterminantPCP.Tests.Plurality

/-!
# The linearity test

Lemma 7.4: the test of Blum, Luby and Rubinfeld, together with a test of homogeneity. Each `w` predicts the value
`φ (v + w) - φ w` at `v`. The most popular predictions form an additive function close to `φ`, and an additive function that
respects most scalar multiples respects them all.
-/

noncomputable section

namespace DeterminantPCP

variable {F X : Type} [Field F] [Fintype F] [AddCommGroup X] [Module F X] [Fintype X]

namespace Linearity

section Additivity
omit [Fintype F] [Module F X]

/-- The probability that `φ` fails the test of additivity. -/
def failure (φ : X → F) : ℝ := (unif X).ex fun v => (unif X).pr fun w => φ v + φ w ≠ φ (v + w)

/-- The most popular prediction for the value at `v`. -/
def corrected (φ : X → F) (v : X) : F := plurality (unif X) fun w => φ (v + w) - φ w

theorem pr_ne_corrected_le (φ : X → F) : (unif X).pr (fun v => φ v ≠ corrected φ v) ≤ 2 * failure φ :=
  (pr_table_ne_plurality_le _ _ _ _).trans_eq <| congrArg _ <| Law.ex_congr _ fun _ => Law.pr_congr _ fun _ =>
    not_congr (sub_eq_iff_eq_add.trans eq_comm)

/-- At every point the vote is nearly unanimous. -/
theorem pr_dissent_le (φ : X → F) (v : X) : (unif X).pr (fun w => φ (v + w) - φ w ≠ corrected φ v) ≤ 2 * failure φ := calc
  _ ≤ (unif X).ex fun w' => (unif X).pr fun w => φ (v + w) - φ w ≠ φ (v + w') - φ w' := pr_ne_plurality_le_pr_ne _ _
  _ ≤ (unif X).ex fun w' => (unif X).pr (fun w => φ (v + w') + φ w ≠ φ (v + w' + w)) +
        (unif X).pr fun w => φ w' + φ w ≠ φ (w' + w) := Law.ex_mono _ fun w' => by
    rw [← pr_unif_comp (law_add_left v) fun w => φ w' + φ w ≠ φ (w' + w)]
    refine Law.pr_le_add _ fun w differ => not_and_or.1 fun ⟨first, second⟩ => differ ?_
    rw [add_left_comm, ← add_assoc] at second
    linear_combination second - first
  _ = _ := by
    rw [Law.ex_add, ex_unif_comp (law_add_left v) fun w' => (unif X).pr fun w => φ w' + φ w ≠ φ (w' + w), two_mul, failure]

theorem corrected_add {φ : X → F} (h : 6 * failure φ < 1) (v v' : X) :
    corrected φ (v + v') = corrected φ v + corrected φ v' := by
  have shifted := (pr_unif_comp (law_add_left v') _).trans_le (pr_dissent_le φ v)
  have both := (Law.pr_or_le _ _ _).trans (add_le_add (pr_dissent_le φ v') (pr_dissent_le φ (v + v')))
  obtain ⟨w, -, hw⟩ := Law.exists_not_of_pr_lt_one _ <|
    ((Law.pr_or_le _ _ _).trans (add_le_add shifted both)).trans_lt (by linarith)
  simp only [not_or, ne_eq, not_not, add_assoc] at hw
  linear_combination hw.1 + hw.2.1 - hw.2.2

end Additivity

/-- The probability that `φ` fails the test of homogeneity with the scalar `a`. -/
def failureAt (φ : X → F) (a : Fˣ) : ℝ := (unif X).pr fun v => φ ((a : F) • v) ≠ a * φ v

omit [Fintype F] in
theorem pr_smul (a : Fˣ) (E : X → Prop) : (unif X).pr (fun v => E ((a : F) • v)) = (unif X).pr E :=
  pr_unif_comp (law_bijective (Finite.injective_iff_bijective.1 (smul_right_injective X a.ne_zero))) E

omit [Fintype F] in
theorem failureAt_le (φ ψ : X → F) (a : Fˣ) : failureAt ψ a ≤ failureAt φ a + 2 * (unif X).pr fun v => φ v ≠ ψ v := by
  have differ := (unif X).pr_or_le (fun v => φ ((a : F) • v) ≠ ψ ((a : F) • v)) fun v => φ v ≠ ψ v
  rw [pr_smul a fun v => φ v ≠ ψ v, ← two_mul] at differ
  refine le_trans (Law.pr_le_add _ fun v fails => ?_) (add_le_add le_rfl differ)
  by_contra none
  simp only [not_or, ne_eq, not_not] at none
  exact fails (by rw [← none.2.1, ← none.2.2, none.1])

/-- An additive function that respects three quarters of the scalar multiples respects them all. -/
theorem map_smul_of_additive {ψ : X → F} (add : ∀ v w, ψ (v + w) = ψ v + ψ w) (h : (unif Fˣ).ex (failureAt ψ) < 1 / 4)
    (a : F) (v : X) : ψ (a • v) = a * ψ v := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using add 0 0
  obtain ⟨a, rfl⟩ := ha.isUnit
  -- Write `a` as the quotient of two scalars `b * a` and `b` that seldom fail.
  obtain ⟨b, hb⟩ := (unif Fˣ).exists_le_ex fun b => failureAt ψ b + failureAt ψ (b * a)
  rw [Law.ex_add, ex_unif_comp (law_mul_right a)] at hb
  have quotient : failureAt ψ a ≤ failureAt ψ b + failureAt ψ (b * a) := by
    rw [show failureAt ψ b = _ from (pr_smul a _).symm]
    refine Law.pr_le_add _ fun w fails => not_and_or.1 fun ⟨first, second⟩ => fails (mul_left_cancel₀ b.ne_zero ?_)
    rw [← first, smul_smul, ← mul_assoc, ← Units.val_mul, second]
  -- Then `a` fails on less than half of the space, so `v` is the difference of two points where it does not.
  have shifted : _ = failureAt ψ a := pr_unif_comp (law_add_left v) _
  obtain ⟨w, -, hw⟩ := Law.exists_not_of_pr_lt_one _ <|
    ((Law.pr_or_le _ _ _).trans (add_le_add shifted.le quotient)).trans_lt (by linarith)
  simp only [not_or, ne_eq, not_not, smul_add, add] at hw
  linear_combination hw.1 - hw.2

end Linearity

open Linearity in
/-- **Lemma 7.4.** A function is close to a linear form, in proportion to how often it fails the two tests. -/
theorem linearityTest (φ : X → F) : ∃ ψ : X →ₗ[F] F, (unif X).pr (fun v => φ v ≠ ψ v) ≤
    20 * ((unif (X × X)).pr (fun p => φ p.1 + φ p.2 ≠ φ (p.1 + p.2)) +
      (unif (Fˣ × X)).pr fun p => φ ((p.1 : F) • p.2) ≠ p.1 * φ p.2) := by
  rw [pr_unif_prod, pr_unif_prod]
  change ∃ ψ : X →ₗ[F] F, _ ≤ 20 * (Linearity.failure φ + (unif Fˣ).ex (failureAt φ))
  have additivity : 0 ≤ Linearity.failure φ := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have homogeneity : 0 ≤ (unif Fˣ).ex (failureAt φ) := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  rcases le_or_gt 1 (20 * (Linearity.failure φ + (unif Fˣ).ex (failureAt φ))) with large | small
  · exact ⟨0, (Law.pr_le_one _ _).trans large⟩
  have close := pr_ne_corrected_le φ
  have add := corrected_add (φ := φ) (by linarith)
  have scalars := (unif Fˣ).ex_mono (failureAt_le φ (corrected φ))
  rw [Law.ex_add, Law.ex_const] at scalars
  exact ⟨⟨⟨corrected φ, add⟩, map_smul_of_additive add (by linarith)⟩, close.trans (by linarith)⟩

end DeterminantPCP
