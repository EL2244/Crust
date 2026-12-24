import WalkingOut.Oracle.Eve.Ideal.Invariants
import Shared.Probability.Entropy.MinEntropy

/-!
# The parties are independent given Eve's view (Section 10.5, step 1)

Everything in an epoch is a function of the view at its start and the randomness of the speaker. So the view is a
condition on Alice's randomness together with a condition on Bob's, and given the view the two are independent. It
follows that Eve predicts Bob's key at least as well as Alice does.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Function
variable {W : Forest} {Cn M : Type} [Finite Cn] [Nonempty Cn]

/-- Eve's output: the most likely output of Bob, given her view. -/
def View.bestGuess (s : View W Cn M) : M := ((s.given true).map (s.output true)).exists_most_likely.choose

theorem View.le_pr_bestGuess (s : View W Cn M) (guess : M) :
    (s.given true).pr (s.output true · = guess) ≤ (s.given true).pr (s.output true · = s.bestGuess) :=
  ((s.given true).map (s.output true)).exists_most_likely.choose_spec.2 guess

namespace Attack
variable (T : Attack W Cn M) {ω ω' : Bool → Cn × W.Config} (e j : ℕ)

theorem fits_view (ω : Bool → Cn × W.Config) (S : Bool) : (T.view ω e j).Fits S (ω S) := by
  induction e, j using T.along_steps with
  | start => rw [view_start]; trivial
  | epoch e ih => rwa [view_epoch]
  | step e j ih =>
    rw [view_step]
    exact ⟨ih, by rintro rfl; rfl⟩

/-- The randomness that leads to a given view is a product of two sets, one for each party. -/
theorem view_eq_iff : T.view ω' e j = T.view ω e j ↔ ∀ S, (T.view ω e j).Fits S (ω' S) := by
  refine ⟨fun same => same ▸ T.fits_view e j ω', ?_⟩
  induction e, j using T.along_steps with
  | start => simp [view_start]
  | epoch e ih => rwa [view_epoch, view_epoch]
  | step e j ih =>
    rw [view_step, view_step]
    intro fits
    rw [ih fun S => (fits S).1, next, (fits _).2 rfl]

/-- **Step (1).** Given Eve's view, the randomness of the two parties is independent. -/
theorem independent_given_view (ω : Bool → Cn × W.Config) :
    (unif _).cond (T.view · e j = T.view ω e j) = Law.pi (T.view ω e j).given := by
  simp only [view_eq_iff]
  rw [unif_pi]
  exact Law.pi_cond fun S => pr_unif_pos ⟨ω S, T.fits_view e j ω S⟩

/-- So in an event of the view and the randomness, one party's randomness may be drawn again given the view. -/
theorem pr_redraw (S : Bool) (E : View W Cn M → (Bool → Cn × W.Config) → Prop) :
    ((unif _).pr fun ω => E (T.view ω e j) ω) =
      (unif _).ex fun ω => ((T.view ω e j).given S).pr fun v => E (T.view ω e j) (update ω S v) := by
  have by_views (f : View W Cn M → (Bool → Cn × W.Config) → ℝ) : ((unif _).ex fun ω => f (T.view ω e j) ω) =
      (unif _).ex fun ω => (Law.pi (T.view ω e j).given).ex (f (T.view ω e j)) := by
    simp only [← independent_given_view]
    exact (Law.ex_ex_cond _ (T.view · e j) f).symm
  classical
  rw [by_views fun s ω => (s.given S).pr fun v => E s (update ω S v)]
  exact (by_views fun s ω => if E s ω then 1 else 0).trans (Law.ex_congr _ fun ω => Law.pr_pi_update _ S _)

/-- **In the ideal experiment Eve has Bob's key at least as often as Alice has.** Given the view, Alice's output is only
another guess at it. -/
theorem bestGuess_beats_alice : ((unif _).pr fun ω => T.finalOutput ω false = T.finalOutput ω true) ≤
    (unif _).pr fun ω => (T.finalView ω).bestGuess = T.finalOutput ω true := by
  unfold finalOutput
  rw [T.pr_redraw T.count 0 true fun s ω => s.output false (ω false) = s.output true (ω true),
    T.pr_redraw T.count 0 true fun s ω => s.bestGuess = s.output true (ω true)]
  refine Law.ex_mono _ fun ω => ?_
  generalize T.view ω T.count 0 = s
  simpa [eq_comm] using s.le_pr_bestGuess (s.output false (ω false))

end Attack
end WalkingOut.Oracle.Ideal
