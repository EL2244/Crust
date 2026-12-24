import EvaluationWithoutOT.Dealer.Laws
import EvaluationWithoutOT.Background.Numbers

/-! # Drawing one of the dealer's cells again -/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Dealer Finset Function

variable {d : Dealer} {a : Addr}

/-- The other cells may be drawn first. -/
theorem ex_redraw (h : d.Visible d.levels a) (φ : Session → ℝ) :
    d.service.sessionLaw.ex φ = d.service.sessionLaw.ex fun x => (d.cellLaw a).ex fun b => φ (update x a b) := by
  rw [← d.map_cell h, ← d.indep {a} φ]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => congrArg φ (funext fun a' => ?_)
  by_cases e : a' = a <;> simp [e]

theorem pr_redraw (h : d.Visible d.levels a) (E : Session → Prop) :
    d.service.sessionLaw.pr E = d.service.sessionLaw.ex fun x => (d.cellLaw a).pr fun b => E (update x a b) :=
  ex_redraw h _

theorem cellLaw_tag {m : ℕ} : d.cellLaw (.tag m) = uniformBelow (2 * d.keys ^ 2 + 1) := by
  rw [uniformBelow, dite_eq_left (Nat.succ_pos _)]; rfl

variable (d) in
/-- The probability that `τ = u + 1`. -/
def timeProb (u : ℕ) : ℝ := d.survival u - d.survival (u + 1)

theorem timeProb_nonneg (u : ℕ) : 0 ≤ timeProb d u := sub_nonneg.2 (d.survival_anti u.le_succ)

/-- An expectation may be computed for each value of `τ` separately. -/
theorem ex_by_time (φ : Session → ℝ) : d.service.sessionLaw.ex φ =
    ∑ u ∈ range d.W, timeProb d u * d.service.sessionLaw.ex fun x => φ (update x .time (u + 1)) := by
  rw [ex_redraw (a := .time) trivial, Law.ex_comm]
  rfl

/-- `τ` is one of `1, …, W`. -/
theorem time_range {x : Session} (possible : x ∈ d.service.sessionLaw.support) : 0 < x .time ∧ x .time ≤ d.W := by
  have later (v : ℕ) := (d.pr_cell (a := .time) trivial (v < ·)).trans (d.pr_timeLaw v)
  exact ⟨Law.pr_eq_one_iff.1 ((later 0).trans (by simp [survival, d.W_pos.ne'])) x possible,
    Nat.not_lt.1 (Law.pr_eq_zero_iff.1 ((later d.W).trans (by simp [survival])) x possible)⟩

end EvaluationWithoutOT.Coin
