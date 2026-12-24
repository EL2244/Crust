import Garbling.Blind.Programming.Deferring
import Garbling.Blind.Programming.Preparing
import Garbling.Blind.Programming.Running

/-!
# The programming step

A decoupling step cannot learn an evaluation, because no circuit may run among the decoys. It leaves behind a set `W` of
heavy ones. The programming step makes these plain, so that the next decoupling step can learn them like hashes.

* (P1) The heaviest of them are deferred, and each party reserves those that it expects to be made (`Deferring`). The
  count in `Reserving` shows that the others are hardly ever made.
* (P2) Eve publishes the entries that the circuits are likely to draw (`Preparing`, which uses `HeavyQueries` and
  `Posting`).
* (P3) The garblers take their postponed turns, and list the outputs (`Running`).

Through all this the potential hardly grows (`Updates`, `Shrinking`), and a party who held part of `W` loses some of its
slack (`Slack`). `Poised` describes the states in between.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {S : State σ} {W : Finset GarbledPair} {i k b : ℕ}

/-- **The programming step.** Eve defers the heavy evaluations and programs `W`, which makes the state ready for another
decoupling step. She pays `5 Ψ / d²` for the risk that the parties will make a deferred query, and the slack falls if
they hold part of `W`. -/
theorem program (t : σ.Tuned) (ready : S.Ready i k σ.ρ) (h : S.Decoupled W σ.ε₁ σ.ε₂) (few : W.card ≤ σ.n ^ 390)
    {base a c : ℝ} (hbase : 0 ≤ base) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (done : ∀ S' : State σ, S'.Ready i (k + σ.n ^ 390) σ.ε₄ →
      Wins S' b (base + a * S'.Φ σ.d σ.ε₄ + S'.Γ / σ.ε₅ + c * S'.slack)) :
    Wins S (σ.n ^ 806 + b) (base + a * (S.Φ σ.d σ.ε₄ + σ.drift) + S.Γ / σ.ε₅ + c * (S.slack - S.holding W) +
      5 / σ.d ^ 2 * S.Ψ σ.d σ.ε₄ + σ.inv 5) := by
  have nonneg : 0 ≤ base + (σ.inv 7 + a * (σ.drift / 2)) := by linarith [t.inv_pos 7, mul_nonneg ha t.drift_nonneg]
  -- Working backwards, Eve wins from the start of (P3), then of (P2), and then of (P1).
  have running (S' : State σ) (poised : S'.Poised W i (k + σ.n ^ 390)) (prepared : S'.Prepared W) :=
    poised.wins_run t prepared (base := base) ha hc fun S'' next =>
      (done S'' next).mono le_rfl (by rw [State.loss, State.slackAfter_empty]; linarith)
  have preparing (S' : State σ) (poised : S'.Poised W i (k + σ.n ^ 390)) := poised.wins_prepare t nonneg ha hc running
  refine (h.wins_defer ready t few ha hc preparing).mono ?_ ?_
  · have values : W.card * σ.Λ ≤ σ.n ^ (390 + 415) := by rw [pow_add, t.Λ_eq]; exact Nat.mul_le_mul_right _ few
    have := t.pow_small (390 + 415) 806
    have := t.pow_small 385 806
    omega
  · have slack := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.2 (ready.slackAfter_le h.fresh)) hc
    rw [State.loss]
    linarith [t.inv_small 7 5, t.inv_small 6 5, t.inv_pos 5]

end Garbling.Blind
