import EvaluationWithoutOT.Learner.Process.Plan

/-!
# From the process to the real execution

Unless the process has failed, its record and its memories are the real ones. So what we know about the process holds
for the real execution, up to the probability of failure.
-/

namespace EvaluationWithoutOT.Process.Planned

variable {Addr Req Ans Obs V Msg : Type} {E : Setting Addr Req Ans Obs} {D : Dialogue (Query Req) (Answer Ans) V Msg}
  {X : Stage Addr Req Ans Obs V Msg} {plan : Plan Msg Obs} {i m : ℕ} {ω : World Addr V} {δ ε : ℝ}

theorem recordAfter_eq (h : Planned E X i plan) (track : OnTrack E D X i ω) :
    recordAfter E.S E.A E.known D plan i ω = (X ω).σ := by
  rw [recordAfter, track.real]
  exact h.record ω

theorem keepsUp (h : Planned E X i plan) (track : OnTrack E D X i ω)
    (next : OnTrack E D (move E D (D.mover i) X) (i + 1) ω) : KeepsUp E.S E.A E.known E.s D plan i ω where
  free := track.clean.free
  notBehind := by rw [h.recordAfter_eq track, next.real]; exact next.clean.notBehind
  notAhead := by rw [h.recordAfter_eq track, track.real]; exact track.clean.notAhead

/-- Suppose that the sides are nearly independent at this stage, and that the process has probably not failed, now or
after the next move. Then Eve has learned what she should. -/
theorem learns (h : Planned E X i plan) (valid : Valid E X i m) (independent : Independent E D X δ)
    (now : δ + 2 * failure E D X i ≤ ε) (soon : failure E D X i + failure E D (move E D (D.mover i) X) (i + 1) ≤ ε) :
    Learns E.S E.A E.μ E.known E.s D plan i ε where
  indep := by
    obtain ⟨ideal, indep, close⟩ := independent.nearlyIndep Side.memory
    rw [stateLaw, Law.map_map, Law.pr_map] at close
    refine ⟨ideal, indep, ((close_map_map (world E D) _ _).trans close).mono ?_⟩
    -- We pay for a failure twice: the real outcome may differ, and the state may not be good.
    refine le_trans (b := failure E D X i + (δ + failure E D X i)) (add_le_add
      (Law.pr_mono _ fun ω => mt fun track => ?_) (add_le_add le_rfl (Law.pr_mono _ fun ω => mt valid.isGood)))
      (by linarith)
    rw [h.recordAfter_eq track, track.real]
    rfl
  keepsUp := le_trans
    (Law.pr_le_add (world E D) fun _ bad => not_and_or.1 fun ⟨track, next⟩ => bad (h.keepsUp track next)) soon

end EvaluationWithoutOT.Process.Planned
