import Garbling.Blind.Decoupling.Cleanup
import Garbling.Blind.Decoupling.Resampling

/-!
# The state after a decoupling step

The learning succeeds unless the learner is unfinished or some query is held by many views, so the aborts cost Eve
little (Lemma A.12). The resampling keeps the law of each view, and nearly keeps that of the two together. So the
quantities `slack` and `Γ`, which depend only on the real views, hardly grow.
-/

noncomputable section
namespace Garbling.Blind.State
open Classical Crowd

variable {σ : Setting} {S : State σ} {P : Seating} {ε ε₂ ρ δ : ℝ} {h i k price : ℕ}

/-- When no probe is worth making, the plain queries and the doubletons are light. -/
theorem learned_of_finished (proper : S.Proper) {R : (S.crowd P).Record} (finished : R.Finished)
    (calm : ¬∃ p q, ρ < (R.posterior p).pr (S.board.Carries · q)) : (S.learn P R).Learned P.threshold ρ where
  plain p q deferred plain := by
    refine le_trans (Law.pr_mono_support _ fun w mem holds => ?_) (finished.le p (.look q))
    have secret : ¬(q ∈ S.board.pub ∨ q ∈ R.pub) := fun h => holds.1 (.inl (Finmap.mem_union.2 h))
    rcases holds.2 with listed | ⟨e, -, eq, no, -⟩ | reserved
    · obtain ⟨a, get⟩ := Finmap.mem_iff.1 listed
      exact ⟨q, a, Board.lookup_learnable.2 ⟨get, plain, deferred, mt .inl secret⟩, rfl, mt .inr secret⟩
    · exact absurd (plain e eq) no
    · exact absurd ((proper.views p w (support_posterior (K := S.crowd P) mem)).reserved_subset reserved) deferred
  doubletons p e e' := by
    refine le_trans (Law.pr_mono _ ?_) (finished.le p (.test e e'))
    rintro w ⟨ne, z, ⟨secret, a, get, m⟩, -, a', get', m'⟩
    obtain rfl := Option.some.inj (get.symm.trans get')
    obtain ⟨old, new⟩ := not_or.1 (Finmap.mem_union.not.1 secret)
    exact ⟨_, a, Board.lookup_learnable.2 ⟨get, proper.board.learnable_garble old⟩, ⟨ne, z, rfl, m, m'⟩, new⟩
  light p q deferred := le_trans (Law.pr_mono _ fun _ holds => ⟨Board.Holds.of_publish holds, deferred⟩)
    (not_lt.1 fun lt => calm ⟨p, q, lt⟩)

/-- The learning rarely fails. -/
theorem pr_not_learned_le {m : ℕ} (proper : S.Proper) (room : m + 1 ≤ P.G * ρ) :
    ((S.crowd P).runs.pr fun r => ¬(S.learn P r.final).Learned P.threshold ρ) ≤
      ((S.crowd P).runs.pr fun r => ¬r.final.Finished) +
        P.G * (S.crowd P).views.pr ((S.crowd P).Crowded S.board.Carries m) := by
  have heavy : ((S.crowd P).runs.pr fun r => ∃ p q, ρ < (r.final.posterior p).pr (S.board.Carries · q)) ≤
      P.G * (S.crowd P).views.pr ((S.crowd P).Crowded S.board.Carries m) :=
    (unif (Fin P.M)).ex_le_const fun s =>
      pr_weight_gt_le (K := S.crowd P) (X := S.board.Carries) room ((S.crowd P).time s)
  refine le_trans (Law.pr_le_add _ ?_) (add_le_add le_rfl heavy)
  exact fun r failed => (Classical.em _).symm.imp_right fun finished =>
    not_not.1 fun calm => failed (learned_of_finished proper finished calm)

/-- Every state that the step can lead to is ready for a programming step or a closing step. -/
theorem Ready.of_mem_decoupled (ready : S.Ready i k ε) (nonneg : 0 ≤ ρ) (le : P.threshold ≤ ε₂)
    (room : 2 * (σ.n + h * ((h + k) * P.threshold)) < h * ε₂) {S' : State σ} (mem : S' ∈ (S.decoupled P ε₂ ρ).support) :
    S'.Ready i k ρ ∧ ∃ W, W.card ≤ h ∧ S'.Decoupled W P.threshold ε₂ := by
  obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 mem
  have proper := ready.proper.learn (P := P) ((S.crowd P).time r.1) r.2
  exact ⟨⟨proper.abortIf _, ready.settled.publish _, ready.round, ready.prog,
    fun p q deferred => weight_cleanup_le nonneg fun learned => learned.light p q deferred⟩,
    _, proper.card_pending_le ready.prog room, proper.decoupled P.threshold_pos.le le⟩

/-- For each party, the aborts cost the probability of a doubleton and that of a failure. -/
theorem Ready.leads_decoupled (ready : S.Ready i k ε) (room : 2 * (σ.n + h * ((h + k) * P.threshold)) < h * ε₂)
    (leads : Leads S ((S.crowd P).runs.map fun r => S.learn P r.final) price δ) {fail : ℝ}
    (rare : ((S.crowd P).runs.pr fun r => ¬(S.learn P r.final).Learned P.threshold ρ) ≤ fail) :
    Leads S (S.decoupled P ε₂ ρ) price (δ + 2 * (h * ((h + k) * P.threshold) + fail)) := by
  have pos := P.threshold_pos
  refine (leads.bind (ν := fun S' => .pure (S'.cleanup P.threshold ε₂ ρ)) fun S' _ => leads_abortIf S' _).mono le_rfl
    (add_le_add le_rfl ?_)
  rw [Law.ex_sum]
  refine (Finset.sum_le_sum (g := fun _ => h * ((h + k) * P.threshold) + fail) fun p _ => ?_).trans
    (by rw [Finset.sum_const, Finset.card_univ, card_party, nsmul_eq_mul]; norm_num)
  refine ((S.crowd P).runs.ex_le_add_pr (by positivity) (fun _ => Law.pr_le_one _ _) fun r learned => ?_).trans
    (add_le_add le_rfl rare)
  have small := (ready.proper.learn (P := P) ((S.crowd P).time r.1) r.2).card_pending_le (ρ := ρ) ready.prog room
  refine (Law.pr_mono _ fun _ h => h.resolve_left learned).trans ?_
  exact ((not_not.1 learned).pr_runsTwice_le ready.prog small p).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 small) (by positivity))

/-- Nothing is reserved in the step, so only the resampling can make a common reserved query more likely. -/
theorem ex_Γ_le (close : S.Resamples P δ) : (S.decoupled P ε₂ ρ).ex Γ ≤ S.Γ + δ := by
  let Common (v : Party → View σ) := ∃ q, ¬S.board.Public q ∧ ∀ p, q ∈ (v p).reserved
  refine le_trans ((S.crowd P).runs.ex_mono fun r => ?_) ((Close.pr_le (Close.symm close) fun x => Common x.2).trans
    (add_le_add ((unif (Fin P.M)).ex_le_const fun _ => ?_) le_rfl))
  · show Γ ((S.learn P r.final).cleanup P.threshold ε₂ ρ) ≤ (S.learn P r.final).views.pr Common
    simp only [Γ, State.views, cleanup, abortIf]
    rw [Law.pi_map, Law.pr_map]
    exact Law.pr_mono _ fun v ⟨q, secret, both⟩ =>
      ⟨q, fun h => secret (h.publish _), fun p => (View.mem_reserved_abortIf.1 (both p)).2⟩
  · rw [Γ, ← map_real (P := P)]
    exact (S.crowd P).views.ex_mono fun u =>
      (σ.table.ex_const (if Common fun p => u ((S.crowd P).real p) then 1 else 0)).le

/-- The slack depends on one view at a time, so the resampling does not change its mean at all. -/
theorem ex_slack_le : (S.decoupled P ε₂ ρ).ex slack ≤ S.slack := by
  refine (Law.ex_sum _ _ _).trans_le (Finset.sum_le_sum fun p _ => (unif (Fin P.M)).ex_le_const fun s => ?_)
  refine le_trans ((S.crowd P).sample.ex_mono fun ω => (((S.crowd P).record _ ω).posterior p).ex_mono fun w => ?_)
    ((ex_posterior (K := S.crowd P) ((S.crowd P).time s) p fun _ w => S.board.slack w).trans
      (ex_seat ((S.crowd P).real p) fun w => S.board.slack w)).le
  show (S.board.slack (w.abortIf _) : ℝ) ≤ _
  unfold View.abortIf
  split_ifs
  · exact Nat.cast_le.2 (by simp [Board.slack, View.abort])
  · exact le_rfl

end Garbling.Blind.State
