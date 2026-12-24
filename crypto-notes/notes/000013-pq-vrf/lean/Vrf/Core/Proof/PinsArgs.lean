import Vrf.Core.Proof.PinsIdeal
import Vrf.Core.Statement.PinsArgs
/-! # Pins on arguments -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
open scoped ENNReal

theorem hashedKeys : HashedKeys := fun _ _ _ => ⟨rfl, rfl⟩
theorem measures : Measures := by
  refine ⟨fun a ε => ⟨fun h => by simpa using h a, fun h b => ?_⟩, ?_, ?_⟩
  · exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (.pure a) b)).trans h
  · play []
  · play [System.foretells]
theorem gapsBlind : GapsBlind := fun M => read_le M _ _ _ (e := false) (fun ⟨_, _, o⟩ => o) (by
    simp [System.real, System.bare, Code.run, req, ← bind_pure_comp, pr_bit, pr_pure]) fun k u _ c => by
  simp only [req, serve_seq, serve_call, mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have c' : Shut M false (r.1.2, r.2) := by
    obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
    have := under_keeps M _ _ c.1 _ _ c.2 d hd
    split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      refine ⟨c.1, ?_⟩
      rw [lawWith_call] at hy
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      simp only [keeps] at hw
      split at hw
      · rw [mem_lawWith_pure.1 hw]; exact this
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hw
        exact (@Function.update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp) _ _).trans this
    · rw [mem_lawWith_pure.1 hr]; exact ⟨c.1, this⟩
  refine le_trans ?_ ((shut_output (μ := fun _ => bit) (h := Env.closed.answer) c' (decide (r.1.1 = none))).trans (half _))
  exact mean_mono _ fun _ _ => by simp
theorem excuses : Excuses := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩
  all_goals play [Scheme.mauls, Ring.forges, Ring.frames, Ring.check]
theorem theft : Theft := by
  refine ⟨?_, ?_⟩ <;> play []
theorem tagKeys : TagKeys := by
  simp [TagKeys, System.real, System.bare, Code.run, each, ← bind_pure_comp, pr_bit, pr_pure]
theorem names : Names := by
  unfold Names; refine_ands
  all_goals play [ncard3, Fin.forall_fin_succ, Fin.exists_fin_succ, Threshold.State.Held, Threshold.mutes, Threshold.stalls]
theorem stills : Stills := by
  refine ⟨fun k h => ?_, fun k h => ?_, ?_⟩
  · obtain ⟨p, pl, e⟩ := h (.inr (.peek ())) ((), []) rfl
    cases p with
    | ret _ => cases e
    | draw _ _ => exact pl
    | ask _ _ => cases e
  · obtain ⟨p, pl, e⟩ := h (.inl ()) (fun _ => (), false) rfl
    cases p with
    | ret _ => cases (Prod.mk.inj (Prod.mk.inj (Prog.ret.inj e)).2).2
    | draw _ _ => cases e
    | ask _ _ => cases e
  · exact (pr_one _ _).2 (by decide)
theorem playedOne : PlayedOne := fun _ _ _ _ _ _ _ _ => by simp [PlayedBy, Played]
theorem needsBoth : NeedsBoth := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun ⟨f, _, h⟩ => ?_⟩
  rotate_right
  · have := h .closed fun _ => pure ()
    exact absurd (this ▸ Env.pr_le_one _ _) (by norm_num)
  all_goals
    try dsimp only
    try rw [System.Sim.delta, game_run]
    simp [aside, mh, nu, System.Sim.game, System.Sim.under, System.pseudorandom, System.test, System.tested, System.answers, System.host,
      System.note, System.Fresh, System.acts, System.Opened, keeps, ← bind_pure_comp, pr_bit, pr_pure, System.real, System.bare, Code.run]
  all_goals norm_num
end Vrf.Core.Pins
