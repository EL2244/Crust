import WalletProgram.StepOutputsArm
import WalletProgram.OutputEffects
/-! A new act has no request yet. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v u : World P} {i : Nat} {co : N.I}
def Cn (w : World P) : Prop := ∀ r ∈ w.recs, r.ans = none → r.pay.isSome → r.use = true
def Rn (w v : World P) : Prop := .consent ∉ v.alarm → .consent ∉ w.alarm ∧ (Cn w → Cn v)
theorem Rn.refl : Rn w w := fun n => ⟨n, id⟩
theorem Rn.trans (a : Rn w v) (b : Rn v u) : Rn w u := fun n => ⟨(a (b n).1).1, (b n).2 ∘ (a (b n).1).2⟩
theorem Rn.of (a : w.alarm ⊆ v.alarm := by exact fun _ => id) (b : v.recs.map (·.e) = w.recs.map (·.e) := by rfl) : Rn w v := fun n => ⟨mt (a ·) n, fun c r m => by
  obtain ⟨t, m, e⟩ := mem_map.1 (b ▸ mem_map_of_mem m); have : t.e.ans = none → t.e.pay.isSome → t.e.use = true := c t m; rw [e] at this; exact this⟩
theorem rn_close {h old tok os} (l : i < w.hosts.length) : Rn w (close E w i co h old tok os) := by
  unfold close; simp only [ring_def]; generalize Option.elim _ _ _ = g0; generalize hw : World.mk _ _ _ (w.hosts.set i g0) _ _ _ _ _ _ _ _ _ _ = w0
  obtain ⟨_, t, x⟩ := emits_xt (E := E) (co := co) os (show w0.hosts[i]? = some g0 by rw [← hw]; simp [l])
  refine Rn.trans (v := w0) (by subst hw; exact .of fun _ m => by simp [m]) fun n => ⟨mt (x.al ·) n, fun c r m => (mem_append.1 (x.recs ▸ m)).elim (c r) fun m _ => (x.nw r m).2.2 n⟩
theorem rn_feed {x} : Rn w (feed E i co w x) := by unfold feed; split; exact .refl; exact rn_close (List.getElem?_eq_some_iff.1 ‹_›).1
theorem rn_answer {k no} : Rn w (answer E w k co no) := by
  unfold answer; split; exact .refl; split; exact .refl
  simp only [ring_def]; exact fun n => ⟨mt (fun m => by simp [m]) n, fun c r m => (mem_or_eq_of_mem_set m).elim (c r) fun e => by subst e; nofun⟩
theorem rn_fold {α} {f : World P → α → World P} (h : ∀ w a, Rn w (f w a)) : ∀ (l : List α) w, Rn w (l.foldl f w) | [], _ => .refl | a :: l, w => (h w a).trans (rn_fold h l _)
attribute [local irreducible] close feed emit answer
theorem rn_pass {h slow} : Rn w (pass E w i h slow co) := by
  have n (v : World P) (y) : Rn v (pNet E i co v y) := by unfold pNet; split; exact rn_feed; exact .refl
  have b : Rn w (pBeg i h w) := by unfold pBeg; split <;> exact .of
  have o (v : World P) : Rn v (pOld E i co v) := by unfold pOld; split; exact .refl; exact rn_feed
  have r (v : World P) (x) : Rn v (pRep E i h slow co v x) := by
    unfold pRep; split; exact .refl; split; exact .of; exact (rn_answer.trans (.of (b := map_modify' (by exact fun _ => rfl) ..))).trans rn_feed
  rw [pass_eq]; exact ((((((((b.trans (n _ _)).trans (rn_fold (fun _ _ => n _ _) _ _)).trans (rn_fold r _ _)).trans rn_feed).trans (o _)).trans rn_feed).trans rn_feed)).trans .of
theorem rn_move {m} (h : move E w m = some v) : Rn w v := by
  have h0 := h; cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at h
  case boot => obtain ⟨g, _, _, _, l, rfl⟩ := boot_inv h0; exact (Rn.of (b := put_e)).trans (rn_close (List.getElem?_eq_some_iff.1 (put_at (E := E) (h := g) l).1).1)
  case image => obtain ⟨_, _, rfl⟩ := h; exact .of (b := put_e)
  case mine => obtain ⟨_, _, _, _, _, _, rfl⟩ := h; unfold mine; simp only [ring_def]; exact .of fun _ m => by simp [m]
  case act => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; refine .trans ?_ rn_feed; split <;> exact .of
  case lie => subst h; exact fun n => ⟨n, fun c r m => (mem_append.1 m).elim (c r) fun m => by cases mem_singleton.1 m; nofun⟩
  case press => subst h; exact rn_answer
  case reply => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact rn_feed
  case forge => obtain ⟨_, _, _, _, rfl⟩ := h; exact rn_feed
  case pass => obtain ⟨_, _, rfl⟩ := h; exact rn_pass
  case drop => obtain ⟨_, _, rfl⟩ := h; exact .trans (by exact .of) rn_feed
  case mean => obtain ⟨_, _, rfl⟩ := h; exact .of
  case net => obtain ⟨_, rfl⟩ := h; exact rn_feed
  case lose => obtain ⟨_, rfl⟩ := h; exact .of
  case new => obtain ⟨_, rfl⟩ := h; exact .of
  case wait => subst h; exact .of
  all_goals subst h; exact rn_feed
theorem Play.cn (p : Play U E w) (n : .consent ∉ w.alarm) : Cn w := by
  induction p with
  | nil => exact fun _ m => absurd m not_mem_nil
  | cons _ s _ i => obtain ⟨u, ok, a, rfl⟩ := step_inv s; have := ((rn_move a).trans (u := u.ring .live ok) (by rw [ring_def]; exact .of (subset_append_right ..))) n; exact this.2 (i this.1)
/-- any world with w's requests -/
theorem clean_new (f : E.wf = true) (p : Play U E w) (n : .consent ∉ w.alarm) (e : u.recs = w.recs) : CleanL u i w.acts.length := fun r m x => by
  rw [e] at m; refine ⟨fun a => absurd ((p.who r m).1 (a.elim id fun a => p.cn n r m a.1 a.2)) (by omega), fun y a => ?_⟩
  obtain ⟨_, y, z⟩ := (Option.any_eq_true ..).1 y; obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.1 z; obtain ⟨_, _, -, s, -, -, -, t⟩ := (p.winv f).rc _ (mem_map_of_mem m) _ y
  unfold Rec.pay at a; split at a; rotate_left; cases a
  rename_i c; cases c.symm.trans s; obtain ⟨-, _, t, -⟩ := t _ _ rfl; simp [World.pay, x] at t
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.clean_new
