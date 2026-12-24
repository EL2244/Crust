import WalletProgram.ActReachesDevice
import WalletProgram.MoveInduction
/-! Requests are remembered only for files that are kept. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {v z : World P}
attribute [local irreducible] close feed emit answer
/-- what boot gives and steps keep holds of every host -/
theorem Mid.pure {Q : P.St → Prop} (b : ∀ g fs a r, Q (P.boot g fs a r).1) (s : ∀ x t co i, Q x → Q (P.step x t co i).1) (f : E.wf = true) (m : Mid U E z v) : ∀ h ∈ v.hosts ++ v.snaps, Q h.st :=
  (m.ind (I := fun w => ∀ h ∈ w.hosts ++ w.snaps, Q h.st) f nofun fun w v _ i _ p _ _ => by
    have e {v : World P} (a : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e) (c : v.snaps = w.snaps) : ∀ h ∈ v.hosts ++ v.snaps, Q h.st := fun h u =>
      (mem_append.1 u).elim (fun u => let ⟨g, x, y⟩ := a h u; (show g.st = h.st from congrArg HE.st y) ▸ i g x) fun u => i h (mem_append_right _ (c ▸ u))
    have n {u v : World P} {j g} (a : ∀ k, k ≠ j → v.hosts[k]? = u.hosts[k]?) (b : v.hosts[j]? = some g) (c : v.snaps = w.snaps ++ [g]) (q : Q g.st) (r : ∀ h ∈ u.hosts, Q h.st) : ∀ h ∈ v.hosts ++ v.snaps, Q h.st := fun h x => by
      rcases mem_append.1 x with x | x; obtain ⟨k, x⟩ := mem_iff_getElem?.1 x; by_cases y : k = j; (cases b.symm.trans (y ▸ x); exact q); exact r h (mem_of_getElem? (a k y ▸ x))
      rcases mem_append.1 (c ▸ x) with x | x; exact i h (mem_append_right _ x); exact mem_singleton.1 x ▸ q
    cases p with
    | soft a => exact e a.hosts a.same.2.2.1 | answer => exact e (hosts_e answer_eq.2.1) answer_eq.1.2.2.2.1 | mine => exact e (hosts_e mine_e.2) mine_e.1.2.2.2.1
    | feed a => obtain ⟨g, d⟩ := feed_fed (E := E) a; exact n d.oth d.new d.snaps (d.st ▸ s _ _ _ _ (i _ (mem_append_left _ (mem_of_getElem? a)))) fun h u => i h (mem_append_left _ u)
    | boot a =>
      simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, grd, Bool.and_eq_true, decide_eq_true_eq] at a; obtain ⟨_, l, a⟩ := a
      generalize hh : Host.mk .. = h at a; have q : Q h.st := hh ▸ b ..; have pa := put_at (E := E) (h := h) l.1.1
      obtain ⟨g, d⟩ := close_cl (E := E) (h := h) (List.getElem?_eq_some_iff.1 pa.1).1; rw [a] at d
      exact n d.oth d.new d.snaps ((show g.st = h.st from congrArg (·.2.1) d.lv) ▸ q) fun y u => (pa.2.1 y u).elim (· ▸ q) fun u => i y (mem_append_left _ u)).1
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram.Op
open LedgerRules.HostCore List
variable {E : Env} {c : Ctx E} {s t : State E} {q : E.Q}
def rids (s : State E) := s.pend.map (·.rid)
def TR (s : State E) : Prop := ∀ x ∈ s.tried, x.1 ∈ rids s ∧ s.core.isSome
def Tk (s t : State E) : Prop := rids t = rids s ∧ (TR s → TR t)
theorem upd_rids : rids (s.upd q) = rids s := by simp only [rids, State.upd, map_map]; exact map_congr_left fun x _ => by simp only [Function.comp]; split <;> simp [*]
theorem Tk.of (a : rids t = rids s := by first | rfl | exact upd_rids) (b : t.tried ⊆ s.tried := by exact fun _ => id) (d : s.core.isSome → t.core.isSome := by first | exact id | exact fun _ => rfl) : Tk s t := ⟨a, fun h x m => ⟨a ▸ (h x (b m)).1, d (h x (b m)).2⟩⟩
theorem Tk.trans {u} (a : Tk s t) (b : Tk t u) : Tk s u := ⟨b.1.trans a.1, b.2 ∘ a.2⟩
theorem form_tk {f n} : Tk s (form c s q f n).1 := by
  unfold form arm; dsimp only; repeat' split
  all_goals exact .of
theorem poll_tk (m : q.rid ∈ rids s) : Tk s (poll c s q).1 := by
  unfold poll; split; exact .of; rename_i o; refine ⟨upd_rids, fun h x u => ?_⟩; erw [upd_rids]
  rcases mem_append.1 u with u | u; obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact ⟨m, (congrArg _ (on_corz (Option.filter_eq_some_iff.1 o).1)).trans rfl⟩; exact h x u
theorem care_tk (m : q.rid ∈ rids s) : Tk s (care c q s).1 := by
  unfold care; split; exact .of; dsimp only; repeat' split
  all_goals first | exact form_tk | exact poll_tk m | exact form_tk (s := { s with told := _ }) | exact .of
theorem fire_tk {h} : Tk s (fire c h s).1 := by
  unfold fire arm; repeat' (first | split | dsimp only)
  all_goals first | exact form_tk (s := { s with held := _ }) | exact .of (upd_rids (s := { s with held := _ })) | exact .of
theorem each_tk {α} {f : α → State E → R E} {l} (h : ∀ a ∈ l, ∀ t, rids t = rids s → Tk t (f a t).1) : Tk s (each l s f).1 := by
  unfold each; have : Tk s ((s, []) : R E).1 := .of; generalize ((s, []) : R E) = r at this
  induction l generalizing r with | nil => exact this | cons a l i => exact i (fun b m => h b (mem_cons_of_mem _ m)) _ (this.trans (h a mem_cons_self _ this.1))
theorem cares_tk (e : rids t = rids s) : Tk t (each s.pend t (care c)).1 := each_tk fun _ m _ u => care_tk (u ▸ e ▸ mem_map_of_mem m)
theorem side_tk {m} : Tk s (side c s m).1 := by unfold side; split <;> exact .of
theorem tend_tr {k} : TR (tend c s k).1 := by
  unfold tend; refine ((side_tk.trans (each_tk fun _ _ _ _ => fire_tk)).trans (cares_tk rfl)).2 fun x m => ⟨?_, rfl⟩
  obtain ⟨q, a, b⟩ := any_eq_true.1 (mem_filter.1 m).2; exact mem_map.2 ⟨q, a, of_decide_eq_true b⟩
theorem go_tr {k} (m : q ∈ s.pend) (h : TR s) : TR (go c s k q).1 := by
  unfold go; extract_lets y _ t; have : Tk s t := .of (upd_rids.trans (by simp [rids, Function.comp_def])) filter_sublist.subset
  split; exact form_tk.2 (this.2 h); exact (poll_tk (this.1 ▸ mem_map_of_mem (f := (·.rid)) m)).2 (this.2 h)
theorem pay_tr {k x} (h : TR s) : TR (pay c s k x).1 := by
  unfold pay; repeat' (first | split | dsimp only)
  all_goals first | exact h | exact (poll_tk (by simp [rids])).2 fun x m => ⟨by have := (h x m).1; simp only [rids, map_append, map_map] at this ⊢; exact mem_append_left _ this, rfl⟩
theorem keys_tr {k} (h : TR s) : TR (keys s k).1 := by unfold keys; split; exact h; exact fun x m => absurd (h x m).2 ‹_›
theorem elim_tr {α} {o : Option α} {a : R E} {f} (x : TR a.1) (y : ∀ u ∈ o, TR (f u).1) : TR (o.elim a f).1 := by cases o; exact x; exact y _ rfl
theorem act_tr (h : TR s) (i) : TR (act c s i).1 := by
  cases i
  case user u =>
    cases u <;> simp only [act, user] <;> repeat' (first | split | dsimp only)
    all_goals first | exact h | exact side_tk.2 h | exact (cares_tk (t := { s with ok := _ }) rfl).2 h | contradiction | exact fun x m => (h x m).imp_right (Option.isSome_map.trans ·) | skip
    all_goals first | exact elim_tr (pay_tr h) fun _ m => go_tr (mem_reverse.1 (mem_of_find?_eq_some m)) h | exact elim_tr h fun _ m => go_tr (mem_of_find?_eq_some m) h | exact elim_tr h fun _ _ => pay_tr h | skip
    rename_i i; cases s.file i; exact h; exact (Tk.of (s := s)).2 h
  case wake => exact (each_tk fun _ _ _ _ => fire_tk).2 h
  case made => simp only [act]; split; rotate_left; exact h; cases s.file _ <;> exact elim_tr ((Tk.of (s := s)).2 h) fun _ _ => (Tk.of (s := s)).2 h
  case pressed =>
    simp only [act]; split; rotate_left; exact h; rename_i q _ f; have m : q.rid ∈ rids s := mem_map_of_mem (mem_of_find?_eq_some f); simp only [R.then]; repeat' split
    all_goals first | exact h | exact (poll_tk (by exact m)).2 (by exact h) | exact form_tk.2 ((Tk.of (s := s) (upd_rids (s := { s with asked := _ }))).2 h) | exact (Tk.of (s := s) (upd_rids (s := { s with asked := _ }))).2 h
  all_goals simp only [act, R.then]; repeat' (first | split | dsimp only)
  all_goals first | exact h | exact side_tk.2 h | exact tend_tr | exact elim_tr h fun _ _ => keys_tr h
theorem step_tr (h : TR s) (i) : TR (step c s i).1 := by
  unfold step R.then; dsimp only; generalize e : (if c.now < s.seen ∨ s.seen + E.gap < c.now then _ else _ : State E) = t
  have : TR t := by subst e; split; exact (Tk.of (s := s) (by simp only [rids, map_map]; exact map_congr_left fun q _ => by simp only [Function.comp, shut]; split <;> rfl) (d := (Option.isSome_map.trans ·))).2 h; exact h
  split <;> exact act_tr this i
variable {N : HushGames.Net} {L : Link N E} {g : HushGames.Cfg N} {h : Host L g} {n : Nat} {co : E.I} {a : L.Eg → E.A}
theorem fold_tr {α} {f : Host L g → α → Host L g} (x : ∀ b y, TR b.s → TR (f b y).s) : ∀ (l : List α) {b}, TR b.s → TR (l.foldl f b).s | [], _, y => y | _ :: l, _, y => fold_tr x l (x _ _ y)
theorem emit_tr (h : Host L g) (o) (x : TR h.s) : TR (h.emit n co a o).s := by
  unfold Host.emit; repeat' split
  all_goals first | exact x | exact step_tr x _
theorem run_tr (x : TR h.s) {i} : TR (h.run n co a i).s := fold_tr emit_tr _ (step_tr x i)
theorem lane_tr (x : TR h.s) {m} : TR (h.lane n co m).s := fold_tr (fun _ _ y => run_tr y) _ x
attribute [local irreducible] Host.run Host.lane in
theorem hstep_tr (x : TR h.s) (i) : TR (h.step n co i).s := by
  unfold Host.step; dsimp only; split
  case h_1 => split; rotate_left; exact x; split; refine run_tr (run_tr ?_); all_goals refine run_tr (fold_tr ?_ _ ?_); exact fun _ _ y => run_tr y; exact x
  case h_2 => cases Option.bind _ _; exact x; exact run_tr (by exact x)
  case h_6 => cases h.s.core; exact x; exact run_tr x
  all_goals first | exact x | exact run_tr x | exact lane_tr x | exact run_tr (lane_tr x) | exact fold_tr (fun _ _ y => run_tr y) _ x
theorem mid_tr {U G z v} (f : G.wf = true) (m : HushGames.Mid (P := L.prog) U G z v) : ∀ h ∈ v.hosts ++ v.snaps, TR h.st.2.s :=
  m.pure (P := L.prog) (Q := fun s => TR s.2.s) (fun g _ _ _ => by simp only [Link.prog]; split; refine run_tr ?_; all_goals exact fold_tr emit_tr _ nofun) (fun s _ _ i x => hstep_tr (h := { s.2 with out := [] }) x i) f
end LedgerRules.ConsentProgram.Op
