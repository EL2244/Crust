import WalletProgram.TrackedFileInputLemmas
/-! A word of the user: no screen, no form; a request for a new txid comes from a new file. -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (Net Cfg Shows)
section
variable {E : Env} {c : Ctx E} {s : State E} {k : St E.sys} {q : E.Q}
def Nb : Out E → Prop | .note _ | .ask .. | .timer _ | .save | .planned .. | .press .. | .job .. | .make .. => True | _ => False
def Np : Out E → Prop | .note _ | .ask .. | .timer _ => True | _ => False
def HasA (r n : E.I) (s : State E) : Prop := (∃ y ∈ s.pend, y.rid = r) ∧ ∀ y ∈ s.pend, y.rid = r → y.aid = n
theorem HasA.upd {r n} (a : HasA r n s) (e : q.rid = r → q.aid = n) : HasA r n (s.upd q) :=
  ⟨let ⟨y, m, z⟩ := a.1; ⟨_, mem_map_of_mem m, by split <;> simp_all⟩, fun y m z => by obtain ⟨x, u, rfl⟩ := mem_map.1 m; revert z; split; exact e; exact a.2 x u⟩
theorem form_nb {f n} : (∀ o ∈ (form c s q f n).2, Nb o ∧ ∀ a b d e, o ≠ .press a b d e) ∧ (HasA q.rid q.aid s → HasA q.rid q.aid (form c s q f n).1) := by
  unfold form; split; exact ⟨nofun, id⟩; dsimp only; split; exact ⟨by simp [Nb], fun a => a.upd fun _ => rfl⟩
  split <;> refine ⟨fun o m => ?_, fun a => a.upd (q := { q with sent := _, deleg := false }) fun _ => rfl⟩ <;> cases mem_singleton.1 m; exact ⟨trivial, nofun⟩; split <;> exact ⟨trivial, nofun⟩
theorem poll_nb : let x := poll c s q; (∀ o ∈ x.2, Np o ∨ ∃ k ∈ s.core, ∃ d ∈ s.cards, ∃ rd b, E.cdAcct d.2 = E.acct q.plan ∧ o = .press d.1 q.rid (E.req c.a k.k q.plan rd d.2) b) ∧
    (x.1.pend = s.pend ∨ ∃ n, x.1.pend = (s.upd { q with sent := n }).pend) ∧ x.1.held = s.held ∧ x.1.core = s.core ∧ x.1.cards = s.cards ∧ x.1.sg = s.sg := by
  unfold poll; split; exact ⟨nofun, .inl rfl, rfl, rfl, rfl, rfl⟩
  rename_i k e; refine ⟨?_, .inr ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩; dsimp only; generalize hl : take _ _ = l; split; simp [Np]
  intro o m; obtain ⟨x, u, rfl⟩ := mem_map.1 m; have u := mem_of_mem_take (hl ▸ (mem_zipIdx_iff_getElem?.1 u |> mem_of_getElem?)); generalize E.num _ = n at u
  have pm {l : List (Nat × E.Cd)} : (l.rotateLeft n).Perm l := by unfold rotateLeft; dsimp only; split; rfl; exact perm_append_comm.trans (by simp)
  have u := mem_filter.1 (pm.mem_iff.1 u); exact .inr ⟨k, on_core' (Option.filter_eq_some_iff.1 e).1, x.1, u.1, _, _, by have := u.2; simp at this; exact this.1.1.1, rfl⟩
theorem poll_b : ∀ o ∈ (poll c s q).2, Nb o := fun o m => (poll_nb.1 o m).elim (by unfold Np; split <;> simp [Nb]) (by rintro ⟨_, _, _, _, _, _, _, rfl⟩; trivial)
def Idle (s : State E) (x : R E) : Prop := x.1.pend = s.pend ∧ x.1.held = s.held ∧ x.1.core = s.core ∧ x.1.cards = s.cards ∧ x.1.sg = s.sg ∧ ∀ o ∈ x.2, Np o
/-- the file q is new -/
def IsNew (c : Ctx E) (s : State E) (y : E.Act) (x : R E) : Prop := ∃ k l, ∃ q : E.Q, s.on c = some k ∧ (∃ P rd, k.pick (clk c s) P (askOf c s k y) rd = some l) ∧ E.build c.a k.k k.v.chain y (l.map (·.x)) (s.cards.map (E.place ·.2)) c.co = some q.plan ∧
  (q.aid = E.aid y ∧ q.sigs = [] ∧ q.his = (none, none, 0) ∧ q.stop = false ∧ q.nay = false) ∧ (∀ z ∈ s.pend, z.rid ≠ q.rid ∧ E.txid z.plan ≠ E.txid q.plan) ∧
  x.1.pend.filter (·.rid = q.rid) = [q] ∧ (∀ z ∈ x.1.pend, z = q ∨ ∃ u ∈ s.pend, u.plan = z.plan) ∧ x.1.held = s.held ∧ x.1.core = k.act (E.sys.rid q) ∧ x.1.cards = s.cards ∧ x.1.sg = s.sg ∧ k.v.due q = true ∧
  ∀ o ∈ x.2, Nb o ∧ (∀ a b d e f g, o ≠ .make a b d e f g) ∧ ∀ m j z b, o = .press m j z b → j = q.rid ∧ ∃ d rd, (m, d) ∈ s.cards ∧ E.cdAcct d = E.acct q.plan ∧ z = E.req c.a k.k q.plan rd d
theorem pay_new {y} (o : s.on c = some k) : Idle s (pay c s k y) ∨ IsNew c s y (pay c s k y) := by
  unfold pay; extract_lets t rd A pp ask; repeat' (first | split | extract_lets)
  all_goals first | exact .inl ⟨rfl, rfl, rfl, rfl, rfl, by simp [ask, Np]⟩ | skip
  all_goals
    rename_i l e _ _ _ q f z pr; obtain ⟨f, g⟩ := Option.filter_eq_some_iff.1 f; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq, State.file, Option.isNone_iff_eq_none, find?_eq_none] at g
    simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at f; obtain ⟨-, p, f, hq⟩ := f; simp only [z, R.then] at pr ⊢; generalize ht : State.mk .. = t at pr; have P := poll_nb (c := c) (s := t) (q := q)
    have tc : t.core = k.act (E.sys.rid q) := ht ▸ rfl; have fl : t.pend.filter (·.rid = q.rid) = [q] := by subst ht; simp only [filter_append, filter_map]; rw [filter_eq_nil_iff.2 (by simpa using g.1)]; simp
    have tm : ∀ z ∈ t.pend, z = q ∨ ∃ u ∈ s.pend, u.plan = z.plan := by subst ht; intro z m; exact (mem_append.1 m).symm.imp mem_singleton.1 fun m => by obtain ⟨u, m', rfl⟩ := mem_map.1 m; exact ⟨u, m', rfl⟩
    have du : k.v.due q = true := by
      unfold poll at pr; split at pr; simp at pr; rename_i j e; obtain ⟨e, w⟩ := Option.filter_eq_some_iff.1 e; cases (on_core' e).symm.trans tc; simp only [Bool.and_eq_true] at w; exact w.1.2
    obtain ⟨n, e1, e2⟩ : ∃ n, (poll c t q).1.pend.filter (·.rid = q.rid) = [{ q with sent := n }] ∧ ∀ z ∈ (poll c t q).1.pend, z = { q with sent := n } ∨ ∃ u ∈ s.pend, u.plan = z.plan := by
      rcases P.2.1 with u | ⟨n, u⟩ <;> rw [u]; exact ⟨q.sent, fl, tm⟩
      exact ⟨n, by rw [upd_fil, fl]; simp, fun z m => by obtain ⟨u, m', rfl⟩ := mem_map.1 m; split; exact .inl rfl; exact .inr ((tm u m').resolve_left (by rintro rfl; contradiction))⟩
    refine .inr ⟨k, l, { q with sent := n }, o, ⟨_, _, (Option.filter_eq_some_iff.1 e).1⟩, hq ▸ f, hq ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun z m => ⟨g.1 z m, g.2 z m⟩, e1, e2, P.2.2.1.trans (ht ▸ rfl), P.2.2.2.1.trans tc, P.2.2.2.2.1.trans (ht ▸ rfl),
      P.2.2.2.2.2.trans (by subst ht; simp only [State.sg, on_core' o]; rfl), du, fun w m => (mem_append.1 m).elim (by simp only [mem_cons, not_mem_nil, or_false]; rintro (rfl | rfl) <;> simp [Nb]) fun m => ⟨poll_b w m, ?_⟩⟩
    rcases P.1 w m with u | ⟨j, u, d, dm, r, _, a, rfl⟩; exact ⟨by rintro _ _ _ _ _ _ rfl; exact u, by rintro _ _ _ _ rfl; exact u.elim⟩
    cases tc.symm.trans u; exact ⟨nofun, by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, d.2, r, by subst ht; exact dm, a, rfl⟩⟩
def Again (s : State E) (n : E.I) (x : R E) : Prop := ∃ q ∈ s.pend, HasA q.rid n x.1 ∧ ∀ o ∈ x.2, Nb o ∧ ∀ m j z b, o = .press m j z b → ∃ a k rd d, z = E.req a k q.plan rd d
theorem go_again (m : q ∈ s.pend) : Again s q.aid (go c s k q) := by
  refine ⟨q, m, ?_⟩; unfold go; extract_lets x t0 t
  have a : HasA x.rid x.aid t := ⟨⟨_, mem_map_of_mem (mem_map_of_mem m), by simp [x]⟩, fun y u z => by obtain ⟨w, -, rfl⟩ := mem_map.1 u; split at z <;> simp_all⟩
  split; exact ⟨form_nb.2 a, fun o u => (form_nb.1 o u).imp_right fun z _ _ _ _ e => absurd e (z _ _ _ _)⟩
  have P := poll_nb (c := c) (s := t) (q := x); refine ⟨?_, fun o u => ⟨poll_b o u, ?_⟩⟩
  · unfold HasA; rcases P.2.1 with u | ⟨n, u⟩ <;> rw [u]; exact a; exact a.upd fun _ => rfl
  · rintro _ _ _ _ rfl; rcases P.1 _ u with u | ⟨_, _, _, _, _, _, _, ⟨⟩⟩; exact u.elim; exact ⟨_, _, _, _, rfl⟩
theorem word_pay {y} : let x := act c s (.user (.pay y)); Idle s x ∨ Again s (E.aid y) x ∨ ∃ z, (z = y ∨ ∃ q ∈ s.pend, q.aid = E.aid y ∧ z = E.same q.plan y) ∧ IsNew c s z x := by
  simp only [act, user]; split; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, by simp [Np]⟩; (repeat' split) <;> first | exact .inl ⟨rfl, rfl, rfl, rfl, rfl, by simp [Np]⟩ | contradiction
  rename_i k o; cases e : find? _ s.pend.reverse
  · cases f : find? _ s.pend; exact (pay_new o).imp_right fun z => .inr ⟨_, .inl rfl, z⟩
    exact (pay_new o).imp_right fun z => .inr ⟨_, .inr ⟨_, mem_of_find?_eq_some f, by have := find?_some f; simp at this; exact this.1, rfl⟩, z⟩
  · have := find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact .inr (.inl (this.1.1 ▸ go_again (mem_reverse.1 (mem_of_find?_eq_some e))))
theorem word_redo {i} : let x := act c s (.user (.go .redo i)); Idle s x ∨ ∃ q ∈ s.file i, ∃ f, ∃ z ∈ E.redo q.plan f, IsNew c s z x := by
  simp only [act, user]; split; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, by simp [Np]⟩; (repeat' split) <;> first | exact .inl ⟨rfl, rfl, rfl, rfl, rfl, by simp [Np]⟩ | contradiction
  rename_i k o; cases e : Option.bind _ _; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩
  obtain ⟨y, e, f⟩ := Option.bind_eq_some_iff.1 e; exact (pay_new o).imp_right fun z => ⟨y, (Option.filter_eq_some_iff.1 e).1, _, _, f, z⟩
theorem word_doubt {i} : Idle s (act c s (.user (.go .doubt i))) := by
  simp only [act, user]; repeat' split
  all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [Np]⟩ | contradiction
theorem Np.nb {o : Out E} : Np o → Nb o := by unfold Np; split <;> simp [Nb]
theorem dumb_nb {i} (d : Dumb i) : ∀ o ∈ (step c s i).2, Nb o := by
  have {s} : ∀ o ∈ (act c s i).2, Nb o := by
    unfold Dumb at d; split at d <;> first | exact fun _ m => absurd m not_mem_nil | cases d
    · rcases word_pay with u | ⟨_, _, _, u⟩ | ⟨_, _, _, _, _, u⟩; exact fun o m => (u.2.2.2.2.2 o m).nb; exact fun o m => (u o m).1; exact fun o m => (u.2.2.2.2.2.2.2.2.2.2.2.2 o m).1
    · rcases word_redo with u | ⟨_, _, _, _, _, _, _, _, u⟩; exact fun o m => (u.2.2.2.2.2 o m).nb; exact fun o m => (u.2.2.2.2.2.2.2.2.2.2.2.2 o m).1
    · exact fun o m => (word_doubt.2.2.2.2.2 o m).nb
  intro o m; refine (mem_append.1 m).elim (this o) fun m => ?_; generalize act _ _ _ = x at m; dsimp only at m; split at m; cases m; cases mem_singleton.1 m; trivial
end
variable {N : Net} {E : Env} {L : Link N E} {g : Cfg N} {h : Host L g} {co : E.I} {n τ : Nat} {a : L.Eg → E.A}
/-- what the world sees of such outputs -/
theorem emits_nb : ∀ (os : List _) {h : Host L g}, (∀ o ∈ os, Nb o) → let b := os.foldl (Host.emit · n co a) h
    b.e = h.e ∧ ∀ y ∈ b.out, y ∈ h.out ∨ (∃ i, y = .say i) ∨ (∃ i j, y = .job i j) ∨ ∃ m i j z u, y = .ask m i (g.grp, .press j z) ∧ .press m j z u ∈ os
  | [], _, _ => ⟨rfl, fun _ => .inl⟩
  | o :: os, h, x => by
    obtain ⟨p, q⟩ := emits_nb os (h := h.emit n co a o) fun o m => x o (mem_cons_of_mem _ m)
    suffices (h.emit n co a o).e = h.e ∧ ∀ y ∈ (h.emit n co a o).out, y ∈ h.out ∨ (∃ i, y = .say i) ∨ (∃ i j, y = .job i j) ∨ ∃ m i j z u, y = .ask m i (g.grp, .press j z) ∧ .press m j z u = o from
      ⟨p.trans this.1, fun y m => (q y m).elim (fun m => (this.2 y m).imp_right (.imp_right (.imp_right fun ⟨_, _, _, _, _, e, f⟩ => ⟨_, _, _, _, _, e, mem_cons.2 (.inl f)⟩))) fun m => .inr (m.imp_right (.imp_right fun ⟨_, _, _, _, _, e, f⟩ => ⟨_, _, _, _, _, e, mem_cons_of_mem _ f⟩))⟩
    have x := x o mem_cons_self; unfold Host.emit; split <;> first | exact x.elim | exact ⟨rfl, fun _ => .inl⟩ | (split <;> exact ⟨rfl, fun _ => .inl⟩) | refine ⟨rfl, fun y m => (mem_append.1 m).imp_right fun m => ?_⟩
    · obtain ⟨_, -, rfl⟩ := mem_map.1 m; exact .inr (.inr ⟨_, _, _, _, _, rfl, rfl⟩)
    · simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at m; obtain ⟨_, -, _, -, rfl⟩ := m; exact .inr (.inl ⟨_, _, rfl⟩)
    all_goals exact .inl ⟨_, mem_singleton.1 m⟩
def Mt (h : Host L g) : Prop := ∀ y ∈ h.out, (∀ a b c d e, y ≠ .show a b c d e) ∧ ∀ a b, y ≠ .send a b
theorem Mt.run {i} (x : Mt h) (d : Dumb i) : Mt (h.run n co a i) := fun y m => by
  rcases (emits_nb _ (dumb_nb d)).2 y m with m | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl, -⟩; exact x y m; all_goals exact ⟨nofun, nofun⟩
theorem act_mute {i p ln lg v ag hd} (o : h.out = []) : Mt (h.step n co (.act i (.pay p ln lg v) ag hd)) := by
  simp only [Host.step]; split; rotate_left; simp [Mt, Host.put, o]
  generalize hb : foldl _ _ _ = b; have : Mt b := by subst hb; exact foldlRecOn _ _ (motive := Mt) (by simp [Mt, o]) fun _ x _ _ => x.run trivial
  generalize hu : Option.getD _ _ = w; have := this.run (n := n) (co := co) (a := (L.ora · [] [] [])) (i := .user w) (by subst hu; cases find? _ _ <;> trivial)
  split; exact (this.run (by trivial)).run (by trivial); exact this
theorem emits_has {r m} : ∀ (os : List _) {h : Host L g}, h.s.seen = n → HasA r m h.s → HasA r m (os.foldl (Host.emit · n co a) h).s
  | [], _, _, x => x
  | o :: os, h, e, x => by
    suffices (h.emit n co a o).s.seen = n ∧ HasA r m (h.emit n co a o).s from emits_has os this.1 this.2
    unfold Host.emit; split <;> first | exact ⟨e, x⟩ | (split <;> first | exact ⟨e, x⟩ | skip)
    obtain ⟨_, z⟩ := made_eq' (c := ⟨n, n, co, a h.e⟩) e (.made ..); dsimp only; rw [z]; simp only [act]; split; rotate_left; exact ⟨e, x⟩
    cases f : h.s.file _ <;> cases Option.filter _ _ <;> first | exact ⟨e, x⟩ | exact ⟨e, x.upd (x.2 ‹(L.env g).Q› (file_mem f).1)⟩
/-- a request whose txid is that of no file comes with a new file -/
theorem act_new {i p lg v ag hd m j r k y} (o : h.out = []) (e : h.s.seen = n) (ck : h.s.core = some k) (la : L.act k.k i p false lg v.isSome = some y) (ya : E.aid y = L.aid i) (sa : ∀ p, E.aid (E.same p y) = L.aid i)
    (cd : (h.s.cards.filter fun d => !hd.isEmpty && !hd.contains d.1) = []) (rd : ∀ q ∈ h.s.pend, q.aid = L.aid i → ∀ z ∈ h.s.file q.rid, ∀ f, E.redo z.plan f = none)
    (nw : ∀ q ∈ h.s.pend, ∀ a k rd d j, r ≠ (g.grp, .press j (E.req a k q.plan rd d))) : let b := h.step n co (.act i (.pay p false lg v) ag hd); .ask m j r ∈ b.out →
    ∃ t x z, Idle h.s (t, []) ∧ (z = y ∨ ∃ q ∈ h.s.pend, q.aid = L.aid i ∧ z = E.same q.plan y) ∧ IsNew (E := L.env g) ⟨n, n, co, L.ora h.e [] [] []⟩ t z x ∧ (∃ bt, b.s = { x.1 with beat := bt }) ∧ ∃ j u w, r = (g.grp, .press j u) ∧ .press m j u w ∈ x.2 := by
  have R {b : Host L g} (id : Idle h.s (b.s, [])) (be : b.e = h.e) (na : .ask m j r ∉ b.out) {u} {P : Prop} (so : In.soft u = true) (x : let x := act (E := L.env g) ⟨n, n, co, L.ora h.e [] [] []⟩ b.s u
      Idle b.s x ∨ P ∧ (Again b.s (L.aid i) x ∨ ∃ z, (z = y ∨ ∃ q ∈ b.s.pend, q.aid = L.aid i ∧ z = E.same q.plan y) ∧ IsNew (E := L.env g) ⟨n, n, co, L.ora h.e [] [] []⟩ b.s z x)) : let d := b.run n co (L.ora · [] [] []) u
      (Idle h.s (d.s, []) ∧ d.e = h.e ∧ .ask m j r ∉ d.out) ∨ (P ∧ ∃ q ∈ d.s.pend, q.aid = L.aid i) ∧ (.ask m j r ∈ d.out → ∃ t x z, Idle h.s (t, []) ∧ (z = y ∨ ∃ q ∈ h.s.pend, q.aid = L.aid i ∧ z = E.same q.plan y) ∧
        IsNew (E := L.env g) ⟨n, n, co, L.ora h.e [] [] []⟩ t z x ∧ (∃ bt, d.s = { x.1 with beat := bt }) ∧ ∃ j u w, r = (g.grp, .press j u) ∧ .press m j u w ∈ x.2) := by
    have sn : b.s.seen = n := (congrArg (·.2.2.2) id.2.2.2.2.1).trans e; unfold Host.run; rw [be]; obtain ⟨bt, l, z, tl⟩ := step_eq (E := L.env g) (c := ⟨n, n, co, L.ora h.e [] [] []⟩) (s := b.s) (Nat.le_of_eq sn) (by simp [sn]) u
    have ss : n = (act (E := L.env g) ⟨n, n, co, L.ora h.e [] [] []⟩ b.s u).1.seen := ((act_mu so).elim (fun m => (congrArg LedgerRules.ConsentProgram.Zs.seen m.1).trans sn) fun m => (congrArg LedgerRules.ConsentProgram.Zs.seen m.1).trans sn).symm
    rw [show ({ b.s with seen := n } : State (L.env g)) = b.s by rw [← sn]] at z; dsimp only at z x ⊢; rw [z]; dsimp only; generalize act .. = w at x ss
    have A (nb : ∀ o ∈ w.2, Nb o) := emits_nb (n := n) (co := co) (a := (L.ora · [] [] [])) (w.2 ++ l) (h := { b with s := { w.1 with beat := bt }, e := h.e }) fun o m => (mem_append.1 m).elim (nb o) fun m => let ⟨_, e⟩ := tl o m; e ▸ trivial
    have B (nb : ∀ o ∈ w.2, Nb o) (z : .ask m j r ∈ ((w.2 ++ l).foldl (Host.emit · n co (L.ora · [] [] [])) { b with s := { w.1 with beat := bt }, e := h.e }).out) : ∃ j u b, r = (g.grp, .press j u) ∧ .press m j u b ∈ w.2 := by
      rcases (A nb).2 (.ask m j r) z with z | ⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ | ⟨_, _, _, _, _, ⟨⟩, z'⟩; exact absurd z na; exact ⟨_, _, _, rfl, (mem_append.1 z').resolve_right fun m => nomatch tl _ m⟩
    have S (nm : ∀ a b c d e f, .make a b c d e f ∉ w.2) := emits_s (n := n) (co := co) (a := (L.ora · [] [] [])) (w.2 ++ l) (h := { b with s := { w.1 with beat := bt }, e := h.e }) fun _ _ _ _ _ _ m => (mem_append.1 m).elim (nm _ _ _ _ _ _) fun m => nomatch tl _ m
    rcases x with x | ⟨pp, ⟨q, qm, x, u⟩ | ⟨z, zy, x⟩⟩
    · have nb := fun o m => (x.2.2.2.2.2 o m).nb; refine .inl ⟨?_, (A nb).1, fun z => let ⟨_, _, _, _, m⟩ := B nb z; x.2.2.2.2.2 _ m⟩
      rw [S fun _ _ _ _ _ _ m => x.2.2.2.2.2 _ m]; exact ⟨x.1.trans id.1, x.2.1.trans id.2.1, x.2.2.1.trans id.2.2.1, x.2.2.2.1.trans id.2.2.2.1, x.2.2.2.2.1.trans id.2.2.2.2.1, nofun⟩
    · obtain ⟨⟨t, tm, tr⟩, ta⟩ := emits_has (n := n) (co := co) (a := (L.ora · [] [] [])) (w.2 ++ l) (h := { b with s := { w.1 with beat := bt }, e := h.e }) ss.symm x
      exact .inr ⟨⟨pp, t, tm, ta t tm tr⟩, fun z => by obtain ⟨_, _, _, e, m⟩ := B (fun o m => (u o m).1) z; obtain ⟨_, _, _, _, rfl⟩ := (u _ m).2 _ _ _ _ rfl; exact absurd e (nw q (id.1 ▸ qm) _ _ _ _ _)⟩
    · have x0 := x; obtain ⟨_, _, q, -, -, -, qa, -, fl, -, -, -, -, -, -, u⟩ := x; rw [S fun _ _ _ _ _ _ m => (u _ m).2.1 _ _ _ _ _ _ rfl]
      exact .inr ⟨⟨pp, q, (mem_filter.1 (fl ▸ mem_cons_self)).1, qa.1.trans (zy.elim (· ▸ ya) fun ⟨_, _, _, e⟩ => e ▸ sa _)⟩, fun m => ⟨_, _, z, id, id.1 ▸ zy, x0, ⟨bt, rfl⟩, B (fun o m => (u o m).1) m⟩⟩
  simp only [Host.step, ck, Option.bind_some, la, cd, foldl_nil]; generalize hu : Option.getD _ _ = w
  have r1 := R (b := { h with via := v.toList.map (L.aid i, ·) ++ h.via }) ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩ rfl (by simp [o]) (u := .user w) (P := True) (by subst hu; cases find? _ _ <;> rfl) (by
    subst hu; cases f : find? _ _; exact (ya ▸ word_pay (E := L.env g)).imp_right (⟨trivial, ·⟩)
    exact word_redo.imp_right fun ⟨z, a, _, _, b, _⟩ => by rw [rd _ (mem_of_find?_eq_some f) (by have := find?_some f; simp at this; exact this.1.1.1) z a] at b; cases b)
  generalize Host.run _ _ _ _ (.user w) = b at r1; split; rotate_left; exact fun m => r1.elim (absurd m ·.2.2) (·.2 m)
  rename_i z; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at z; have r1 := r1.resolve_right fun ⟨⟨_, y, m, e⟩, _⟩ => z.1.2 y m e
  have d := word_doubt (E := L.env g) (c := ⟨n, n, co, L.ora h.e [] [] []⟩) (s := b.s) (i := L.aid i); have r2 := (R r1.1 r1.2.1 r1.2.2 (P := False) rfl (.inl d)).resolve_right (·.1.1)
  exact fun m => (R r2.1 r2.2.1 r2.2.2 (u := .user (.pay y)) (P := True) rfl ((ya ▸ word_pay (E := L.env g)).imp_right (⟨trivial, ·⟩))).elim (absurd m ·.2.2) (·.2 m)
theorem host_all {Z : Win (L.env g)} {Λ : Z.Law} {X σ top v v' q hd φ x z k} (Sl : Shl Λ X) (st : E.stream = true) (hz : h.step (1000 * τ) co x = z) (a : StAwake Z co v τ h q hd φ) (r : Rids Z h.s) (ck : h.s.core = some k) (wf : Wf k.v)
    (sh : Sh Λ σ top v' (1000 * τ) q hd φ) (xo : (∀ a b c m, x ≠ .net a b c (.eng m)) ∧ x ≠ .tick → XOk Λ σ h x) (tk : ∃ u, L.lane h.e (1000 * τ) none = (h.e, [u], []))
    (en : ∀ a hs c m, x = .net a hs c (.eng m) → let y := L.lane h.e (1000 * τ) (some (hs, m)); y = (h.e, [], []) ∨ y.2.2 ≠ [] ∧ ∃ f, y.2.2.map (·.1) = range' f y.2.2.length) (same : z.e = h.e → v = v') (sy : z.s.synced = true) (az : AmH Z co v' z) :
    Done Λ X σ top v' τ (fun ψ => Nx τ v'.chain.length φ ψ ∧ (Past v'.chain.length ψ ∨ Off z.s τ) ∧ (∀ u y sg, x = .rep 0 u (some (.pressed Z.r y, sg)) → (∀ rd, E.good (L.ora h.e [] sg []) Z.K Z.p rd Z.d y = true) → ∀ r, ψ ≠ .ask r) ∧
      (x = .tick → ¬Off h.s τ → ∀ u r, φ = .due u r → ψ = φ → 1000 * τ < u)) h z := by
  by_cases n : (∀ a b c m, x ≠ .net a b c (.eng m)) ∧ x ≠ .tick
  · subst hz; suffices v = v' by subst this; exact (host_soft Sl st a r sh (xo n)).mono fun ψ r => ⟨r.1, r.2.1, r.2.2, (absurd · n.2)⟩
    rcases step_sf Sl.hint (co := co) a.a.1 x with o | o; rotate_left; exact same o.2.e
    rcases o.inv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, o⟩ | o | o; rotate_left; exact absurd o (n.1 _ _ _ _); exact absurd o n.2; cases st.symm.trans o.1
    refine same ?_; simp only [Host.step, Host.run]; obtain ⟨_, _, e, tl⟩ := step_eq (E := L.env g) (c := ⟨1000 * τ, 1000 * τ, co, L.ora h.e [] [] []⟩) a.a.1 a.a.2 (.card ..); rw [e]
    refine (emits_nb _ fun o m => ?_).1; obtain ⟨_, rfl⟩ := tl o (by simpa only [act, show (g.grp.map (·.2.2)).getD 1 = 1 from Λ.one.2.2.2.2, ck, Option.isSome_some, true_or, ite_true, ite_self, nil_append] using m); trivial
  by_cases i : x = .tick
  · subst i; obtain ⟨u, tk⟩ := tk; simp only [Host.step, Host.lane, tk, zipIdx_nil, foldl_nil] at hz; generalize hb : Host.put _ _ = b at hz; subst hz
    have p : b.e = h.e ∧ b.s = h.s ∧ sd X h = sd X b := by subst hb; exact ⟨rfl, rfl, (sd_no (h := { h with hs := _ }) (by simp)).symm⟩
    cases same ((Sf.run Sl.hint (i := .wake) (.of (p.2.1 ▸ a.a.1) rfl .refl) rfl).2.e.trans p.1)
    refine Done.mono (run_me Sl (h := b) (i := .wake) (n := fun _ => False) ⟨p.2.1 ▸ a.t, a.m.to p.1 (by rw [p.2.1]) (by rw [p.2.1]), p.2.1 ▸ a.a, p.2.1 ▸ a.p⟩ (p.2.1 ▸ r) sh trivial).1 (fun ψ r => ⟨r.1, r.2.1, nofun, fun _ => p.2.1 ▸ r.2.2.1 rfl⟩) p.2.2
  obtain ⟨_, hs, _, ms, rfl⟩ : ∃ a b c m, x = .net a b c (.eng m) := Classical.byContradiction fun z => n ⟨fun _ _ _ _ e => z ⟨_, _, _, _, e⟩, i⟩
  have o := en _ _ _ _ rfl; simp only [Host.step, Host.lane] at hz o; generalize L.lane .. = y at hz o; generalize hb : Host.put _ _ = b at hz
  have p : b.e = y.1 ∧ b.s = h.s ∧ sd X b = sd X h := by subst hb; exact ⟨rfl, rfl, sd_no (h := { h with e := _, hs := _ }) (by simp)⟩
  subst hz; rcases o with rfl | ⟨o, f, u⟩
  · cases same p.1; exact .inl ⟨p.2.2, q, hd, φ, p.2.1 ▸ a.t, sh, .refl, p.2.1 ▸ a.p, nofun, nofun⟩
  refine Done.mono (run_feeds Sl sh a.t.id.2.1 (h0 := h) _ 0 f (h := b) (Nat.zero_add _) o u (p.2.1 ▸ a.a) (p.2.1 ▸ ck) wf (.inl ⟨p.2.1 ▸ a.t, p.2.1 ▸ r, p.2.2⟩) sy az) (fun ψ r => ⟨r.1, r.2, nofun, nofun⟩) rfl
end LedgerRules.ConsentProgram.PressSources
