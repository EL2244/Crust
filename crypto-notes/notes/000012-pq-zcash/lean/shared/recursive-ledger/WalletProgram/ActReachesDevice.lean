import WalletProgram.LiveShell
import HostLayer.ShellParts
/-! An act reaches the device: a new plan on the largest free notes, or the file that is due. -/
namespace LedgerRules.ConsentProgram.Op
open LedgerRules.HostCore List
variable {E : Env} (c : Ctx E) (s : State E) (k : St E.sys) (x : E.Act) {q : E.Q}
/-- the pick's sort key when nothing is owed; f: not locked -/
def keyP (f : Ent E.sys → Bool) (e : Ent E.sys) : Nat := 1 + (E.key x k.v.chain.length ((k.v.held.filter fun e => E.ok x k.v.chain.length e.x e.born && f e).map fun e => (e.x, e.born)) (e.x, e.born)).getD (E.num (coin c k "pick" [E.nid e.x]))
def plain (f : Ent E.sys → Bool) : List (Ent E.sys) := let l := k.v.chain.length
  (k.v.pick [] ⟨false, true, fun e => E.ok x l e.x e.born && f e, keyP c k x f, fun y => E.fits x l (y.map fun e => (e.x, e.born)) && y.head?.all fun e => !E.parked c.a k.k k.v.chain e.x e.born, E.count x, 0⟩).2
def unlocked (e : Ent E.sys) : Bool := s.pend.all fun q => q.aid = E.aid x || loose s k q || k.v.void q || !meets 0 [e] q
/-- the two lists that pay can take -/
def Picked (l : List (Ent E.sys)) : Prop := l = plain c k x (unlocked s k x) ∨ let a := askOf c s k x; a.sure = false ∧ l = (k.v.pick (s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q && !a.sure else !loose s k q) a).2
def fileOf (l : List (Ent E.sys)) : Option E.Q := E.sys.build c.a k.k k.v.chain (x, l.map (·.x), s.cards.map (E.place ·.2)) c.co
def Askable (q : E.Q) : Prop := k.v.due q = true ∧ signed k q = false ∧ ∃ d ∈ s.cards, E.cdAcct d.2 = E.acct q.plan ∧ q.sigs.lookup (E.place d.2) = none ∧ ∀ l ∈ E.quorum q.plan, E.place d.2 ∈ l
def NoMk : Out E → Prop | .make .. => False | _ => True
def Made' (z : E.I × E.P) : Prop := z.1 = E.aid x ∧ ∃ l q, Picked c s k x l ∧ fileOf c s k x l = some q ∧ q.plan = z.2
def RqP (A : E.I × E.P → Prop) (j : E.I) (y : E.Rq) : Prop := ∃ p a k rd d, A (j, p) ∧ y = E.req a k p rd d
def Pr (A : E.I × E.P → Prop) (r : R E) : Prop := (∃ m i y b q, .press m i y b ∈ r.2 ∧ r.1.file i = some q ∧ RqP A q.aid y ∧ m ∈ s.cards.map (·.1)) ∧ ∀ o ∈ r.2, NoMk o
structure Opn : Prop where
  (on : s.on c = some k) (new : ∀ q ∈ s.pend, q.aid ≠ E.aid x) (ag : E.again x = false) (rd : ∀ n b, E.ready c.a k.k k.v.chain n b = true) (tr : ∀ t ∈ s.tried, s.file t.1 ≠ none)
  ask : ∀ l q, Picked c s k x l → fileOf c s k x l = some q → (∀ y ∈ s.pend, E.txid y.plan ≠ E.txid q.plan) → Askable s k q
  can : ∃ q, fileOf c s k x (plain c k x (unlocked s k x)) = some q ∧ s.file q.rid = none ∧ ∀ y ∈ s.pend, E.txid y.plan ≠ E.txid q.plan
variable {c s k x}
theorem upd_file {y : E.Q} (f : s.file y.rid = some q) : (s.upd y).file y.rid = some y := by
  simp only [State.file, State.upd] at f ⊢; generalize s.pend = l at f; induction l with | nil => cases f | cons a l i => ?_
  by_cases e : a.rid = y.rid <;> simp_all [find?_cons]
theorem poll_pr {y A} (w : A (q.aid, q.plan)) (o : s.on c = some k) (a : k.attended (clk c s) (E.sys.rid q) = true) (p : q.stop = false) (f : s.file q.rid = some y) (g : Askable s k q) (t : ∀ m, (q.rid, m) ∉ s.tried) : Pr s A (poll c s q) := by
  obtain ⟨d, u, x, m, g⟩ := g
  simp only [poll, o, Option.filter_some, a, d, p, Bool.not_false, Bool.and_self, ite_true]; generalize hl : filter _ s.cards = l; generalize E.num _ = n
  have pm : (l.rotateLeft n).Perm l := by unfold rotateLeft; dsimp only; split; rfl; exact perm_append_comm.trans (by simp)
  have : x ∈ l.rotateLeft n := pm.mem_iff.2 (hl ▸ mem_filter.2 ⟨m, by simpa [g.1, t, g.2.1, Option.all_eq_true] using g.2.2⟩)
  have sub : ∀ y ∈ l.rotateLeft n, y ∈ s.cards := fun y u => (mem_filter.1 (hl ▸ pm.mem_iff.1 u)).1
  obtain ⟨j, e⟩ : ∃ j, (if s.tried.any (·.1 = q.rid) then l.length else E.need k.k q.plan - q.sigs.length) = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by
    split; exact length_pos_of_mem (pm.mem_iff.1 this); simp [signed] at u; omega)).symm⟩
  rw [e]; revert this sub; cases l.rotateLeft n; nofun
  rename_i z r; intro _ sub; exact ⟨⟨z.1, _, _, _, _, mem_cons_self, upd_file (s := s) (y := { q with sent := _, stop := false }) f, ⟨_, _, _, _, _, w, rfl⟩, mem_map_of_mem (sub z mem_cons_self)⟩, fun o m => let ⟨_, _, e⟩ := mem_map.1 m; e ▸ trivial⟩
theorem on_fresh (o : s.on c = some k) : k.fresh (clk c s) = true := by have := (Option.filter_eq_some_iff.1 o).2; simp_all
theorem att_act {S : Sys} {k : St S} {n r} (f : k.fresh n = true) : (k.act r).attended n r = true := by
  simp only [St.attended, (act_eq ..).2.1, (act_eq ..).2.2.2, lookup_cons, beq_self_eq_true, show (k.act r).fresh n = true from f]; simp
theorem go_pr (o : s.on c = some k) (f : s.file q.rid = some q) (g : Askable s k q) : Pr s (· = (q.aid, q.plan)) (go c s k q) := by
  unfold go; dsimp only; rw [if_neg (by simpa [signed] using g.2.1)]
  refine poll_pr (k := k.act _) (q := { q with stop := false, nay := false }) rfl (Option.filter_eq_some_iff.2 ⟨rfl, (Option.filter_eq_some_iff.1 o).2⟩) (att_act (on_fresh (s := s) o)) rfl (upd_file (q := { q with stop := q.stop || q.aid = q.aid }) ?_) g (by simp)
  simp only [State.file, find?_map] at f ⊢; erw [f]; simp
theorem pick_plain (h : Opn c s k x) (u : (askOf c s k x).sure = true ∨ ∀ q ∈ s.pend, owed s k x q = false) : let a := askOf c s k x
    k.pick (clk c s) (s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q && !a.sure else !loose s k q) a (fun e => E.ready c.a k.k k.v.chain e.x e.born) = some (plain c k x (unlocked s k x)) := by
  intro a; generalize hp : filter _ s.pend = p; have nw := h.new
  have mp {q} : q ∈ p ↔ q ∈ s.pend ∧ k.v.void q = false ∧ loose s k q = false := by
    rw [← hp, mem_filter]; refine and_congr_right fun m => ?_; have := nw q m; cases hv : k.v.void q <;> rcases u with u | u <;> simp_all [a]
  have l : p.filter k.v.lapsed = [] := filter_eq_nil_iff.2 fun q m => by simp [View.lapsed, (mp.1 m).2.1]
  have ag : a.again = false := by simp only [a, askOf, h.ag]; rw [any_eq_false.2 fun q m => by simp [nw q m]]; simp
  have ky : a.key = keyP c k x (unlocked s k x) := funext fun e => by
    simp only [a, askOf]; rw [if_neg]; rfl; rcases u with u | u; (simp only [askOf] at u; rw [u]; nofun); rw [any_eq_false.2 fun q m => by simp [u q m]]; simp
  simp only [St.pick, on_fresh h.on, h.rd, l, all_nil, Bool.or_true, Bool.and_true, Bool.true_and]; rw [if_pos (by simp)]
  simp only [plain, View.pick, l, ag, ky, filter_nil, Bool.false_eq_true, ite_false]
  suffices e : filter a.ok (k.v.free (p.filter (!k.v.void ·))) = filter (fun e => E.ok x k.v.chain.length e.x e.born && unlocked s k x e) (k.v.free []) by rw [e]; rfl
  simp only [View.free, filter_filter, all_nil, Bool.and_true]; refine filter_congr fun e _ => ?_
  have : a.ok e = (E.ok x k.v.chain.length e.x e.born && unlocked s k x e) := rfl
  rw [this]; cases ul : unlocked s k x e; simp; refine Bool.and_eq_left_iff_imp.2 fun _ => all_eq_true.2 fun q m => ?_
  have m := mp.1 (mem_filter.1 m).1; simpa [m.2, meets, nw q m.1] using all_eq_true.1 ul q m.1
theorem pick_held {S : Sys} {v : View S} {p a} : (v.pick p a).2 ⊆ v.held := fun e m => by have := (mem_filter.1 (pick_sub _ _ _ e m)).1; split at this <;> exact (mem_filter.1 this).1
theorem held_has {l} (h : l ⊆ k.v.held) : ∀ e ∈ l, k.v.has (E.nid e.x) = true := fun e m => any_eq_true.2 ⟨e, h m, by simp⟩
theorem Picked.held {l} (h : Picked c s k x l) : l ⊆ k.v.held := h.elim (· ▸ pick_held) (·.2 ▸ pick_held)
theorem pay_pr (h : Opn c s k x) : Pr s (Made' c s k x) (pay c s k x) ∨ (askOf c s k x).sure = false ∧ (∃ q ∈ s.pend, owed s k x q = true) ∧ pay c s k x = ({ s with sure := 0, sureOf := doubt s k x }, [.ask .doubt (E.aid x)]) := by
  have fr := on_fresh h.on
  have fin {l : List (Ent E.sys)} {q : E.Q} (hl : Picked c s k x l) (b : (k.build (clk c s) c.a (x, map (·.x) l, s.cards.map (E.place ·.2)) c.co).filter (fun q => (s.file q.rid).isNone && s.pend.all (E.txid ·.plan ≠ E.txid q.plan)) = some q) : let r := R.then ({ s with core := k.act (E.sys.rid q), pend := s.pend.map (fun y => { y with stop := y.stop || y.aid = q.aid || meets 0 l y }) ++ [q], once := q.rid :: s.once, sureOf := [] }, [.save, .planned x (l.map (·.x)) c.co q]) (poll c · q)
      Pr s (Made' c s k x) (if r.2.any (· matches .press ..) then r else ({ s with sure := 0 }, [.note "plan-fail"])) := by
    intro r; obtain ⟨b, t⟩ := Option.filter_eq_some_iff.1 b; simp only [St.build, Option.ite_none_right_eq_some, Bool.and_eq_true, all_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at b t
    have g := h.ask l q hl b.2 t.2; have st : q.stop = false ∧ q.aid = E.aid x := by obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 b.2; exact ⟨rfl, rfl⟩
    obtain ⟨⟨m, i, y, z, u, p1, p2⟩, p3⟩ := poll_pr (c := c) (s := { s with core := k.act (E.sys.rid q), pend := s.pend.map (fun y => { y with stop := y.stop || y.aid = q.aid || meets 0 l y }) ++ [q], once := q.rid :: s.once, sureOf := [] }) (k := k.act _) (q := q) (y := q) (A := Made' c s k x) ⟨st.2, l, q, hl, b.2, rfl⟩
      (Option.filter_eq_some_iff.2 ⟨rfl, (Option.filter_eq_some_iff.1 h.on).2⟩) (att_act fr) st.1 (by have := t.1; simp only [State.file, find?_append, find?_map] at this ⊢; erw [this]; simp) g fun m n => h.tr _ n t.1
    split; rotate_left; exact absurd (any_eq_true.2 ⟨_, mem_append_right _ p1, rfl⟩) ‹_›
    exact ⟨⟨m, i, y, z, u, mem_append_right _ p1, p2⟩, forall_mem_cons.2 ⟨trivial, forall_mem_cons.2 ⟨trivial, p3⟩⟩⟩
  by_cases u : (askOf c s k x).sure = true ∨ ∀ q ∈ s.pend, owed s k x q = false
  · left; obtain ⟨q, a, d, e⟩ := h.can; have b := held_has (l := plain c k x (unlocked s k x)) pick_held
    unfold pay; dsimp only; rw [pick_plain h u, Option.filter_some, if_pos (by rcases u with u | u; simp [u]; rw [all_eq_true.2 fun q m => by simp [u q m, h.new q m]]; simp)]; dsimp only
    split; rotate_left; exact fin (.inl rfl) ‹_›
    rename_i n; rw [St.build, if_pos (by simpa [fr] using b)] at n; rw [fileOf] at a; rw [a] at n; simp [Option.filter_eq_none_iff, d] at n; exact absurd n.choose_spec.2 (e _ n.choose_spec.1)
  · simp only [not_or, Bool.not_eq_true, Classical.not_forall, Bool.not_eq_false] at u; obtain ⟨u, q, m, v⟩ := u; unfold pay; dsimp only; split
    · rw [if_pos (by simp [St.pick, fr, h.rd])]; exact .inr ⟨u, ⟨q, m, v⟩, rfl⟩
    rename_i z; have z := (Option.ite_none_right_eq_some.1 (Option.filter_eq_some_iff.1 z).1).2; split; rotate_left; exact .inl (fin (.inr ⟨u, (Option.some.inj z).symm⟩) ‹_›)
    rw [if_pos (by rw [u, any_eq_true.2 ⟨q, m, by simp [v, h.new q m]⟩]; rfl)]; exact .inr ⟨u, ⟨q, m, v⟩, rfl⟩
theorem user_new (h : Opn c s k x) : act c s (.user (.pay x)) = pay c s k x := by
  simp only [act, user, h.on]; rw [find?_eq_none.2 fun q m => by simp [h.new q (mem_reverse.1 m)], find?_eq_none.2 fun q m => by simp [h.new q m]]; rfl
theorem step_same (e : s.seen = c.now) (i) : ∃ b l, step c s i = ({ (act c s i).1 with beat := b }, (act c s i).2 ++ l) ∧ ∀ o ∈ l, NoMk o := by
  unfold step; rw [if_neg (by omega), ← e]; unfold R.then; dsimp only; split; exact ⟨_, _, rfl, nofun⟩; exact ⟨_, _, rfl, forall_mem_singleton.2 trivial⟩
open LedgerRules.HushGames (Net Cfg)
variable {N : Net} {L : Link N E} {g : Cfg N} {h : Host L g} {n : Nat} {co : E.I} {a : L.Eg → E.A}
theorem emits_pr : ∀ (os : List _) {h : Host L g}, (∀ o ∈ os, NoMk o) → let b := os.foldl (Host.emit · n co a) h
    b.s = h.s ∧ h.out ⊆ b.out ∧ ∀ m i y z q, .press m i y z ∈ os → h.s.file i = some q → .ask m (L.unaid q.aid) (g.grp, .press i y) ∈ b.out
  | [], _, _ => ⟨rfl, fun _ => id, nofun⟩
  | o :: os, h, x => by
    obtain ⟨p, q, r⟩ := emits_pr os (h := h.emit n co a o) fun o m => x o (mem_cons_of_mem _ m); have x := x o mem_cons_self
    have t : (h.emit n co a o).s = h.s ∧ h.out ⊆ (h.emit n co a o).out := by
      unfold Host.emit; repeat' split
      all_goals first | exact ⟨rfl, fun _ => id⟩ | exact ⟨rfl, subset_append_left ..⟩ | cases x
    refine ⟨p.trans t.1, t.2.trans q, fun m i y z u v w => (mem_cons.1 v).elim (fun v => q ?_) fun v => r m i y z u v (t.1 ▸ w)⟩
    subst v; simp [Host.emit, Host.put, w]
def AsksP (h b : Host L g) (A : E.I × E.P → Prop) : Prop := ∃ m ∈ h.s.cards.map (·.1), ∃ i y j, RqP (E := L.env g) A j y ∧ .ask m (L.unaid j) (g.grp, .press i y) ∈ b.out
theorem run_same (e : h.s.seen = n) {i} (x : ∀ o ∈ (act (E := L.env g) ⟨n, n, co, a h.e⟩ h.s i).2, NoMk o) : (∃ b, (h.run n co a i).s = { (act (E := L.env g) ⟨n, n, co, a h.e⟩ h.s i).1 with beat := b }) ∧ ∀ j, Pr (E := L.env g) h.s j (act (E := L.env g) ⟨n, n, co, a h.e⟩ h.s i) → AsksP h (h.run n co a i) j := by
  obtain ⟨b, l, p, q⟩ := step_same (E := L.env g) (c := ⟨n, n, co, a h.e⟩) e i; unfold Host.run; dsimp only; rw [p]
  obtain ⟨r, -, t⟩ := emits_pr (n := n) (co := co) (a := a) _ (h := { h with s := { (act (E := L.env g) ⟨n, n, co, a h.e⟩ h.s i).1 with beat := b } }) fun o m => (mem_append.1 m).elim (x o) (q o)
  exact ⟨⟨b, r⟩, fun j ⟨⟨m, i, y, z, u, p1, p2, p3, p4⟩, _⟩ => ⟨m, p4, i, y, _, p3, t m i y z u (mem_append_left _ p1) p2⟩⟩
variable (hi : ∀ e b, L.hint e b = e) {k : St (L.env g).sys} {i : Nat} {x : HushGames.Pay N.I} {ln lg ag : Bool} {v : Option Nat} {hd : List Nat} {y : E.Act} (e : h.s.seen = 1000 * n) (o : h.s.core = some k) (ac : L.act k.k i x ln lg (Option.isSome v) = some y)
  (hc : ∀ d ∈ h.s.cards, hd = [] ∨ d.1 ∈ hd) (td : ∀ q ∈ h.s.pend, q.aid = L.aid i → q.rid ∉ h.s.told)
include hi e o ac hc td
theorem step_act : let a := (L.ora · [] [] []); let b := Host.run { h with via := v.toList.map (L.aid i, ·) ++ h.via } (1000 * n) co a (.user (.pay y))
    h.step (1000 * n) co (.act i (.pay x ln lg v) ag hd) = if !ag && b.s.pend.all (·.aid ≠ L.aid i) && b.s.sureOf.head? = some (L.aid i) then (b.run (1000 * n) co a (.user (.go .doubt (L.aid i)))).run (1000 * n) co a (.user (.pay y)) else b := by
  simp only [Host.step, o, Option.bind_some, ac]
  rw [filter_eq_nil_iff.2 fun d m => by rcases hc d m with z | z <;> simp [z], foldl_nil, find?_eq_none.2 fun q m => by have := td q m; simp; exact fun a _ b => absurd b (this a)]; rfl
theorem act_asks {j} (p : Pr (E := L.env g) h.s j (act (E := L.env g) ⟨1000 * n, 1000 * n, co, L.ora h.e [] [] []⟩ h.s (.user (.pay y)))) : AsksP h (h.step (1000 * n) co (.act i (.pay x ln lg v) ag hd)) j := by
  rw [step_act hi e o ac hc td]; obtain ⟨m, u, r, z, j', w, t⟩ := (run_same (h := { h with via := v.toList.map (L.aid i, ·) ++ h.via }) (a := (L.ora · [] [] [])) e p.2).2 j p; split; rotate_left; exact ⟨m, u, r, z, j', w, t⟩
  have s0 : Sf n h _ := Sf.run hi (co := co) (a := (L.ora · [] [] [])) (i := .user (.pay y)) (.of (b := { h with via := v.toList.map (L.aid i, ·) ++ h.via }) (Nat.le_of_eq e) rfl ⟨rfl, rfl, rfl, fun _ => id, fun _ => .inl⟩) rfl
  exact ⟨m, u, r, z, j', w, ((Sf.run hi (.of s0.seen rfl .refl) rfl).run hi rfl).2.out t⟩
/-- A new act: sure, or nothing is owed -/
theorem act_new (z : n ≠ 0) (ai : E.aid y = L.aid i) (p : Opn (E := L.env g) ⟨1000 * n, 1000 * n, co, L.ora h.e [] [] []⟩ h.s k y) (u : ag = false ∨ ∀ q ∈ h.s.pend, owed (E := L.env g) h.s k y q = false) :
    AsksP h (h.step (1000 * n) co (.act i (.pay x ln lg v) ag hd)) (Made' (E := L.env g) ⟨1000 * n, 1000 * n, co, L.ora h.e [] [] []⟩ h.s k y) := by
  rcases pay_pr p with r | ⟨-, ⟨q, m, w⟩, r⟩; exact act_asks hi e o ac hc td (user_new p ▸ r)
  cases u.resolve_right fun u => nomatch w.symm.trans (u q m)
  rw [step_act hi e o ac hc td]; rw [← user_new p] at r
  obtain ⟨⟨b1, e1⟩, -⟩ := run_same (h := { h with via := v.toList.map (L.aid i, ·) ++ h.via }) (co := co) (a := (L.ora · [] [] [])) (i := .user (.pay y)) e (by rw [r]; exact forall_mem_singleton.2 trivial)
  have s1 : Sf n h _ := Sf.run hi (co := co) (a := (L.ora · [] [] [])) (i := .user (.pay y)) (.of (b := { h with via := v.toList.map (L.aid i, ·) ++ h.via }) (Nat.le_of_eq e) rfl ⟨rfl, rfl, rfl, fun _ => id, fun _ => .inl⟩) rfl
  rw [r] at e1; generalize Host.run _ _ _ _ _ = h1 at e1 s1; have s2 := s1.run hi (co := co) (a := (L.ora · [] [] [])) (i := .user (.go .doubt (L.aid i))) rfl
  have r2 : act (E := L.env g) ⟨1000 * n, 1000 * n, co, L.ora h1.e [] [] []⟩ h1.s (.user (.go .doubt (L.aid i))) = ({ h1.s with sure := 1000 * n }, []) := by
    simp only [act, user, show State.on (E := L.env g) ⟨1000 * n, 1000 * n, co, L.ora h1.e [] [] []⟩ h1.s = some k from e1 ▸ p.on]; rw [if_pos (by rw [e1, ← ai]; rfl)]
  obtain ⟨⟨b2, e2⟩, -⟩ := run_same (n := 1000 * n) (h := h1) (co := co) (a := (L.ora · [] [] [])) (i := .user (.go .doubt (L.aid i))) (by rw [e1]; exact e) (by rw [r2]; nofun)
  rw [if_pos (by rw [e1, all_eq_true.2 fun q m => by simpa [← ai] using p.new q m, ← ai]; simp [doubt])]
  rw [r2, e1] at e2; generalize Host.run h1 _ _ _ _ = h2 at e2 s2
  have su : ¬(askOf (E := L.env g) ⟨1000 * n, 1000 * n, co, L.ora h2.e [] [] []⟩ h2.s k y).sure = false := fun this => by rw [e2] at this; simp [askOf, z] at this; have := this rfl; omega
  have p2 : Opn (E := L.env g) ⟨1000 * n, 1000 * n, co, L.ora h2.e [] [] []⟩ h2.s k y := by rw [s2.2.e, e2] at su ⊢; exact ⟨p.on, p.new, p.ag, p.rd, p.tr, fun l q t => p.ask l q (.inl (t.resolve_right (su ·.1))), p.can⟩
  have r3 := (pay_pr p2).resolve_right (su ·.1)
  obtain ⟨m, u, _, _, _, ⟨_, _, _, _, _, ⟨t1, _, _, t2, t3⟩, t4⟩, t⟩ := (run_same (h := h2) (a := (L.ora · [] [] [])) (by rw [e2]; exact e) (user_new p2 ▸ r3.2)).2 _ (user_new p2 ▸ r3); replace t2 := t2.resolve_right (su ·.1)
  rw [s2.2.e, e2] at t2 t3; rw [e2] at u; exact ⟨m, u, _, _, _, ⟨_, _, _, _, _, ⟨t1, _, _, .inl t2, t3⟩, t4⟩, t⟩
end LedgerRules.ConsentProgram.Op
