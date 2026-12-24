import WalletProgram.HelperInvariants
/-! One step of the program. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} (T : E.I → Option (Ch E.sys)) (X : E.Pv) (c : Ctx E)
/-- the input is the user's word for act x -/
def Says (s : State E) (i : In E) (x : E.Act) : Prop := (∃ x0, i = .user (.pay x0) ∧ (x = x0 ∨ ∃ y ∈ s.pend, y.aid = E.aid x0 ∧ x = E.same y.plan x0)) ∨ ∃ y ∈ s.pend, i = .user (.go .redo y.rid) ∧ y.rid ∈ s.told ∧ E.redo y.plan (2 * y.fee) = some x
/-- worked headers are true and read passes only the true block; the engine feeds true blocks; X covers what comes in -/
def InOk (s : State E) (U : List E.I) : In E → Prop
  | .blocks _ bs _ => E.stream = false → ∀ k ∈ s.core, ∀ x ∈ bs, E.work c.a x.1 = true → Sound (S := E.sys) T (hdOf x.1, E.read x.1 x.2)
  | .feed _ h b _ => E.work c.a h = true → ∀ k ∈ s.core, ∀ M B, Tk T k.k (hdOf h).par = some M → E.read h b (M.map (·.2)) = some B → ∃ L, T (hdOf h).id = some ((hdOf h, B) :: L)
  | .user u => ∀ k x ins q, Says s (.user u) x → Op T c s.sig U k → Plan c s k x ins q → X.fine k.k q.id []
  | .card m d => (m < E.n → X.card m d) ∧ (s.core = none → ∀ k ∈ (act c s (.card m d)).1.core, ((∃ l, E.keys1 l = some k.k) ∨ ∃ r, k.k = E.keysR r) → X.key k.k)
  | .pressed m j g => ∀ k ∈ s.core, ∀ q ∈ s.pend, ∀ y ∈ g, ∀ d rd, q.rid = j → (m, d) ∈ s.cards → E.cdAcct d = E.acct q.plan → E.good c.a k.k q.plan rd d y = true →
      E.place d ∉ q.sigs.map (·.1) → X.fine k.k q.id q.sigs → X.fine k.k q.id ((E.place d, y) :: q.sigs)
  | _ => True
def Top (s : State E) (U : List E.I) (i : In E) (t : State E) (U' : List E.I) : Out E → Prop
  | .planned x ins co q => co = c.co ∧ Says s i x ∧ U' = E.sys.rid q :: U ∧ ∃ k, Op T c s.sig U k ∧ Plan c s k x ins q
  | .shw m d a => t.sig = s.sig ∧ m = E.me ∧ ∃ k x, i = .user (.issue x) ∧ Op T c s.sig U k ∧ (m, d) ∈ s.cards ∧ E.addr k.k k.v.chain.length k.v.tip x c.co = some (E.cdAcct d, a)
  | .roster r => E.n ≠ 1 ∧ t.core.isSome = true ∧ t.en.file = some r ∧ t.en.seen.length = if s.en.file.isNone then E.n else E.t r
  | .enrol m r => m < E.n ∧ t.en.ros = some r ∧ (i = .user .found ∨ s.found = true ∧ s.en.ros = none ∧ ∃ m b x, i = .part m b x)
  | .leaf m => m < E.n ∧ i = .user .found | .ones => i = .user .found
  | .share m _ => m < E.n ∧ s.found = true ∧ s.en.ros = none ∧ ∃ m b x, i = .part m b x
  | _ => False
def In.chain : In E → Bool | .blocks .. | .feed .. => true | _ => false
/-- one input arms one file at most, only the user's pay or go, and stops the others of that act; nothing else lifts a stop -/
def Word (s : State E) (U : List E.I) (i : In E) (g : Sig E) (o : List (Out E)) (U' : List E.I) : Prop := (U' = U ∧ ∀ j, (j, false) ∈ g.st → (j, false) ∈ s.sig.st ∧ i ≠ .user (.drop j)) ∨ ((s.core = none ∨ i = .user .rescan) ∧ U' = []) ∨
  ∃ q, U' = E.sys.rid q :: U ∧ (q ∈ s.pend ∧ ((i = .user (.go .plan q.rid) ∨ i = .user (.go .press q.rid)) ∨ ∃ x, i = .user (.pay x) ∧ q.aid = E.aid x) ∨ ∃ x ins, .planned x ins c.co q ∈ o) ∧
    q.id ∈ g.pl ∧ ∀ p ∈ g.pl, (p.1, false) ∈ g.st → p = q.id ∨ (p.1, false) ∈ s.sig.st ∧ p.2.1 ≠ q.aid
/-- the greatest length held -/
def Sig.mx (g : Sig E) : Nat := max g.top ((g.kv.map (·.2.1.ids.size)).getD 0)
/-- a new tip: a worked header; got is renewed only by a first tip or a greater length -/
def Moved (i : In E) (g g' : Sig E) (k k' : E.K × View E.sys × Nat × Nat) : Prop := (∃ h, E.work c.a h = true ∧ k'.2.1.tip = (hdOf h).id ∧ k'.2.2.1 = (hdOf h).time ∧ ∃ b, (∃ f bs t, i = .blocks f bs t ∧ (h, b) ∈ bs) ∨ ∃ f l, i = .feed f h b l) ∧ ((E.stream = false → g.top = 0) → (E.stream = true → g.top = g.mx) →
  (E.stream = false → g'.top = 0) ∧ (E.stream = true → g'.top = g'.mx) ∧ g.mx ≤ g'.mx ∧ (g'.synced = true → k'.2.1.ids.size = g'.mx) ∧ (k'.2.2.2 = c.now / 1000 ∧ (k.2.2.1 = 0 ∨ g.mx < g'.mx) ∨ k'.2.2.2 = k.2.2.2 ∧ k.2.2.1 ≠ 0))
structure Step (s : State E) (U : List E.I) (i : In E) (r : R E) (U' : List E.I) : Prop where
  inv : Inv T X r.1 U'
  outs : ∀ o ∈ r.2, Spec T X c r.1.sig U' o ∨ Top T c s U i r.1 U' o
  word : Word c s U i r.1.sig r.2 U'
  keeps : s.core ≠ none → ∀ q ∈ s.pend, q.id ∈ r.1.sig.pl ∨ i.chain = true ∧ ∃ k ∈ r.1.sig.kv, k.2.1.keep E.fin q = false ∧ ∀ p ∈ r.1.sig.pl, p.2.1 ≠ q.aid
  news : s.core ≠ none → ∀ p ∈ r.1.sig.pl, p ∈ s.sig.pl ∨ ∃ x ins q, .planned x ins c.co q ∈ r.2 ∧ p = q.id ∧ ∃ m y l, .press m q.rid y l ∈ r.2
  key : ∀ k ∈ s.sig.kv, ∃ k' ∈ r.1.sig.kv, k'.1 = k.1 ∧ (k' = k ∧ r.1.sig.top = s.top ∧ (r.1.sig.synced = true → s.synced = true) ∨ i.chain = true ∧ Moved c i s.sig r.1.sig k k' ∨ i = .user .rescan ∧ r.1.core = some (boot (S := E.sys) k.1 none))
  boot : s.core = none → ∀ k ∈ r.1.core, k = boot (S := E.sys) k.k ((s.load k.k).map (·.1)) ∧ r.1.pend = (((s.load k.k).map (·.2.1)).getD []).map shut ∧ r.1.top = (if E.stream then max k.v.ids.size (((s.load k.k).map (·.2.2)).getD 0) else 0) ∧ r.1.synced = s.synced ∧ X.key k.k
  file : ∀ x ∈ s.en.file, r.1.en.file = some x
variable {T X c} {s : State E} {U U' : List E.I} {i : In E} (tr : Truth (S := E.sys) T)
theorem Ok.step {g r} (h : Ok T X c g U' r) (w : Word c s U i g r.2 U') (a : g.pl = s.sig.pl := by rfl) (b : g.kv = s.sig.kv := by rfl) (d : g.en = s.en := by rfl) (tp : g.top = s.top ∧ (g.synced = true → s.synced = true) := by exact ⟨rfl, id⟩) : Step T X c s U i r U' := by
  obtain ⟨x, rfl, z⟩ := h
  exact ⟨x, fun o m => .inl (z o m), w, fun _ q m => .inl (a ▸ mem_map_of_mem m), fun _ p m => .inl (a ▸ m), fun k m => ⟨k, b ▸ m, rfl, .inl ⟨rfl, tp⟩⟩, fun n k m => by simp [State.sig, n, Option.mem_def.1 m] at b, fun x m => (congrArg En.file d).trans m⟩
theorem Ok.step' {r} (h : Ok T X c s.sig U r) (n : ∀ j, i ≠ .user (.drop j) := by exact nofun) : ∃ U', Step T X c s U i r U' := ⟨U, h.step (.inl ⟨rfl, fun j m => ⟨m, n j⟩⟩)⟩
/-- other enrolment data, flags -/
theorem Inv.mild (j : Inv T X s U) {t : State E} (b : t.core = s.core) (d : t.pend = s.pend) (e : t.held = s.held) (l : t.load = s.load) (n : EnOk X t.en t.cards (s.sig.kv.map (·.1))) : Inv T X t U := by
  have k : t.sig.kv = s.sig.kv := by simp only [State.sig, b]
  have p : t.sig.pl = s.sig.pl := by simp only [State.sig, d]
  have p' : t.sig.st = s.sig.st := by simp only [State.sig, d]
  refine ⟨⟨p ▸ j.sig.fn, p' ▸ j.sig.fs, (show t.sig.load = s.sig.load from l) ▸ j.sig.load, k ▸ n⟩, b ▸ j.core, fun q m => ?_, fun h m => ?_⟩
  · unfold Has; rw [k, p, p']; exact j.pend q (d ▸ m)
  · unfold HeldOk; rw [k, p]; exact j.held h (e ▸ m)
theorem same (j : Inv T X s U) {t : State E} {o} (h : ∀ x ∈ o, Spec T X c t.sig U x) (b : t.core = s.core := by rfl) (d : t.pend = s.pend := by rfl) (e : t.held = s.held := by rfl)
    (l : t.load = s.load := by rfl) (n : t.en = s.en := by rfl) (m : t.cards ⊆ s.cards := by exact fun _ => id) (nd : ∀ j, (j, false) ∈ s.sig.st → i ≠ .user (.drop j) := by exact fun _ _ => nofun) (tp : t.top = s.top ∧ (t.synced = true → s.synced = true) := by first | exact ⟨rfl, id⟩ | exact ⟨rfl, nofun⟩) : ∃ U', Step T X c s U i (t, o) U' :=
  have z := j.sig.en
  ⟨U, (Ok.nil (j.mild b d e l (n ▸ ⟨z.ros, z.nd, z.seen, fun a x u => z.fit a x (m u), z.keys, z.booted, fun x u => z.crd x (m u), z.one⟩)) h).step (.inl ⟨rfl, fun j u => by simp only [State.sig, d] at u; exact ⟨u, nd j u⟩⟩) (by simp only [State.sig, d]) (by simp only [State.sig, b]) n tp⟩
/-- fewer files, the same keys -/
theorem Inv.less (j : Inv T X s U) {t : State E} {p : E.Q → Bool} (b : ∀ k ∈ t.core, Rch T k U) (a : t.core.map (·.k) = s.core.map (·.k)) (d : t.pend = s.pend.filter p)
    (e : ∀ h ∈ t.held, h ∈ s.held ∧ ∃ q ∈ t.pend, q.rid = h.2.q.rid) (l : t.load = s.load) (n : t.en = s.en) (m : t.cards = s.cards) : Inv T X t U := by
  have k : t.sig.kv.map (·.1) = s.sig.kv.map (·.1) := by simpa [State.sig, Function.comp_def] using a
  have u : t.pend ⊆ s.pend := d ▸ filter_sublist.subset
  have v : t.sig.pl ⊆ s.sig.pl := map_subset _ u
  refine ⟨⟨fun x a y b => j.sig.fn x (v a) y (v b), fun x a y b => j.sig.fs x (map_subset _ u a) y (map_subset _ u b), (show t.sig.load = s.sig.load from l) ▸ j.sig.load, ?_⟩, b, fun q m => ⟨⟨mem_map_of_mem m, mem_map_of_mem m⟩, fun x w => ?_⟩, fun h m => ?_⟩
  · rw [k, show t.sig.en = s.sig.en from n, show t.sig.cards = s.sig.cards from m]; exact j.sig.en
  · obtain ⟨y, z, r⟩ := Option.map_eq_some_iff.1 (k.symm.trans (congrArg _ w)); exact (show y.1 = x.1 from r) ▸ (j.pend q (u m)).2 y z
  · obtain ⟨m, q, w, r⟩ := e h m; obtain ⟨x, y, z, f⟩ := j.held h m; obtain ⟨x', y', r'⟩ := Option.map_eq_some_iff.1 (k.trans (congrArg _ y))
    exact ⟨x', y', j.sig.fn _ (mem_map_of_mem (u w)) _ z r ▸ mem_map_of_mem w, (show x'.1 = x.1 from r') ▸ f⟩
theorem quit_step {s0 : State E} (j : Inv T X s U) {q o} (m : q ∈ s.pend) (h : ∀ g, ∀ x ∈ o, Spec T X c g U x) (e : s.sig = s0.sig) (z : ∀ r, i = .user (.drop r) → r = q.rid) : Step T X c s0 U i (quit s q, o) U := by
  obtain ⟨a, b, -, d⟩ := j.stop (b := true) (n := q.nay) m
  refine Ok.step (g := (quit s q).sig) ⟨a.of rfl rfl rfl fun _ m => .inl (mem_filter.1 m).1, rfl, h _⟩ (.inl ⟨rfl, fun r u => ?_⟩) (b.trans (congrArg _ e)) (congrArg Sig.kv e :) (congrArg Sig.en e :) ⟨(congrArg Sig.top e :), (congrArg Sig.synced e).symm.trans⟩
  have := (d _ u).resolve_left nofun; exact ⟨e ▸ this.1, fun x => this.2 (z r x)⟩
theorem pay_step (j : Inv T X s U) {k x} (o : s.on c = some k) (w : Says s i x) (ok : ∀ k x ins q, Says s i x → Op T c s.sig U k → Plan c s k x ins q → X.fine k.k q.id []) : ∃ U', Step T X c s U i (pay c s k x) U' := by
  obtain ⟨ck, op⟩ := on_inv j o; have nd : ∀ r, (r, false) ∈ s.sig.st → i ≠ .user (.drop r) := by rcases w with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact nofun
  unfold pay; dsimp only; split
  · split <;> exact same j (one trivial) (nd := nd)
  rename_i l p; split; split <;> exact same j (one trivial) (nd := nd)
  rename_i q b; obtain ⟨p, p'⟩ := Option.filter_eq_some_iff.1 p; obtain ⟨b, b'⟩ := Option.filter_eq_some_iff.1 b
  have pl : Plan c s k x _ q := ⟨l, _, _, p, rfl, fun z y u a => by simp only [z, Bool.false_or, all_eq_true] at p'; rcases a with a | a <;> simpa [a] using p' y u, b⟩
  have nw : ∀ y ∈ s.pend, y.rid ≠ q.rid := by simpa [State.file] using (Bool.and_eq_true_iff.1 b').1
  have sg : q.sigs = [] := by simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at b; obtain ⟨-, _, -, rfl⟩ := b; rfl
  obtain ⟨j1, -, sp⟩ := j.more fun p => p.2.1 = q.aid || l.any fun e => (E.ins p.2.2).contains (E.nid e.x)
  split; rotate_left; exact same j (one trivial) (nd := nd)
  rename_i pr; generalize ht : State.mk .. = t at pr ⊢
  have pr : ∃ m y z, Out.press m q.rid y z ∈ [Out.save, .planned x (l.map (·.x)) c.co q] ++ (poll c t q).2 := by
    obtain ⟨o, u, v⟩ := any_eq_true.1 pr; split at v; rotate_left; cases v
    have u := (mem_append.1 u).resolve_left (by simp)
    exact ⟨_, _, _, mem_append_right _ (poll_rid u ▸ u)⟩
  have es : ∀ y ∈ t.sig.st, y ∈ (State.sig { s with pend := s.pend.map fun y => { y with stop := y.stop || (y.aid = q.aid || l.any fun e => (E.ins y.plan).contains (E.nid e.x)) } }).st ∨ y = q.st := fun y u => by
    subst ht; simp only [State.sig, map_append, mem_append, map_cons, map_nil, mem_singleton] at u; exact u.imp_left fun u => (by simpa only [State.sig, meets, Bool.or_assoc, ne_eq, not_true, decide_false, Bool.false_and, Bool.false_or] using u)
  have n2 : ∀ y ∈ (State.sig { s with pend := s.pend.map fun y => { y with stop := y.stop || (y.aid = q.aid || l.any fun e => (E.ins y.plan).contains (E.nid e.x)) } }).st, y.1 ≠ q.rid := fun y u => by
    simp only [State.sig, map_map] at u; obtain ⟨z, u', rfl⟩ := mem_map.1 u; exact nw z u'
  have kv : t.sig.kv = s.sig.kv := by subst ht; simp only [State.sig, ck]; rfl
  have e : t.sig.pl = s.sig.pl ++ [q.id] := by subst ht; simp [State.sig]
  have hq : Has X t.sig q := ⟨⟨by simp [e], by subst ht; simp [State.sig]⟩, fun y u => by
    cases op.2.1.symm.trans (kv ▸ u); exact sg ▸ ok _ _ _ _ w op pl⟩
  have it : Inv T X t (E.sys.rid q :: U) := by
    refine ⟨⟨fun a u b v r => ?_, fun a u b v r => ?_, by subst ht; exact j.sig.load, kv ▸ (by subst ht; exact j.sig.en)⟩, fun y u => by subst ht; cases u; exact .act _ op.1, fun y u => ?_, fun h u => ?_⟩
    · rw [e, mem_append, mem_singleton] at u v; rcases u with u | rfl <;> rcases v with v | rfl
      · exact j.sig.fn a u b v r
      · obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact absurd r (nw y u')
      · obtain ⟨y, u', rfl⟩ := mem_map.1 v; exact absurd r.symm (nw y u')
      · rfl
    · rcases es a u with u | rfl <;> rcases es b v with v | rfl; exact j1.sig.fs a u b v r; exact absurd r (n2 a u); exact absurd r.symm (n2 b v); rfl
    · refine ⟨⟨mem_map_of_mem u, mem_map_of_mem u⟩, kv ▸ ?_⟩; subst ht; rcases mem_append.1 u with u | u
      · obtain ⟨z, u', rfl⟩ := mem_map.1 u; exact (j.pend z u').2
      · cases mem_singleton.1 u; exact kv ▸ hq.2
    · obtain ⟨y, a, b, d⟩ := (j.held h (by subst ht; exact u)).mono (subset_cons_self (E.sys.rid q) U); exact ⟨y, kv ▸ a, e ▸ mem_append_left _ b, d⟩
  obtain ⟨a, b, d⟩ := poll_ok (c := c) it hq
  have mp : Out.planned x (l.map (·.x)) c.co q ∈ [Out.save, .planned x (l.map (·.x)) c.co q] ++ (poll c t q).2 := by simp
  refine ⟨_, a, fun y u => ?_, .inr (.inr ⟨q, rfl, .inr ⟨_, _, mp⟩, ?_, fun p u v => ?_⟩), fun _ y u => .inl ?_, fun _ y u => ?_, fun y u => ⟨y, ?_, rfl, .inl ⟨rfl, (congrArg Sig.top b).trans (by subst ht; rfl), fun z => by have := (congrArg Sig.synced b).symm.trans z; subst ht; exact this⟩⟩, fun n => (nomatch ck.symm.trans n), fun y u => (congrArg (·.en.file) b).trans (by subst ht; exact u)⟩ <;> simp only [R.then, b] at *
  · rcases mem_append.1 u with u | u; rotate_left; exact .inl (d y u)
    rcases mem_cons.1 u with rfl | u; exact .inl trivial; cases mem_singleton.1 u; exact .inr ⟨rfl, w, rfl, k, op, pl⟩
  · exact hq.1.1
  · rcases mem_append.1 (e ▸ u) with u | u; rotate_left; exact .inl (mem_singleton.1 u)
    obtain ⟨z, u', rfl⟩ := mem_map.1 u; have := sp _ u ((es _ v).resolve_right fun x => nw z u' (congrArg (·.1) x)); exact .inr ⟨this.1, of_decide_eq_false (Bool.or_eq_false_iff.1 this.2).1⟩
  · exact e ▸ mem_append_left _ (mem_map_of_mem u)
  · exact (mem_append.1 (e ▸ u)).imp_right fun u => ⟨_, _, q, mp, mem_singleton.1 u, pr⟩
  · exact kv ▸ u
include tr
theorem go_step (j : Inv T X s U) {k q} (a : s.core = some k) (m : q ∈ s.pend) (w : (i = .user (.go .plan q.rid) ∨ i = .user (.go .press q.rid)) ∨ ∃ x, i = .user (.pay x) ∧ q.aid = E.aid x) : ∃ U', Step T X c s U i (go c s k q) U' := by
  obtain ⟨j0, e0, s0⟩ := j.more (·.2.1 = q.aid); obtain ⟨j1, e1, m1, s1⟩ := j0.stop (b := false) (n := false) (mem_map_of_mem m); have m1 := j1.pend _ m1; have e1 := e1.trans e0
  obtain ⟨j2, e2⟩ := j1.act (r := E.sys.rid q) a (.act _ (j.core k a)) (subset_cons_self ..)
  refine ⟨_, Ok.step ?_ (.inr (.inr ⟨q, rfl, .inl ⟨m, w⟩, m1.1.1, fun p u v => ?_⟩)) e1⟩
  · rw [← e2] at m1; unfold go; dsimp only; split
    · exact Ok.to (form_ok tr (by exact j2.of rfl rfl rfl fun _ => .inl) (by exact m1)) (by exact e2)
    · exact Ok.to (poll_ok (by exact j2.of rfl rfl rfl fun _ => .inl) (by exact m1)) (by exact e2)
  · exact (s1 _ v).imp (fun x => j1.sig.fn _ u _ m1.1.1 (congrArg (·.1) x)) fun x => (s0 p (e1 ▸ u) x.1).imp_right of_decide_eq_false
theorem tend_step {s0 : State E} (j : Inv T X s U) {k k0 o1 o2} (a : s.core = some k0) (r : Rch T k U) (e : k.k = k0.k) (ch : i.chain = true ∧ Moved c i s0.sig (State.sig { s with core := k }) (k0.k, k0.v, k0.time, k0.got) (k.k, k.v, k.time, k.got)) (h : ∀ g, ∀ x ∈ o1 ++ o2, Spec T X c g U x)
    (b : s0.core = s.core) (d : s0.pend = s.pend) (n : s0.en = s.en) : Step T X c s0 U i ((tend c s k).1, o1 ++ (tend c s k).2 ++ o2) U := by
  unfold tend; dsimp only; generalize ht : State.mk .. = t
  have it : Inv T X t U := by
    subst ht; refine j.less (fun _ u => by cases u; exact r) (by simp [a, e]) rfl (fun x u => (mem_filter.1 u).imp_right fun v => by simpa only [any_eq_true, decide_eq_true_eq] using v) rfl rfl rfl
  obtain ⟨x, y, z⟩ := (((side_ok (c := c) (m := none) it).then fun _ j e => (wake_ok tr j).to e).then fun _ j e => (cares_ok tr j).to e).then fun _ j e => (bal_ok j).to e
  refine ⟨x, fun o u => .inl ?_, .inl ⟨rfl, fun r u => ⟨?_, by rintro rfl; exact nomatch ch.1⟩⟩, fun _ q u => ?_, fun _ p u => .inl ?_, fun w u => ?_, fun z => (nomatch (b.trans a).symm.trans z), fun w u => (congrArg (·.en.file) y).trans (by subst ht; exact n ▸ u)⟩ <;> simp only [y] at *
  · simp only [mem_append] at u h; rcases u with (u | u) | u; exact h _ o (.inl u); exact z o u; exact h _ o (.inr u)
  · subst ht; simp only [State.sig, d]; exact map_subset _ filter_sublist.subset u
  · subst ht; cases g : s.pend.any fun y => y.aid = q.aid && k.v.keep E.fin y; rotate_left; exact .inl (mem_map_of_mem (mem_filter.2 ⟨d ▸ u, g⟩))
    exact .inr ⟨ch.1, _, rfl, by simpa using any_eq_false.1 g q (d ▸ u), fun p v a => by
      obtain ⟨y, v', rfl⟩ := mem_map.1 v; have := (mem_filter.1 v').2; rw [show y.aid = q.aid from a, g] at this; cases this⟩
  · subst ht; simp only [State.sig, d]; exact map_subset _ filter_sublist.subset u
  · subst ht; simp only [State.sig, b, a] at u; cases u; exact ⟨_, rfl, e, .inr (.inl ch)⟩
end LedgerRules.ConsentProgram
