import WalletProgram.WalletProgram
import HostLayer.ShellParts
/-! Invariants of the wallet program, for any Env: definitions. T: true chains; X: where files and cards come from. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
structure Prov (K I P G Cd Ro : Type) where
  (fine : K → I × I × P → List (Nat × G) → Prop) (card : Nat → Cd → Prop) (key : K → Prop) (booted : Ro → Prop)      -- key: may boot; booted: came with the boot
  nil : ∀ {k p g}, fine k p g → fine k p []
abbrev Env.Pv (E : Env) := Prov E.K E.I E.P E.G E.Cd E.Ro
variable {E : Env} (T : E.I → Option (Ch E.sys)) (X : E.Pv)
/-- chains as this host keeps them -/
def kept (k : E.K) (L : Ch E.sys) : Ch E.sys := if E.stream then thinCh (S := E.sys) k (E.thin k) L else L
def Tk (k : E.K) (i : E.I) : Option (Ch E.sys) := (T i).map (kept k)
def Rch (k : St E.sys) (U : List E.I) : Prop := Reach (Tk T k.k) k U
/-- St.build on St.pick for the act x; every kept file of the act and every loose file is met, unless the user waived it -/
def Plan (c : Ctx E) (s : State E) (k : St E.sys) (x : E.Act) (ins : List E.N) (q : E.Q) : Prop :=
  ∃ l rd, ∃ p, k.pick (clk c s) p (askOf c s k x) rd = some l ∧ ins = l.map (·.x) ∧
    ((askOf c s k x).sure = false → ∀ y ∈ s.pend, y.aid = E.aid x ∨ owed s k x y = true → meets 0 l y = true) ∧ k.build (clk c s) c.a (x, ins, s.cards.map (E.place ·.2)) c.co = some q
abbrev Env.Q.id (q : E.Q) : E.I × E.I × E.P := (q.rid, q.aid, q.plan)
abbrev Env.Q.st (q : E.Q) : E.I × Bool := (q.rid, q.stop)
/-- what the helpers leave alone -/
structure Sig (E : Env) where
  (kv : Option (E.K × View E.sys × Nat × Nat)) (ok top : Nat) (synced : Bool) (cards : List (Nat × E.Cd)) (en : En E.Ro) (load : E.K → Option (Disk E)) (pl : List (E.I × E.I × E.P)) (st : List (E.I × Bool))
def State.sig (s : State E) : Sig E := ⟨s.core.map fun k => (k.k, k.v, k.time, k.got), s.ok, s.top, s.synced, s.cards, s.en, s.load, s.pend.map (·.id), s.pend.map (·.st)⟩
def Fun {α β} (l : List (α × β)) : Prop := ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y
/-- St.made gave this form, in this life, for a file with enough answers -/
def MadeOk (U : List E.I) (k : E.K) (q : E.Q) (m : Made E.sys) : Prop := E.sys.rid q ∈ U ∧ X.fine k q.id q.sigs ∧ E.need k q.plan ≤ q.sigs.length ∧
  ∃ k0 U0 n a co k1, Rch T k0 U0 ∧ k0.k = k ∧ k0.made n a q m.an co = some (m, k1)
def LoadOk (load : E.K → Option (Disk E)) : Prop := ∀ k, X.key k → ∀ d ∈ load k, Rch T (boot (S := E.sys) k d.1) [] ∧ Fun (d.2.1.map (·.id)) ∧ Fun (d.2.1.map (·.st)) ∧ ∀ q ∈ d.2.1, X.fine k q.id q.sigs
structure EnOk (en : En E.Ro) (cards : List (Nat × E.Cd)) (k : Option E.K) : Prop where
  ros : ∀ r ∈ en.file, en.ros = some r
  nd : en.seen.Nodup
  seen : ∀ m ∈ en.seen, ∃ r ∈ en.ros, ∃ i < E.n, ∃ d, m = toString i ∧ E.fit r d = true ∧ X.card i d
  fit : E.n ≠ 1 → ∀ x ∈ cards, ∃ r ∈ en.ros, E.fit r x.2 = true
  keys : E.n ≠ 1 → ∀ x ∈ k, ∃ r ∈ en.file, x = E.keysR r ∧ min E.n (E.t r) ≤ en.seen.length
  booted : ∀ r ∈ en.file, X.booted r ∨ E.n ≤ en.seen.length
  crd : ∀ x ∈ cards, x.1 < E.n ∧ X.card x.1 x.2
  one : E.n = 1 → ∀ x ∈ k, ∃ l, E.keys1 l = some x ∧ l.length = E.accts ∧ ∀ d ∈ l, X.card 0 d
structure SigOk (g : Sig E) : Prop where
  fn : Fun g.pl
  fs : Fun g.st
  load : LoadOk T X g.load
  en : EnOk X g.en g.cards (g.kv.map (·.1))
def HeldOk (g : Sig E) (U : List E.I) (h : Held E) : Prop := ∃ k ∈ g.kv, h.q.id ∈ g.pl ∧ MadeOk T X U k.1 h.q h.m ∧ ∀ w ∈ h.w, E.is w.1 h.m.w = true
def Has (g : Sig E) (q : E.Q) : Prop := (q.id ∈ g.pl ∧ q.st ∈ g.st) ∧ ∀ k ∈ g.kv, X.fine k.1 q.id q.sigs
structure Inv (s : State E) (U : List E.I) : Prop where
  sig : SigOk T X s.sig
  core : ∀ k ∈ s.core, Rch T k U
  pend : ∀ q ∈ s.pend, Has X s.sig q
  held : ∀ h ∈ s.held, HeldOk T X s.sig U h.2
variable (c : Ctx E)
def Sig.t (g : Sig E) : Nat := clock (c.now / 1000) g.ok
/-- k is the core at the moment of an output: reachable, fresh, synced, on a known branch -/
def Op (g : Sig E) (U : List E.I) (k : St E.sys) : Prop := Rch T k U ∧ g.kv = some (k.k, k.v, k.time, k.got) ∧ k.fresh (g.t c) = true ∧ g.synced = true ∧ E.known (k.v.chain.length + 1) = true
def Spec (g : Sig E) (U : List E.I) : Out E → Prop
  | .pack _ w q _ => ∃ k, Op T c g U k ∧ Has X g q ∧ q.stop = false ∧ ∃ q0 m, q0.id = q.id ∧ MadeOk T X U k.k q0 m ∧ E.is w m.w = true ∧
      k.leave (g.t c) q m = true ∧ E.leave k.v.chain.length q.plan (prev k q) m.an = true
  | .job j x => ∃ k q m k1, Op T c g U k ∧ Has X g q ∧ q.stop = false ∧ MadeOk T X U k.k q m ∧ k.made (g.t c) c.a q m.an c.co = some (m, k1) ∧ x = E.job c.a m.w q.plan j ∧ ∃ u t, j = E.hash "job" [u, q.rid, t]
  | .make _ q an f _ _ => ∃ k ∈ g.kv, ∃ m, MadeOk T X U k.1 q m ∧ an = m.an ∧ f = m.w
  | .press m i x _ => ∃ k q d rd, Op T c g U k ∧ Has X g q ∧ q.rid = i ∧ q.stop = false ∧ k.attended (g.t c) (E.sys.rid q) = true ∧ k.v.due q = true ∧
      (m, d) ∈ g.cards ∧ E.cdAcct d = E.acct q.plan ∧ x = E.req c.a k.k q.plan rd d
  | .bal _ x p => p.map (·.id) = g.pl ∧ ∀ y ∈ x, ∃ k, Op T c g U k ∧ y = k.v
  | .aux w _ => w = "" ∨ ∃ k, Op T c g U k
  | .shw .. | .planned .. | .roster _ | .leaf _ | .share .. | .enrol .. | .ones => False      -- only in pay and enrolment
  | _ => True
def Ok (g : Sig E) (U : List E.I) (r : R E) : Prop := Inv T X r.1 U ∧ r.1.sig = g ∧ ∀ o ∈ r.2, Spec T X c g U o
variable {T X c} {s : State E} {U : List E.I} {g : Sig E}
theorem Tk_truth (h : Truth (S := E.sys) T) (k) : Truth (S := E.sys) (Tk T k) := by
  unfold Tk kept; cases E.stream
  · simpa using h
  · exact thin_truth h
theorem Ok.then {r f} (a : Ok T X c g U r) (b : ∀ s, Inv T X s U → s.sig = g → Ok T X c g U (f s)) : Ok T X c g U (r.then f) :=
  have b := b _ a.1 a.2.1; ⟨b.1, b.2.1, fun o m => (mem_append.1 m).elim (a.2.2 o) (b.2.2 o)⟩
theorem Ok.each {α} {f : α → State E → R E} {l} (h : ∀ a ∈ l, ∀ s, Inv T X s U → s.sig = g → Ok T X c g U (f a s)) (i : Inv T X s U) (e : s.sig = g) : Ok T X c g U (each l s f) := by
  unfold LedgerRules.ConsentProgram.each; have : Ok T X c g U (s, []) := ⟨i, e, nofun⟩; generalize ((s, []) : R E) = r at this
  induction l generalizing r with
  | nil => exact this
  | cons a l ih => exact ih (fun b m => h b (mem_cons_of_mem _ m)) _ (this.then (h a mem_cons_self))
/-- fields that no invariant reads; held forms that are sound -/
theorem Inv.of (i : Inv T X s U) {t : State E} (a : t.sig = s.sig) (b : t.core = s.core) (d : t.pend = s.pend) (e : ∀ h ∈ t.held, h ∈ s.held ∨ HeldOk T X s.sig U h.2) : Inv T X t U :=
  ⟨a ▸ i.sig, b ▸ i.core, by rw [a, d]; exact i.pend, fun h m => a ▸ (e h m).elim (i.held h) id⟩
theorem map_upd {β} {f : E.Q → β} {q : E.Q} (h : Fun (s.pend.map fun x => (x.rid, f x))) (m : (q.rid, f q) ∈ s.pend.map fun x => (x.rid, f x)) :
    (s.upd q).pend.map (fun x => (x.rid, f x)) = s.pend.map fun x => (x.rid, f x) := by
  simp only [State.upd, map_map]; refine map_congr_left fun x u => ?_
  simp only [Function.comp]; split; exact (h _ (mem_map_of_mem u) _ m ‹_›).symm; rfl
theorem Inv.upd (i : Inv T X s U) {q} (m : Has X s.sig q) : Inv T X (s.upd q) U ∧ (s.upd q).sig = s.sig := by
  have e : (s.upd q).sig = s.sig := by simp only [State.sig, map_upd i.sig.fn m.1.1, map_upd i.sig.fs m.1.2]; rfl
  refine ⟨⟨e ▸ i.sig, i.core, fun x v => e ▸ ?_, fun h v => e ▸ i.held h v⟩, e⟩
  obtain ⟨y, w, rfl⟩ := mem_map.1 v; split; exact m; exact i.pend y w
theorem on_inv (i : Inv T X s U) {k} (h : s.on c = some k) : s.core = some k ∧ Op T c s.sig U k := by
  simp only [State.on, Option.filter_eq_some_iff, Bool.and_eq_true] at h
  exact ⟨h.1, i.core k h.1, by simp [State.sig, h.1], h.2.1.1, h.2.1.2, h.2.2⟩
theorem file_inv {i q} (h : s.file i = some q) : q ∈ s.pend ∧ q.rid = i := ⟨mem_of_find?_eq_some h, by simpa using find?_some h⟩
theorem HeldOk.mono {U' h} (a : HeldOk T X g U h) (u : U ⊆ U') : HeldOk T X g U' h := let ⟨k, x, y, z, w⟩ := a; ⟨k, x, y, ⟨u z.1, z.2⟩, w⟩
/-- the core armed once more -/
theorem Inv.act (i : Inv T X s U) {k r U'} (a : s.core = some k) (h : Rch T (k.act r) U') (u : U ⊆ U') :
    Inv T X { s with core := k.act r } U' ∧ State.sig { s with core := k.act r } = s.sig := by
  have e : State.sig { s with core := k.act r } = s.sig := by simp only [State.sig, a]; rfl
  exact ⟨⟨e ▸ i.sig, fun x v => by cases v; exact h, e ▸ i.pend, fun h v => e ▸ (i.held h v).mono u⟩, e⟩
/-- the stop flag of a file is set -/
theorem Inv.stop (i : Inv T X s U) {q b n} (m : q ∈ s.pend) : let t := s.upd { q with stop := b, nay := n }
    Inv T X t U ∧ t.sig.pl = s.sig.pl ∧ { q with stop := b, nay := n } ∈ t.pend ∧ ∀ y ∈ t.sig.st, y = (q.rid, b) ∨ y ∈ s.sig.st ∧ y.1 ≠ q.rid := by
  have e := map_upd (q := { q with stop := b, nay := n }) i.sig.fn (i.pend q m).1.1; intro t; have e : t.sig.pl = s.sig.pl := e
  have z : ∀ y ∈ t.pend, y = { q with stop := b, nay := n } ∨ y ∈ s.pend ∧ y.rid ≠ q.rid := fun y u => by obtain ⟨x, w, rfl⟩ := mem_map.1 u; split; exact .inl rfl; exact .inr ⟨w, ‹_›⟩
  have w : ∀ y ∈ t.sig.st, y = (q.rid, b) ∨ y ∈ s.sig.st ∧ y.1 ≠ q.rid := fun y u => by obtain ⟨x, w, rfl⟩ := mem_map.1 u; exact (z x w).imp (congrArg Env.Q.st) fun a => ⟨mem_map_of_mem a.1, a.2⟩
  refine ⟨⟨⟨e ▸ i.sig.fn, fun x u y v r => ?_, i.sig.load, i.sig.en⟩, i.core, fun y u => ⟨⟨mem_map_of_mem u, mem_map_of_mem u⟩, ?_⟩, fun h u => ?_⟩, e, mem_map.2 ⟨q, m, by simp⟩, w⟩
  · rcases w x u with rfl | a <;> rcases w y v with rfl | b; rfl; exact absurd r.symm b.2; exact absurd r a.2; exact i.sig.fs x a.1 y b.1 r
  · rcases z y u with rfl | a; exact (i.pend q m).2; exact (i.pend y a.1).2
  · unfold HeldOk; rw [e]; exact i.held h u
theorem Inv.more (i : Inv T X s U) (f : E.I × E.I × E.P → Bool) : let t : State E := { s with pend := s.pend.map fun y => { y with stop := y.stop || f y.id } }
    Inv T X t U ∧ t.sig.pl = s.sig.pl ∧ ∀ p ∈ s.sig.pl, (p.1, false) ∈ t.sig.st → (p.1, false) ∈ s.sig.st ∧ f p = false := by
  intro t; have e : t.sig.pl = s.sig.pl := by simp [t, State.sig]
  refine ⟨⟨⟨e ▸ i.sig.fn, fun x u y v r => ?_, i.sig.load, i.sig.en⟩, i.core, fun y u => ⟨⟨mem_map_of_mem u, mem_map_of_mem u⟩, ?_⟩, fun h u => ?_⟩, e, fun p u v => ?_⟩
  · simp only [t, State.sig, map_map] at u v; obtain ⟨a, u', rfl⟩ := mem_map.1 u; obtain ⟨b, v', rfl⟩ := mem_map.1 v
    have x := i.sig.fn _ (mem_map_of_mem u') _ (mem_map_of_mem v') r; have y := i.sig.fs _ (mem_map_of_mem u') _ (mem_map_of_mem v') r
    exact Prod.ext r (show (a.stop || f a.id) = (b.stop || f b.id) by rw [x, show a.stop = b.stop from congrArg (·.2) y])
  · obtain ⟨a, u', rfl⟩ := mem_map.1 u; exact (i.pend a u').2
  · unfold HeldOk; rw [e]; exact i.held h u
  · simp only [t, State.sig, map_map] at v; obtain ⟨a, v', r⟩ := mem_map.1 v; simp only [Function.comp, Prod.mk.injEq, Bool.or_eq_false_iff] at r
    exact ⟨mem_map.2 ⟨a, v', Prod.ext r.1 r.2.1⟩, i.sig.fn _ (mem_map_of_mem v') _ u r.1 ▸ r.2.2⟩
theorem Inv.mono {X' : E.Pv} (i : Inv T X s U) (a : ∀ k p g, X.fine k p g → X'.fine k p g) (b : ∀ m d, X.card m d → X'.card m d) (ky : ∀ k, X'.key k → X.key k) (bt : ∀ r, X.booted r → X'.booted r) : Inv T X' s U :=
  have e := i.sig.en
  ⟨⟨i.sig.fn, i.sig.fs, fun k o d u => let ⟨x, y, z, w⟩ := i.sig.load k (ky k o) d u; ⟨x, y, z, fun q m => a _ _ _ (w q m)⟩, e.ros, e.nd, fun m u => let ⟨r, x, j, y, d, z, w, v⟩ := e.seen m u; ⟨r, x, j, y, d, z, w, b _ _ v⟩,
    e.fit, e.keys, fun r u => (e.booted r u).imp_left (bt r), fun x u => (e.crd x u).imp_right (b _ _), fun n x u => let ⟨l, y, z, w⟩ := e.one n x u; ⟨l, y, z, fun d m => b _ _ (w d m)⟩⟩, i.core,
    fun q m => ⟨(i.pend q m).1, fun k u => a _ _ _ ((i.pend q m).2 k u)⟩, fun h m => let ⟨k, x, y, ⟨z1, z2, z3⟩, w⟩ := i.held h m; ⟨k, x, y, ⟨z1, a _ _ _ z2, z3⟩, w⟩⟩
end LedgerRules.ConsentProgram
