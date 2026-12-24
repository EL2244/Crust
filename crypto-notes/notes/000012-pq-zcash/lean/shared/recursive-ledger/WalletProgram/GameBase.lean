import WalletProgram.AdapterStep
import WalletProgram.CardsApart
import WalletProgram.GroupKeys
import WalletProgram.PlayChains
/-! The program inside the world: truth, provenance, the host's invariant. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N} (G : Env N)
def HE.g (e : HE P) : Option (Grp N) := e.grp.bind (G.grps[·]?)
def HE.who (e : HE P) (m : Nat) : Option Nat := (e.g G).elim (if m = 0 then some e.own else none) (·.mem[m]?.join)
def HE.accs (w : World P) (e : HE P) : List (Acc N) := (e.g G).elim (ones G e.own) (shared w)
def HE.cfg (e : HE P) : Cfg N := ⟨(e.g G).map fun g => (g.label, g.t, g.mem.length), e.born, e.upto, ((e.g G).map (·.mem.idxOf (some e.own))).getD 0⟩
theorem HE.mem {G : Env N} (e : HE P) {x} (h : x ∈ e.g G) : x ∈ G.grps := let ⟨_, _, z⟩ := Option.bind_eq_some_iff.1 h; List.mem_of_getElem? z
theorem Le.ap {w v : World P} (x : Le w v) {p q s y} : Ap w p q s y → Ap v p q s y := fun ⟨i, m⟩ => ⟨i, by
  obtain ⟨r, m', e⟩ := List.mem_map.1 m; obtain ⟨t, a, b⟩ := x.mem m'; exact List.mem_map.2 ⟨t, a, (congrArg Rec.ess (b.2 (by rw [show r.ans = _ from congrArg (·.2.2.2.2) e]; nofun))).trans e⟩⟩
theorem Le.sig {G : Env N} {w v : World P} (x : Le w v) {s} (h : sigOk G w s = true) : sigOk G v s = true := by
  simp only [sigOk, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, World.issued, List.mem_flatMap] at h ⊢
  refine fun y m => (h y m).imp_left fun ⟨r, a, b⟩ => ?_; obtain ⟨t, u, z⟩ := x.mem a
  exact ⟨t, u, by rwa [show t.ans = r.ans from congrArg (·.ans) (z.2 (by rintro e; simp [e] at b))]⟩
theorem Le.asked {w v : World P} (x : Le w v) {i m} (h : w.asked i m = true) : v.asked i m = true := by
  obtain ⟨r, a, b⟩ := List.any_eq_true.1 h; obtain ⟨t, u, z⟩ := x.mem a
  exact List.any_eq_true.2 ⟨t, u, by rwa [show t.use = r.use from congrArg (·.use) z.1, show t.id = r.id from congrArg (·.id) z.1, show t.q = r.q from congrArg (·.q) z.1]⟩
theorem Le.act {w v : World P} (x : Le w v) {i : Nat} {a} (h : w.acts[i]? = some a) : v.acts[i]? = some a := by
  obtain ⟨l, e⟩ := x.acts; rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight)
variable {N : Net} {E : Env} (L : Link N E) (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
structure LawX : Prop where
  blk : ∀ g, S.blk g = S.blk ⟨g.grp, g.born, 0, 0⟩
  time : ∀ {b c}, U.ch (b :: c) → N.time b ≠ 0
  work : ∀ {a b}, U.ch a → U.ch b → a.length ≤ b.length → weight a ≤ weight b
  serv : ∀ b, L.serv b = none      -- no service in the program
structure Laws where (C : LawC L S U) (P : LawP L S U G) (K : LawK L S U G) (A : LawL U G) (X : LawX L S U) (uq : U.Uq)
variable {L}
open Classical in
noncomputable def TU (g : Cfg N) (i : E.I) : Option (Ch (L.env g).sys) := if h : ∃ c, U.ch c ∧ HushGames.tipOf c = L.up i then some (chOf L S g h.choose) else none
/-- built for act i of the world -/
def Blt (w : World L.prog) (k : E.K) (p : E.I × E.I × E.P) : Prop := ∃ i y ln lg v x g a ch ins pl co, w.acts[i]? = some (.pay y ln lg v) ∧ Is L k i y ln lg v.isSome x ∧
  (L.fn g).build a k ch x ins pl co = some p.2.2 ∧ p.2.1 = L.aid i ∧ ∃ c, U.ch c ∧ ∀ n ∈ ins, Unspent (S := (L.env g).sys) k (keptOf L S g k c) (E.nid n)
def Sgn (w : World L.prog) (k : E.K) (p : E.P) (l : List (Nat × E.G)) : Prop := (l.map (·.1)).Nodup ∧ ∀ y ∈ l, ∃ e sg pf rd d g m, ∃ h : Host L g, sigOk G w sg = true ∧ E.good (L.ora e [] sg pf) k p rd d y.2 = true ∧
  E.place d = y.1 ∧ U.st ⟨g, h⟩ ∧ (∃ c ∈ h.s.core, c.k = k) ∧ (m, d) ∈ h.s.cards ∧ (L.fn g).cdAcct d = E.acct p
def XO (w : World L.prog) (e : HE L.prog) (g : Cfg N) : (L.env g).Pv where
  fine k p l := Blt S U w k p ∧ Sgn U G w k p.2.2 l
  card m d := ∀ p ∈ e.who G m, ∃ q s y, Ap w p q s (.card d, y)
  key := U.host g
  booted r := ∃ x ∈ e.g G, ∃ k ∈ x.key w, N.avk k = N.avk (N.many (L.ro g.grp r))
  nil h := ⟨h.1, .nil, nofun⟩
def At (w : World L.prog) (t : N.I) (p : Chain N → Prop) : Prop := ∃ c ∈ w.chains, HushGames.tipOf c = t ∧ p c
structure FOk (w : World L.prog) (f : L.File) : Prop where
  host : ∃ g, U.host g f.2.1
  view : ∃ k V, Rch (E := L.env ⟨f.1.1, f.1.2, 0, 0⟩) (TU S U _) k V ∧ k.k = f.2.1 ∧ k.v = f.2.2.1
  tip : At w (L.up f.2.2.1.tip) fun _ => True
  fn : Fun (f.2.2.2.1.map (·.id)) ∧ Fun (f.2.2.2.1.map (·.st))
  fine : ∀ q ∈ f.2.2.2.1, Blt S U w f.2.1 q.id ∧ Sgn U G w f.2.1 q.plan q.sigs
def Gots {g} (w : World L.prog) (l : List (N.I × Nat)) (s : Sig (L.env g)) (got : Nat) : Prop := ∀ y ∈ l, At w y.1 fun c => c.length ≤ s.mx ∧ (c.length = s.mx → got ≤ y.2)
structure M {g} (w : World L.prog) (e : HE L.prog) (h : Host L g) (V : List E.I) : Prop where
  inv : Inv (TU S U g) (XO S U G w e g) h.s V
  nil : h.s.core = none → V = [] ∧ h.s.pend = [] ∧ h.s.load = L.load g h.fs
  fs : ∀ f ∈ h.fs, FOk S U G w f
  key : ∀ k ∈ h.s.sig.kv, U.host g k.1 ∧ (At w (L.up k.2.1.tip) fun _ => True) ∧ (k.2.2.1 ≠ 0 → k.2.2.2 ≤ w.now ∧ At w (L.up k.2.1.tip) fun c => ∃ b ∈ c.head?, N.hdr b ∈ e.heard)
  hs : h.hs ⊆ e.heard
  seen : h.s.seen ≤ 1000 * e.last
  ok : h.s.ok ≠ 0 → ∃ o ∈ e.ok, h.s.ok ≤ o
  top : ∀ k ∈ h.s.sig.kv, (E.stream = false → h.s.sig.top = 0) ∧ (E.stream = true → h.s.sig.top = h.s.sig.mx) ∧ (h.s.synced = true → k.2.2.1 ≠ 0 → k.2.1.ids.size = h.s.sig.mx)
  found : h.s.found = true → (L.env g).n ≠ 1
  shown : ∀ s ∈ e.shown, ∃ k ∈ h.s.sig.kv, k.2.2.1 ≠ 0 ∧ Gots w e.gots h.s.sig k.2.2.2 ∧ At w s.1 (·.length ≤ h.s.sig.mx)
  cd : Cd h.s
  via : ∀ y ∈ h.via, ∃ i p ln lg, w.acts[i]? = some (.pay p ln lg (some y.2)) ∧ y.1 = L.aid i
/-- the host as the world made it -/
structure Own (w : World L.prog) (e : HE L.prog) (g : Cfg N) : Prop where
  cfg : g = e.cfg G
  own : e.own < G.seeds.length ∧ (e.grp.isSome = true → ∃ x ∈ e.g G, e.own ∈ x.hon)
  heard : ∀ y ∈ e.heard, ∃ b c, b :: c ∈ w.chains ∧ N.hdr b = y
  last : e.last ≤ w.now
variable {S U G} (Λ : Laws L S U G) {g : Cfg N} {w v : World L.prog} {e : HE L.prog} {h : Host L g} {V : List E.I}
theorem TU_inv {i M} (x : TU S U g i = some M) : ∃ c, U.ch c ∧ HushGames.tipOf c = L.up i ∧ M = chOf L S g c := by
  unfold TU at x; split at x <;> cases x; rename_i y; exact ⟨_, y.choose_spec.1, y.choose_spec.2, rfl⟩
theorem Cd.of {s t : State E} (a : Cd s) (b : t.sig = s.sig) : Cd t := by
  have c : t.cards = s.cards := congrArg Sig.cards b; have d : t.en = s.en := congrArg Sig.en b; exact ⟨by rw [b, c]; exact a.one, by rw [c, d]; exact a.many⟩
theorem chOf_len : ∀ c, (chOf L S g c).length = c.length | [] => rfl | _ :: c => congrArg (· + 1) (chOf_len c)
theorem At.le {t p} (x : Le w v) : At w t p → At v t p := fun ⟨c, a, b⟩ => ⟨c, x.chains.subset a, b⟩
theorem Blt.le (x : Le w v) {k p} : Blt S U w k p → Blt S U v k p := fun ⟨i, y, a, b, c, d, e, f, j, l, m, n, o, r⟩ => ⟨i, y, a, b, c, d, e, f, j, l, m, n, x.act o, r⟩
theorem Sgn.le (x : Le w v) {k p l} (a : Sgn U G w k p l) : Sgn U G v k p l := ⟨a.1, fun y m => let ⟨a, b, c, d, e, f, g, h, i, j⟩ := a.2 y m; ⟨a, b, c, d, e, f, g, h, x.sig i, j⟩⟩
theorem FOk.le (x : Le w v) {f} (a : FOk S U G w f) : FOk S U G v f := ⟨a.host, a.view, a.tip.le x, a.fn, fun q m => ⟨(a.fine q m).1.le x, (a.fine q m).2.le x⟩⟩
theorem Own.le (x : Le w v) (a : Own G w e g) : Own G v e g := ⟨a.cfg, a.own, fun y m => let ⟨b, c, d, f⟩ := a.heard y m; ⟨b, c, x.chains.subset d, f⟩, Nat.le_trans a.last x.now⟩
include Λ
theorem TU_eq {c i} (x : U.ch c) (t : HushGames.tipOf c = L.up i) : TU S U g i = some (chOf L S g c) := by
  have y : ∃ c, U.ch c ∧ HushGames.tipOf c = L.up i := ⟨c, x, t⟩
  rw [TU, dif_pos y, Λ.uq _ _ y.choose_spec.1 x (y.choose_spec.2.trans t.symm)]
theorem TU_truth : Truth (S := (L.env g).sys) (TU S U g) := by
  refine ⟨TU_eq Λ (c := []) trivial Λ.C.gen.symm, fun x => ?_, fun x => ?_⟩ <;> obtain ⟨c, a, b, d⟩ := TU_inv x <;> cases c <;> cases d
  · exact ⟨(congrArg L.dn b).trans (Λ.C.du _), TU_eq Λ a.2 (Λ.C.ud _).symm⟩
  · exact (Λ.C.du _).symm.trans ((congrArg L.dn (Λ.C.gen.trans b).symm).trans (Λ.C.du _))
theorem TU_cfg : TU S U g = TU S U ⟨g.grp, g.born, 0, 0⟩ := by
  have : ∀ c, chOf L S g c = chOf L S ⟨g.grp, g.born, 0, 0⟩ c := fun c => by induction c with | nil => rfl | cons b c i => simp only [chOf, i, Λ.X.blk g]
  funext i; simp only [TU, this]
theorem M.le (x : Le w v) (i : WInv U G w) (j : WInv U G v) (a : M S U G w e h V) : M S U G v e h V :=
  ⟨a.inv.mono (fun _ _ _ y => ⟨y.1.le x, y.2.le x⟩) (fun _ _ y p u => let ⟨q, s, z, t⟩ := y p u; ⟨q, s, z, x.ap t⟩) (fun _ => id)
      fun _ ⟨r, u, k, y, z⟩ => ⟨r, u, k, HushGames.key_mono Λ.A i j x.ap (e.mem u) y, z⟩,
    a.nil, fun f m => (a.fs f m).le x, fun k m => (a.key k m).imp_right (.imp (At.le x) fun y n => (y n).imp (Nat.le_trans · x.now) (At.le x)), a.hs, a.seen, a.ok, a.top, a.found,
    fun s m => let ⟨k, p, q, r, t⟩ := a.shown s m; ⟨k, p, q, fun y u => (r y u).le x, t.le x⟩, a.cd, fun y m => let ⟨i, p, b, c, d, f⟩ := a.via y m; ⟨i, p, b, c, x.act d, f⟩⟩
/-- the View is that of the chain at the tip -/
theorem M.view (i : WInv U G w) (a : M S U G w e h V) {k} (m : k ∈ h.s.sig.kv) {c} (u : c ∈ w.chains) (t : HushGames.tipOf c = L.up k.2.1.tip) :
    k.2.1 = viewOf (S := (L.env g).sys) k.1 (keptOf L S g k.1 c) ∧ k.2.1.ids.size = c.length ∧ k.2.1.chain.length = c.length := by
  obtain ⟨k0, x, rfl⟩ := Option.map_eq_some_iff.1 m
  have y := (cache (Tk_truth (TU_truth Λ) _) (a.inv.core k0 x) (L := keptOf L S g k0.k c) (by rw [Tk, TU_eq Λ (i.ch c u) t]; rfl)).1
  have l : (keptOf L S g k0.k c).length = c.length := by have := congrArg length (kept_len (E := L.env g) k0.k (chOf L S g c)); rw [length_map, length_map, chOf_len] at this; exact this
  refine ⟨y, ?_, ?_⟩ <;> dsimp only <;> rw [y, viewOf_eq] <;> simpa using l
theorem FOk.load {f} (y : FOk S U G w f) : Rch (E := L.env ⟨f.1.1, f.1.2, 0, 0⟩) (TU S U _) (boot f.2.1 f.2.2.1) [] ∧ (boot (S := (L.env ⟨f.1.1, f.1.2, 0, 0⟩).sys) f.2.1 f.2.2.1).v = f.2.2.1 := by
  obtain ⟨c, V, p, q1, q2⟩ := y.view; rw [← q1, ← q2]; exact ⟨.load _ p fun _ => rfl, reboot (TU_truth Λ) p⟩
theorem load_ok {fs} (a : ∀ f ∈ fs, FOk S U G w f) (n : [] ∈ w.chains) {k} (u : U.host g k) : ∀ d ∈ L.load g fs k, (Rch (TU S U g) (boot (S := (L.env g).sys) k d.1) [] ∧ At w (L.up (boot (S := (L.env g).sys) k d.1).v.tip) fun _ => True) ∧
    ∃ f ∈ fs, f.2.1 = k ∧ d.2 = f.2.2.2 ∧ (f.1 = (g.grp, g.born) → HEq (boot (S := (L.env g).sys) k d.1).v f.2.2.1) := fun d m => by
  obtain ⟨⟨g0, k0, v0, r⟩, x, rfl⟩ := Option.map_eq_some_iff.1 m; have y := a _ (mem_of_find?_eq_some x); obtain ⟨g', z⟩ := y.host
  have : k0 = k := Λ.C.kid z u (by simpa using find?_some x)
  subst this; dsimp only; split
  · subst g0; have ⟨ld, rb⟩ := y.load Λ; rw [TU_cfg Λ]
    exact ⟨⟨ld, rb.symm ▸ y.tip⟩, _, mem_of_find?_eq_some x, rfl, rfl, fun _ => heq_of_eq rb⟩
  · have : boot (S := (L.env g).sys) k0 (some (.new k0)) = boot k0 none := by simp [boot, Option.filter, View.new]
    rw [this]; exact ⟨⟨.empty (S := (L.env g).sys) k0, [], n, Λ.C.gen.symm, trivial⟩, _, mem_of_find?_eq_some x, rfl, rfl, (absurd · ‹_›)⟩
/-- the host runs on the keys of its accounts -/
theorem M.keys (i : WInv U G w) (o : Own G w e g) (a : M S U G w e h V) {k} (m : k ∈ h.s.sig.kv) : S.ks k.1 = (e.accs G w).map (·.1) ∧ ∀ x ∈ e.g G, ∀ r ∈ h.s.en.file, x.key w = some (N.many (L.ro g.grp r)) := by
  have en := a.inv.sig.en; have u := (a.key k m).1; have c := o.cfg; have mk := Option.mem_map_of_mem (·.1) m; unfold HE.cfg at c; unfold HE.accs
  cases x : e.g G with
  | none =>
    rw [x] at c; subst c; obtain ⟨l, p, -, q⟩ := en.one rfl _ mk; have sd := getElem?_eq_getElem o.own.1; refine ⟨?_, nofun⟩
    rw [Λ.K.one sd (fun d y => let ⟨q, s, z, t⟩ := q d y e.own (by simp [HE.who, x]); ⟨q, s, z, (i.ap t).1⟩) p u]; simp [HushGames.ones, sd]
  | some y =>
    rw [x] at c; have mg : y ∈ G.grps := e.mem x
    have f := i.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have f := f.2 y mg
    have n : (L.env g).n = y.mem.length := by rw [c]; rfl
    obtain ⟨r, p, q, t⟩ := en.keys (by omega) _ mk; have t' : (L.env g).t r = y.t := by subst c; rfl
    obtain ⟨J, nd, ln, z⟩ : ∃ J : List Nat, J.Nodup ∧ J.length = h.s.sig.en.seen.length ∧ ∀ j ∈ J, toString j ∈ h.s.sig.en.seen ∧ j < (L.env g).n ∧ ∃ d, (L.env g).fit r d = true ∧ (XO S U G w e g).card j d := by
      have s1 := en.nd; have s2 := en.seen; rw [en.ros r p] at s2; generalize h.s.sig.en.seen = l at s1 s2
      induction l with
      | nil => exact ⟨[], .nil, rfl, nofun⟩
      | cons s l ih =>
        obtain ⟨J, a1, a2, a3⟩ := ih (nodup_cons.1 s1).2 fun t u => s2 t (mem_cons_of_mem _ u); obtain ⟨_, ⟨⟩, j, b1, d, rfl, b2⟩ := s2 _ mem_cons_self
        exact ⟨j :: J, nodup_cons.2 ⟨fun u => (nodup_cons.1 s1).1 (a3 j u).1, a1⟩, by simp [a2], fun t u => (mem_cons.1 u).elim (fun u => by rw [u]; exact ⟨mem_cons_self, b1, d, b2⟩) fun u => (a3 t u).imp_left (mem_cons_of_mem _)⟩
    have ky : y.key w = some (N.many (L.ro g.grp r)) := HushGames.key_of_cards Λ.A i mg nd (fun j u => n ▸ (z j u).2.1)
      ((en.booted r p).symm.imp (by omega) fun ⟨_, b, d⟩ => by cases x.symm.trans b; exact ⟨by omega, d⟩) fun j s p' b => by
        obtain ⟨-, -, d, b1, b2⟩ := z j s; obtain ⟨_, _, _, b3⟩ := b2 p' (by simp [HE.who, x, b]); exact card_joined Λ.K i (by rw [c]; rfl) b1 b3 (by rw [show k.1 = _ from q] at u; exact u)
    exact ⟨by rw [show k.1 = _ from q, Λ.K.many g r (by rw [c]; rfl)]; simp [HushGames.shared, ky], fun _ b _ d => by cases b; cases p.symm.trans d; exact ky⟩
end LedgerRules.ConsentProgram
