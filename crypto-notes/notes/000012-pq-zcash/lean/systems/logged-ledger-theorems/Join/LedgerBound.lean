import Join.CoverBound
import Ledger.DummySearch
import Ledger.PrunedForms
/-! The ledger under covers: its bound, and theft in the game where honest approvals are simulated. -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par
theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    ∀ a ∈ l, ∃ b, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.mpr ⟨⟨_, h⟩, ih⟩
theorem forall₂_lookup {ι α β : Type} [BEq ι] [LawfulBEq ι] {R : α → β → Prop} (f : ι → α) (l' : List α) (d : β) {a} :
    ∀ (l : List ι) (m : List β),
    List.Forall₂ R (l.map f ++ l') m → a ∈ l → R (f a) (((l.zip m).lookup a).getD d)
  | x :: l, _, .cons h t, ha => by
    by_cases e : a = x
    · simpa [e] using h
    · simpa [List.lookup_cons, beq_false_of_ne e] using forall₂_lookup f l' d l _ t ((List.mem_cons.mp ha).resolve_left e)

variable {S : Sys} (B : Heads S) (M : Main S) (P : Par S.Hash)
/-- r and r' are the content of one live slot, or one full item whose bodies have equal inner ports. -/
def Paired (pc : S.Port → P.Pc) (H : M.Run) (r r' : S.Rec) : Prop :=
  (∃ o p c, Placed (M.tops H) o p ∧ ¬ S.leaf o.rc.id ∧ o.content c = some [r, r']) ∨
  ∃ z ∈ M.tops H, ∃ z' ∈ M.tops H, z.1.rc = r ∧ z'.1.rc = r' ∧ pc z.2.y = pc z'.2.y
abbrev Item := P.Mined × (ℕ → Ports S.Hash)
/-- How the proof system reads the ledger. -/
structure Reads where
  /-- the ledger's calls in range are inputs of the one h -/
  enc : P.Cl → S.Str
  G : Fm P
  enc_inj : ∀ a b, G.In a → G.In b → enc a = enc b → a = b
  h_eq : ∀ c, G.In c → P.h c = S.h (enc c)
  /-- statement, number of the group, ports, inner port, witness -/
  stm : S.Hd → P.Stmt
  no : S.Hd → Option S.Sl → ℕ
  port : B.Out → Ports S.Hash
  pc : S.Port → P.Pc
  wit : S.Wit → P.Wit
  w0 : S.Wit
  /-- the type that V computes from branch and anchor: its relation implies the type's clauses, in range -/
  typed : S.Ty → ℕ → ℕ → Prop
  rows : ∀ id hd c y t w ch ms (x : P.Mined), x.Ok → typed id x.f.sd.br x.f.l → stm hd = stmt ch ms x.f →
    B.fit id c (.first y t) → S.Rel id hd y w → Rel (stm hd) (no hd c) (port (B.out y)) (pc y) (wit w) ∧ (wit w).Rng x.f
  /-- approvals: type, message, relation; φ on a pair -/
  appr : S.Ty → Prop
  msg : S.Hd → P.K
  appr_leaf : ∀ id, appr id → S.leaf id
  arows : ∀ id hd y w, appr id → S.Rel id hd y w → Appr (pc y)
  phi : ∀ id hd c r r' q Ω, S.φ id hd c [r, r'] q Ω → pc (S.slice id hd c [r, r'] 0 Ω).y = pc (S.slice id hd c [r, r'] 1 Ω).y
variable {B P} in
/-- The validator's tests at group g of a mined form x, with what the seals' readers return: a record on the statement that the pruned
validator derived, covered, with a head that passes Tie; below R an approval on m, paired with it. -/
structure Reads.Group (Z : Reads B P) (H : M.Run) (held : List (S.Rec × S.Body)) (tr : List (P.Mined × P.Stmt)) (x : Item P)
    (g : ℕ) (r : S.Rec) (η : B.Head) (a : S.Rec) : Prop where
  stm : (x.1, Z.stm r.hd) ∈ tr
  typed : Z.typed r.id x.1.f.sd.br x.1.f.l
  no : Z.no r.hd (grp r) = g
  cover : Covered B M H r (some η)
  port : Z.port (B.port η) = x.2 g
  tie : Tie x.1.f g (x.2 g)
  appr : g < x.1.f.sd.R → Z.appr a.id ∧ Z.msg a.hd = P.tid x.1.f.sd ∧ Paired M P Z.pc H r a ∧
    (S.Fresh (M.L H) a ∨ ∃ z ∈ held, key z.1 = key a)
/-- The safety game on the main line M. -/
structure LedgerGame extends Reads B P where
  Acc : M.Run → Prop
  /-- a G-digest of a part of a statement clashes; off this event queries are read with the parts written out -/
  Alias : M.Run → Prop
  view : M.Run → View P
  claims : M.Run → List P.Opening
  claims_named : ∀ H, claims H ⊆ (view H).named
  /-- chain, mints and statements are those of the pruned validator on any moves -/
  δ : ℕ
  ops : M.Run → List (Op P)
  pruned : ∀ H, Acc H → (view H).len = (trail δ (ops H)).1.len ∧ (view H).ch = (trail δ (ops H)).2.1.map (·.1) ∧
    (view H).ms = (trail δ (ops H)).2.2
  tr : ∀ H, Acc H → Tr (view H).ch
  approved : ∀ H, ∀ z ∈ (view H).lg, z.2.Ok
  ranged : ∀ H, Acc H → (view H).Rng G
  rc : M.Run → Item P × ℕ → S.Rec × B.Head
  ap : M.Run → Item P × ℕ → S.Rec
  /-- openings of the first digests that M programmed -/
  held : M.Run → List (S.Rec × S.Body)
  held_ok : ∀ H, ∀ z ∈ held H, B.fit z.1.id (grp z.1) (z.2.τ 0) ∧ (z.1.st 0).d = S.D z.1.id 0 (z.2.τ 0)
  read : ∀ H, Acc H → M.Open H → ¬ Alias H → ∀ x ∈ (view H).items, ∀ g < groups x.1.f.sd.n,
    toReads.Group M H (held H) (trail δ (ops H)).2.1 x g (rc H (x, g)).1 (rc H (x, g)).2 (ap H (x, g))
  /-- the words Y of keys fixed first and never revealed; M simulates an approval only for such a key, on an m that it logged -/
  Hon : M.Run → P.Yt → Prop
  simd : ∀ H, ∀ z ∈ held H, appr z.1.id → ∃ Y k r, Hon H Y ∧ pc z.2.y = P.Lk k Y ∧ (Y, r) ∈ (view H).lg ∧ P.tid r.sd = msg z.1.hd

namespace LedgerGame
variable {B M P} (Y : LedgerGame B M P)
/-- The one-run finder for names and ids succeeds. -/
def ShortCol (H : M.Run) : Prop := Found (fun a => P.bits (S.h a)) ((Y.G.only (Y.view H).short).map Y.enc)
def Three (H : M.Run) : Prop := (Y.view H).Sup (Y.claims H) ∨ (Y.view H).Dbl ∨ (Y.view H).Dev
def Thf (H : M.Run) : Prop := (Y.view H).Thf (Y.Hon H)
/-- The link opens, for an honest word, on a key of F or on another honest word. It always holds once an honest word is a value of F, as in the real game. -/
def Loose (H : M.Run) : Prop := ∃ y k k', Y.Hon H y ∧ ((∃ z, P.Lk k y = P.Lk k' (P.Fk z)) ∨ ∃ y' ≠ y, Y.Hon H y' ∧ P.Lk k y = P.Lk k' y')
theorem _root_.LoggedLedger.Reads.back (Y : Reads B P) {C : Type} (g : S.Hash → C) {l : List P.Cl} (h : NoColl (fun a => g (S.h a)) ((Y.G.only l).map Y.enc)) :
    NoColl (fun c => g (P.h c)) (Y.G.only l) := fun a ha b hb x =>
  Y.enc_inj _ _ (Y.G.mem_only.mp ha).2 (Y.G.mem_only.mp hb).2 (h _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
    (by simpa only [Y.h_eq _ (Y.G.mem_only.mp ha).2, Y.h_eq _ (Y.G.mem_only.mp hb).2] using x))
def idx (H : M.Run) : List (Item P × ℕ) := (Y.view H).items.flatMap fun x => (List.range (groups x.1.f.sd.n)).map (x, ·)
/-- All groups, then the approvals that are not simulated. -/
noncomputable def sel (H : M.Run) : List (S.Rec × Option B.Head) := (Y.idx H).map (fun i => ((Y.rc H i).1, some (Y.rc H i).2)) ++
  ((Y.idx H).filter fun i => i.2 < i.1.1.f.sd.R ∧ S.Fresh (M.L H) (Y.ap H i)).map fun i => (Y.ap H i, none)
noncomputable def rings (H : M.Run) (p : Item P × ℕ → P.Pc) (ws : List S.Wit) : List (View.Ring P) :=
  (Y.view H).items.map fun x g => (p (x, g), Y.wit ((((Y.idx H).zip ws).lookup (x, g)).getD Y.w0))
noncomputable def brk (H : M.Run) (ws : List S.Wit) : List S.Str :=
  (Y.G.only ((Y.view H).all (Y.rings H (fun _ => Y.pc default) ws))).map Y.enc
theorem mem_idx {H i} : i ∈ Y.idx H ↔ i.1 ∈ (Y.view H).items ∧ i.2 < groups i.1.1.f.sd.n := by
  simp only [idx, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨_, a, _, b, e⟩ => e ▸ ⟨a, b⟩, fun h => ⟨_, h.1, _, h.2, rfl⟩⟩
theorem four {H} (op : M.Open H) (a : Y.Acc H) (na : ¬ Y.Alias H) (s1 : ¬ Y.ShortCol H) {y ws}
    (E : Expl B M H (Y.sel H) (Y.held H) y ws) (nc : NoColl (fun a => P.cut (S.h a)) (Y.brk H ws)) :
    ¬ Y.Three H ∧ (Y.Thf H → Y.Loose H) := by
  have rd := Y.read H a op na
  obtain ⟨p1, p2, p3⟩ := Y.pruned H a
  have va : Valid (Y.view H).len (Y.view H).ch (Y.view H).ms := by rw [p1, p2, p3]; exact (trail_ok _ _).1
  have wr : (Y.view H).WitsR (Y.rings H (fun i => Y.pc (y (key (Y.rc H i).1))) ws) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x hx g hg => by
      obtain ⟨r, pt, t, ft⟩ := forall₂_lookup _ _ Y.w0 _ _ E.wit (Y.mem_idx.mpr ⟨hx, hg⟩ : (x, g) ∈ _)
      have z := rd x hx g hg
      have e : Y.stm (Y.rc H (x, g)).1.hd = stmt (Y.view H).ch (Y.view H).ms x.1.f := by rw [p2, p3]; exact (trail_ok _ _).2 _ z.stm
      have := Y.rows _ _ _ _ _ _ _ _ _ (va.each _ (List.mem_map_of_mem hx)) z.typed e ft r
      rwa [z.no, ← pt _ rfl, z.port, e] at this)
  have cl : (Y.view H).Clean := ⟨va, Y.tr H a, fun x hx g hg => (rd x hx g hg).tie, Y.approved H⟩
  have n1 := Y.back P.cut nc
  have n2 := Y.back P.bits (not_not.mp fun n => s1 (found_iff.mpr n))
  obtain ⟨x1, x2, x3, x4⟩ := Fm.four cl (Y.ranged H a) wr n1 n2 (by
    simp only [View.all, rings, List.zip_map_right, List.flatMap_map]; exact List.Subset.refl _) (List.Subset.refl _)
  refine ⟨fun h => h.elim (x1 _ (Y.claims_named H)) fun h => h.elim x2 x3, fun h => ?_⟩
  obtain ⟨z, hz, g, hg, lt, u, k, hon, pc, no⟩ := x4 _ h
  rw [View.ch, rings, List.zip_map'] at hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  obtain ⟨ty, ms, pr, fr⟩ := (rd x hx g hg).appr lt
  have l := (rd x hx g hg).cover.leaf
  have l' := Y.appr_leaf _ ty
  have e : P.Lk k u = Y.pc (y (key (Y.ap H (x, g)))) := pc.symm.trans (by
    rcases pr with ⟨o, p, c, pl, nl, hc⟩ | ⟨z, m, z', m', e, e', q⟩
    · obtain ⟨q, Ω, f, s⟩ := E.slot o p c _ pl nl hc
      simpa only [s 0 _ rfl l, s 1 _ rfl l'] using Y.phi _ _ _ _ _ _ _ f
    · rwa [E.top z m (e ▸ l), E.top z' m' (e' ▸ l'), e, e'] at q)
  rcases fr with fr | ⟨z, m, kz⟩
  · obtain ⟨w, r, -⟩ := forall₂_left E.wit _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨(Y.mem_idx.mpr ⟨hx, hg⟩ : (x, g) ∈ _), decide_eq_true ⟨lt, fr⟩⟩)))
    obtain ⟨z, k', q⟩ := Y.arows _ _ _ _ ty r
    exact ⟨u, k, k', hon, .inl ⟨z, e.trans q⟩⟩
  · have q := (Prod.mk.inj kz).1
    obtain ⟨u', k', r, hon', c, lg, t⟩ := Y.simd H z m ((Rec.of_q q).1 ▸ ty)
    rw [E.sim z m ((Rec.of_q q).1 ▸ l'), kz] at c
    rw [show z.1.hd = _ from Sum.inl.inj (Qry.step.inj q).2.2.1, ms] at t
    exact ⟨u, k, k', hon, .inr ⟨u', fun i => no r (i ▸ lg) t, hon', e.trans c⟩⟩
noncomputable def use : Use B M where
  Cut := P.Cm
  g a := P.cut (S.h a)
  Win H := Y.Acc H ∧ ¬ Y.Alias H ∧ (Y.Three H ∨ (Y.Thf H ∧ ¬ Y.Loose H))
  Short := Y.ShortCol
  sel := Y.sel
  held := Y.held
  held_ok := Y.held_ok
  brk := Y.brk
  cover H op w z hz := by
    rcases List.mem_append.mp hz with h | h <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    · exact (Y.read H w.1 op w.2.1 _ (Y.mem_idx.mp hi).1 _ (Y.mem_idx.mp hi).2).cover
    · obtain ⟨m, d⟩ := List.mem_filter.mp hi
      obtain ⟨ty, -, pr, -⟩ := (Y.read H w.1 op w.2.1 _ (Y.mem_idx.mp m).1 _ (Y.mem_idx.mp m).2).appr (of_decide_eq_true d).1
      refine ⟨Y.appr_leaf _ ty, (of_decide_eq_true d).2, ?_, by simp⟩
      rcases pr with ⟨o, p, c, pl, -, hc⟩ | ⟨-, -, z', m', -, e', -⟩
      exacts [(pl.child (j := 1) hc rfl).imp fun _ x => ⟨_, x⟩, ⟨_, _, .top m', e'⟩]
  witnessed H op w ns y ws E nc := by
    obtain ⟨a, b⟩ := Y.four op w.1 w.2.1 ns E nc
    exact w.2.2.elim a fun h => h.2 (b h.1)
/-- ε_0: a reader fails, the terms of the cover bound, a collision on names, an alias. -/
noncomputable def eps (Q T N Ws m : ℝ) (Wd : B.Kd → ℝ) : ℝ := M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) + flat B Q T N Ws Wd +
  m * M.law.E (fun H => M.t.nq H) + M.law.P Y.ShortCol + M.law.P Y.Alias
theorem of_win {b : ℝ} (a : M.law.P Y.use.Win ≤ b) : M.law.P (fun H => Y.Acc H ∧ Y.Three H) ≤ b + M.law.P Y.Alias ∧
    M.law.P (fun H => Y.Acc H ∧ (Y.Three H ∨ Y.Thf H)) ≤ b + M.law.P Y.Alias + M.law.P Y.Loose := by
  have b := M.law.P_or Y.use.Win Y.Alias
  have c := M.law.P_or (fun H => Y.use.Win H ∨ Y.Alias H) Y.Loose
  refine ⟨(Law.P_mono _ (B := fun H => Y.use.Win H ∨ Y.Alias H) fun H x => ?_).trans (by linarith),
    (Law.P_mono _ (B := fun H => (Y.use.Win H ∨ Y.Alias H) ∨ Y.Loose H) fun H x => ?_).trans (by linarith)⟩ <;>
  simp only [use] <;> grind
theorem bound (ok : S.OK) {Ψ} (wt : S.Weights Ψ) {Q T : ℕ} {N Ws m : ℝ} {Wd} (h : Y.use.Hyp Q T N Ws Wd)
    (hm : S.Max (charge B Ψ T Ws Wd) m) : M.law.P (fun H => Y.Acc H ∧ Y.Three H) ≤ Y.eps Q T N Ws m Wd ∧
    M.law.P (fun H => Y.Acc H ∧ (Y.Three H ∨ Y.Thf H)) ≤ Y.eps Q T N Ws m Wd + M.law.P Y.Loose := by
  have a : M.law.P Y.use.Win ≤ M.law.P Y.ShortCol + _ + _ + _ := Y.use.bound ok wt h hm
  unfold eps
  exact (Y.of_win a).imp (·.trans_eq (by ring)) (·.trans_eq (by ring))
end LedgerGame
end LoggedLedger
