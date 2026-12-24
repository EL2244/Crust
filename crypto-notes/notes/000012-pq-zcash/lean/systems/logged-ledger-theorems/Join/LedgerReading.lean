import Join.RaidBytes
import Join.ProverCrew
import BranchLedger.ByteEncoding
import BranchLedger.Restore
/-! The tops on a ledger with branches: games, seals, devices of several types, theft and freezing. -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.BranchTops
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers BranchLedgers.Par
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
  δ : P.Sched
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
theorem _root_.LoggedLedger.BranchTops.Reads.back (Y : Reads B P) {C : Type} (g : S.Hash → C) {l : List P.Cl} (h : NoColl (fun a => g (S.h a)) ((Y.G.only l).map Y.enc)) :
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
theorem of_win {b : ℝ} (a : M.law.P Y.use.Win ≤ b) : M.law.P (fun H => Y.Acc H ∧ Y.Three H) ≤ b + M.law.P Y.Alias ∧
    M.law.P (fun H => Y.Acc H ∧ (Y.Three H ∨ Y.Thf H)) ≤ b + M.law.P Y.Alias + M.law.P Y.Loose := by
  have b := M.law.P_or Y.use.Win Y.Alias
  have c := M.law.P_or (fun H => Y.use.Win H ∨ Y.Alias H) Y.Loose
  refine ⟨(Law.P_mono _ (B := fun H => Y.use.Win H ∨ Y.Alias H) fun H x => ?_).trans (by linarith),
    (Law.P_mono _ (B := fun H => (Y.use.Win H ∨ Y.Alias H) ∨ Y.Loose H) fun H x => ?_).trans (by linarith)⟩ <;>
  simp only [use] <;> grind
end LedgerGame
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers BranchLedgers.Par
variable {S : Sys} (F : Fmt S) {is : F.Is} (P : Par S.Hash)
/-- A block. more is the verdict of all other tests: the seals, the other ledger tests, caps, coinbase, header. -/
structure Blk where
  forms : List P.Form
  mints : List (S.Hash × P.Hn × ℕ)
  ents : List (Ent F)
  more : Bool
variable {F P}
def Blk.shown (b : Blk F P) : List (S.Occ × S.Body) := b.ents.flatMap (·.shown)
namespace Reads
variable (Z : Reads (F.heads is) P)
/-- The content that V builds for group g of the statement x. -/
def Derives (x : P.Stmt) (g : ℕ) (r : S.Rec) (a : Option S.Rec) : Prop :=
  Z.stm r.hd = x ∧ Z.typed r.id x.f.sd.br x.f.l ∧ S.leaf r.id ∧ Z.no r.hd (grp r) = g ∧
    (g < x.f.sd.R → ∃ a' ∈ a, Z.appr a'.id ∧ Z.msg a'.hd = P.tid x.f.sd)
/-- The validator's tests of groups and trees. All trees are accepted on the table of G; each group is a full item, or has a head item and is the content
of a live slot on a live path. No body or head is tested. -/
def Covers {Gb : Type} (tb : Table S.Qry S.Ans Gb) (b : Blk F P) (xs : List P.Stmt) : Prop :=
  b.more = true ∧ (∀ z ∈ b.shown, AccT tb z.1) ∧ ∀ x ∈ xs, ∀ g < groups x.f.sd.n,
    (∃ z a, .full z a ∈ b.ents ∧ Z.Derives x g z.1.rc (a.map (·.1.rc))) ∨
    ∃ r η a, .head r η ∈ b.ents ∧ Z.Derives x g r a ∧ ∃ o p c, Placed b.shown o p ∧ ¬ S.leaf o.rc.id ∧ o.content c = some (r :: a.toList)
def Ties (r : S.Rec) (η : F.Head) : Prop := Tie (Z.stm r.hd).f (Z.no r.hd (grp r)) (Z.port η.2.1.2.1)
/-- The tests that a seal proves of an item. -/
def Passes : Ent F → Prop
  | .full z a => S.Check z.1.rc z.2 ∧ Z.Ties z.1.rc (F.hd z.1.rc.id z.2.y z.2.rt) ∧ ∀ a' ∈ a, S.Check a'.1.rc a'.2 ∧ Z.pc z.2.y = Z.pc a'.2.y
  | .head r η => F.Opens r.id (grp r) η (r.st 0).d ∧ Z.Ties r η
  | .top z => S.Check z.1.rc z.2
end Reads
variable (F P) in
/-- What the game outputs: moves (a block, or undo), the devices' log, what the adversary names, the honest words, openings
held, and a flag that no test of the validator reads. -/
structure Out where
  moves : List (Option (Blk F P))
  lg : Log P
  (named claims : List P.Opening)
  files : List P.File
  job : Job P
  Hon : P.Yt → Prop
  held : List (S.Rec × S.Body)
  stopped : Prop
def Out.sealed (o : Out F P) : List (Blk F P) := o.moves.reduceOption.filter (·.more)
/-- The moves of the validator: each block is tested by Covers on the table. -/
noncomputable def Reads.ops (Z : Reads (F.heads is) P) {Gb : Type} (tb : Table S.Qry S.Ans Gb) (o : Out F P) : List (Op P) :=
  o.moves.map fun m => m.elim .undo fun b => .apply b.forms b.mints fun xs => decide (Z.Covers tb b xs)
variable (is P) in
/-- Any program with this output. It may program approvals only, and holds an opening for each first query programmed. -/
structure Game extends Reads (F.heads is) P where
  Gb : Type
  [finGb : Fintype Gb]
  fl : S.Ask → Law (Gb × S.Ans)
  p : Prog S.Qry (Option S.Chal) S.Ans Gb (Out F P)
  Q : ℕ
  δ : P.Sched
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  asks : p.Asks (fun q => ∀ id i x d cl, q.1 = .step id i x d cl → ¬ appr id → q.2 = none) Q
  prog : ∀ H, Programs ((p.tree fl fun _ => none).1.qlog H)
  sim : ∀ H, let o := ((p.tree fl fun _ => none).2 H).2
    (∀ (r : S.Rec) ρ a, appr r.id → ((r.q 0, some ρ), a) ∈ (p.tree fl fun _ => none).1.qlog H → ∃ z ∈ o.held, key z.1 = key r) ∧
    (∀ z ∈ o.lg, z.2.Ok) ∧ ∀ z ∈ o.held, (F.fit z.1.id (grp z.1) (z.2.τ 0) ∧ (z.1.st 0).d = S.D z.1.id 0 (z.2.τ 0)) ∧
      ∃ Y k r, o.Hon Y ∧ pc z.2.y = P.Lk k Y ∧ (Y, r) ∈ o.lg ∧ P.tid r.sd = msg z.1.hd
attribute [instance] Game.finGb
namespace Game
variable (Γ : Game is P)
noncomputable def run : Run S where
  Gb := Γ.Gb
  Out := Out F P
  fl := Γ.fl
  p := Γ.p
  Q := Γ.Q
  asks := Γ.asks.mono fun _ _ => trivial
  prog := Γ.prog
  shown o := o.sealed.flatMap (·.shown)
  Rd _ o := ∀ b ∈ o.sealed, ∀ e ∈ b.ents, Γ.Passes e
noncomputable abbrev M : Main S := Γ.run.main
noncomputable def out (H : Γ.M.Run) : Out F P := Γ.run.out H
noncomputable def ops (H : Γ.M.Run) : List (Op P) := Γ.toReads.ops (Γ.run.tab H) (Γ.out H)
/-- The chain that the pruned validator holds at the end. -/
noncomputable abbrev chain (H : Γ.M.Run) := trail Γ.δ (Γ.ops H)
/-- A block passed its seals, and the reader's output fails a test of one of its items. -/
def Misread (H : Γ.M.Run) : Prop := ∃ b ∈ (Γ.out H).sealed, ∃ e ∈ b.ents, ¬ Γ.Passes e
theorem misread {H} (h : ¬ Γ.M.Read H) : Γ.Misread H := by
  by_contra c
  have a : ∀ b ∈ (Γ.out H).sealed, ∀ e ∈ b.ents, Γ.Passes e := fun b hb e he => not_not.mp fun n => c ⟨b, hb, e, he, n⟩
  refine h ⟨fun z hz => ?_, a⟩
  obtain ⟨b, hb, hz⟩ := List.mem_flatMap.mp (List.mem_filter.mp hz).1
  obtain ⟨e, he, m⟩ := List.mem_flatMap.mp hz
  have := a b hb e he
  rcases e with ⟨y, x⟩ | _ | y
  · rcases List.mem_cons.mp m with rfl | m
    exacts [this.1, (this.2.2 z (Option.mem_toList.mp m)).1]
  · cases m
  · exact List.mem_singleton.mp m ▸ this
/-- η was read from a seal: as a head item of r, or off the body of a full item. -/
def Seen (H : Γ.M.Run) (r : S.Rec) (η : F.Head) : Prop := ∃ b ∈ (Γ.out H).sealed, .head r η ∈ b.ents ∨
  ∃ z a, .full z a ∈ b.ents ∧ z.1.rc = r ∧ η = F.hd r.id z.2.y z.2.rt
def At (H : Γ.M.Run) (x : P.Mined) (g : ℕ) (u : (S.Rec × F.Head) × S.Rec) : Prop :=
  Γ.toReads.Group Γ.M H (Γ.out H).held (Γ.chain H).2.1 (x, fun _ => Γ.port u.1.2.2.1.2.1) g u.1.1 u.1.2 u.2 ∧ Γ.Seen H u.1.1 u.1.2
noncomputable def pick (H : Γ.M.Run) (x : P.Mined) (g : ℕ) : (S.Rec × F.Head) × S.Rec :=
  if h : ∃ u, Γ.At H x g u then h.choose else (Γ.d0, Γ.d0.1)
theorem found {H} (rd : Γ.M.Read H) {z} (hz : z ∈ (Γ.chain H).2.1) {g} (hg : g < groups z.1.f.sd.n) : ∃ u, Γ.At H z.1 g u := by
  obtain ⟨_, _, _, xs, m, ev, hx⟩ := trail_ev _ _ z hz
  obtain ⟨_ | b, hb, e⟩ := List.mem_map.mp m <;> cases e
  obtain ⟨mo, ac, cv⟩ := of_decide_eq_true ev
  have sb : b ∈ (Γ.out H).sealed := List.mem_filter.mpr ⟨List.reduceOption_mem_iff.mpr hb, mo⟩
  have tp : b.shown ⊆ Γ.M.tops H := fun y hy => List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b, sb, hy⟩, decide_eq_true (ac y hy)⟩
  have ef : z.2.f = {z.1.f with parts := []} := congrArg (·.f) ((trail_ok _ _).2 z hz)
  have key : ∀ r η a, Γ.Derives z.2 g r a → (∃ o p, Placed (Γ.M.tops H) o p ∧ o.rc = r) → F.Opens r.id (grp r) η (r.st 0).d →
      Γ.Ties r η → Γ.Seen H r η → (∀ a' ∈ a, Paired Γ.M P Γ.pc H r a' ∧ ∃ o p, Placed (Γ.M.tops H) o p ∧ o.rc = a') → ∃ u, Γ.At H z.1 g u := by
    rintro _ η a ⟨d1, d2, d3, d4, d5⟩ ⟨o, p, pl, rfl⟩ op ti sn pr
    rw [Reads.Ties, d1, d4, ef] at ti
    rw [ef] at d2 d5
    refine ⟨((o.rc, η), a.getD o.rc), ⟨d1 ▸ hz, d2, d4, ⟨d3, Γ.run.fresh pl (Γ.asks.mono fun q h i x d cl e =>
      h _ i x d cl e (Γ.apart _ _ _ d2)), ⟨o, p, pl, rfl⟩, fun x hx => Option.some.inj hx ▸ op⟩, rfl,
      ⟨ti.n0, ti.n1, ti.a, ti.a', ti.z1⟩, fun lt => ?_⟩, sn⟩
    obtain ⟨a', rfl, ty, ms⟩ := d5 lt
    obtain ⟨pa, o', p', pl', rfl⟩ := pr a' rfl
    obtain ⟨_ | ρ, x⟩ := (Γ.M.accepted H o' p' pl').1.2 0 (Nat.zero_le _)
    exacts [⟨ty, ms, pa, .inl ⟨_, x⟩⟩, ⟨ty, ms, pa, .inr ((Γ.sim H).1 _ _ _ ty x)⟩]
  rcases cv _ hx g (ef ▸ hg) with ⟨y, a, me, d⟩ | ⟨r, η, a, me, d, o, p, c, pl, nl, hc⟩
  · obtain ⟨c1, c2, c3⟩ := rd.2 b sb _ me
    have sh : ∀ x ∈ y :: a.toList, x ∈ Γ.M.tops H := fun x hx => tp (List.mem_flatMap.mpr ⟨_, me, hx⟩)
    refine key _ _ _ d ⟨_, _, .top (sh y (by simp)), rfl⟩ (F.honest_head is c1) c2 ⟨b, sb, .inr ⟨y, a, me, rfl, rfl⟩⟩ fun a' ha => ?_
    obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨.inr ⟨y, sh y (by simp), x, sh x (by simp), rfl, rfl, (c3 x rfl).2⟩, _, _, .top (sh x (by simp)), rfl⟩
  · replace pl := placed_mono tp pl
    refine key _ _ _ d ((pl.child (j := 0) hc rfl).imp fun _ x => ⟨_, x⟩) (rd.2 b sb _ me).1 (rd.2 b sb _ me).2 ⟨b, sb, .inl me⟩ ?_
    rintro a' rfl
    exact ⟨.inl ⟨o, p, c, pl, nl, hc⟩, (pl.child (j := 1) hc rfl).imp fun _ x => ⟨_, x⟩⟩
noncomputable def view (H : Γ.M.Run) : View P := ⟨(Γ.chain H).1.len, (Γ.chain H).2.1.map fun z =>
  (z.1, fun g => Γ.port (Γ.pick H z.1 g).1.2.2.1.2.1), (Γ.chain H).2.2, (Γ.out H).lg, (Γ.out H).claims ++ (Γ.out H).named, (Γ.out H).files⟩
/-- The ledger game. Acc is Tr and the formats of forms, requests, named openings and files; there is no alias, as queries
hold statements written out. -/
noncomputable def ledgerGame : LedgerGame (F.heads is) Γ.M P where
  toReads := Γ.toReads
  Acc H := Tr (Γ.view H).ch ∧ (Γ.view H).Rng Γ.G
  Alias _ := False
  view := Γ.view
  claims H := (Γ.out H).claims
  claims_named _ := List.subset_append_left _ _
  δ := Γ.δ
  ops := Γ.ops
  pruned _ _ := ⟨rfl, List.map_map, rfl⟩
  tr _ h := h.1
  approved H := (Γ.sim H).2.1
  ranged _ h := h.2
  rc H i := (Γ.pick H i.1.1 i.2).1
  ap H i := (Γ.pick H i.1.1 i.2).2
  held H := (Γ.out H).held
  held_ok H z hz := ((Γ.sim H).2.2 z hz).1
  read H _ op _ x hx g hg := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have e := Γ.found op.2 hz hg
    have a : Γ.At H z.1 g (Γ.pick H z.1 g) := by rw [pick, dif_pos e]; exact e.choose_spec
    exact ⟨a.1.stm, a.1.typed, a.1.no, a.1.cover, rfl, a.1.tie, a.1.appr⟩
  Hon H := (Γ.out H).Hon
  simd H z hz _ := ((Γ.sim H).2.2 z hz).2
end Game
end
section
open Finset TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys BranchLedgers BranchLedgers.Par Prog
variable {S : Sys} {F : Fmt S} (is : F.Is) (P : Par S.Hash)
/-- Any program against G on calls. V7 is V's test of a tree. -/
structure Bare extends Reads (F.heads is) P where
  X : Calls S
  V7 : X.Tab → S.Occ → Prop
  acc : ∀ tr o, V7 tr o → X.AccW tr o
  p : Wp X.W X.A (Out F P)
  (Q Fd : ℕ)
  δ : P.Sched
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  costs : p.Costs (fun w => (X.flds w).length) Q Fd
namespace Bare
variable {is P} (Y : Bare is P)
/-- Covers, with V7 on the real table. -/
def Covers (tr : Y.X.Tab) (b : Blk F P) (xs : List P.Stmt) : Prop :=
  b.more = true ∧ (∀ z ∈ b.shown, Y.V7 tr z.1) ∧ ∀ x ∈ xs, ∀ g < groups x.f.sd.n,
    (∃ z a, .full z a ∈ b.ents ∧ Y.Derives x g z.1.rc (a.map (·.1.rc))) ∨
    ∃ r η a, .head r η ∈ b.ents ∧ Y.Derives x g r a ∧ ∃ o p c, Placed b.shown o p ∧ ¬ S.leaf o.rc.id ∧ o.content c = some (r :: a.toList)
noncomputable def moves (tr : Y.X.Tab) (o : Out F P) : List (Op P) :=
  o.moves.map fun m => m.elim .undo fun b => .apply b.forms b.mints fun xs => decide (Y.Covers tr b xs)
def Bad (ops : List (Op P)) (o : Out F P) : Prop :=
  let c := trail Y.δ ops
  let V : View P := ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => Y.port Y.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
  (Tr V.ch ∧ V.Rng Y.G) ∧ (V.Sup o.claims ∨ V.Dbl ∨ V.Dev)
/-- Sup, Dbl or Dev on the chain that V accepts from the real table; the log keeps requests that pass Approve's tests. -/
def Broken (tr : Y.X.Tab) (o : Out F P) : Prop := Y.Bad (Y.moves tr o) {o with lg := o.lg.filter (·.2.Ok)}
noncomputable def vet (tr : Y.X.Tab) (o : Out F P) : Out F P :=
  {o with moves := o.moves.map (Option.map fun b => {b with more := b.more && decide (∀ z ∈ b.shown, Y.V7 tr z.1)}),
          lg := o.lg.filter (·.2.Ok), held := []}
noncomputable def game : Game is P where
  toReads := Y.toReads
  Gb := Unit
  fl := Calls.fl S
  p := Y.X.lift Y.vet Y.p (fun _ => none) fun _ => none
  Q := Y.Q
  δ := Y.δ
  d0 := Y.d0
  apart := Y.apart
  asks := (Calls.lift_asks _ _ _ _ _ _ _ Y.costs le_rfl).mono fun _ h _ _ _ _ _ _ _ => h
  prog := never_programs _ (Calls.lift_asks _ _ _ _ _ _ _ Y.costs le_rfl)
  sim H := by
    obtain ⟨tr, o, e⟩ := Calls.lift_out _ _ _ _ _ _ _ (runs _ _ _ H)
    rw [e]
    exact ⟨fun _ _ _ _ m => (nomatch ((Prog.good _ _ _ H).2 _ _ (Calls.lift_asks _ _ _ _ _ _ _ Y.costs le_rfl)).2 _ m),
      fun _ m => of_decide_eq_true (List.mem_filter.mp m).2, nofun⟩
/-- The real run against the game on blocks. -/
theorem real : Y.p.val Y.X.μ (fun tr o => ind (Y.Broken tr o)) (fun _ => none) ≤
    Y.game.M.law.P (fun H => Y.game.ledgerGame.Acc H ∧ Y.game.ledgerGame.Three H) + Y.Q * ((Y.Fd + Y.Q : ℕ) / Fintype.card S.Link) := by
  refine (Calls.lifted Y.vet (kk := fun tm o => ind (Y.Bad (Y.ops tm o) o)) (fun _ _ => ind_le_one _) (fun _ _ => ind_nonneg _)
    (fun tr tm o ag => ind_mono fun b => ?_) _ Y.p _ _ [] _ _ Calls.start Y.costs (by simp)).trans
    (add_le_add ((val_tree _ _ _ _ _).ge.trans (Law.P_mono Y.game.M.law fun H (b : Y.Bad (Y.game.ops H) (Y.game.out H)) => ?_)) le_rfl)
  · have : Y.ops tm (Y.vet tr o) = Y.moves tr o := by
      refine List.map_map.trans (List.map_congr_left ?_)
      rintro (_ | b) -
      · rfl
      refine congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr ⟨fun ⟨mo, _, c⟩ => ?_, fun ⟨mo, v, c⟩ => ?_⟩)
      · exact ⟨(Bool.and_eq_true_iff.mp mo).1, of_decide_eq_true (Bool.and_eq_true_iff.mp mo).2, c⟩
      · exact ⟨Bool.and_eq_true_iff.mpr ⟨mo, decide_eq_true v⟩, fun z hz => (Y.acc _ _ (v z hz)).imp fun _ =>
          And.imp_left fun x e he => ag _ _ (x e he), c⟩
    rw [this]; exact b
  obtain ⟨⟨a, r⟩, t⟩ := b
  have c : ∀ {p : List P.Mined → Prop}, p (View.ch ⟨0, (Y.game.chain H).2.1.map fun z => (z.1, fun _ => Y.port Y.d0.2.2.1.2.1),
    [], [], [], []⟩) → p (Y.game.view H).ch := fun h => by simp only [View.ch, Game.view, List.map_map] at h ⊢; exact h
  refine ⟨⟨c a, c (p := fun c => ∀ x ∈ c, Y.G.tx x.f.sd x.f.parts) r.forms, r.log, r.named, r.files⟩, ?_⟩
  simp only [LedgerGame.Three, Game.ledgerGame, View.Sup, View.Dbl, View.Dev, View.ch, Game.view, List.map_map] at t ⊢
  exact t
end Bare
end
section
open TapeTheorems TapeTheorems.CompiledLine BranchLedgers
/-- Any program against the specified calls, tested by V7. -/
structure Told {S : Sys} {F : Fmt S} (is : F.Is) (P : Par S.Hash) (U : Spec S) extends Reads (F.heads is) P where
  p : Wp U.W U.A (Out F P)
  (Q Fd : ℕ)
  δ : P.Sched
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  costs : p.Costs (fun w => (U.flds w).length) Q Fd
noncomputable def Told.bare {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {G : Spec S} (X : Told is P G) : Bare is P :=
  {X with X := G.calls, V7 := G.V7, acc := fun _ _ => Spec.V7.acc}
end
section
open Finset TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys BranchLedgers BranchLedgers.Par Prog
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- The validator's tests of groups and trees with any test t of trees (Reads.Covers, Bare.Covers less the bit more). -/
def Reads.Cov (Z : Reads (F.heads is) P) (t : S.Occ → Prop) (l : List (Ent F)) (xs : List P.Stmt) : Prop :=
  (∀ z ∈ l.flatMap (·.shown), t z.1) ∧ ∀ x ∈ xs, ∀ g < groups x.f.sd.n,
    (∃ z a, .full z a ∈ l ∧ Z.Derives x g z.1.rc (a.map (·.1.rc))) ∨
    ∃ r η a, .head r η ∈ l ∧ Z.Derives x g r a ∧ ∃ o p c, Placed (l.flatMap (·.shown)) o p ∧ ¬ S.leaf o.rc.id ∧ o.content c = some (r :: a.toList)
/-- They read no body and no head. -/
theorem Reads.Cov.bare {Z : Reads (F.heads is) P} {t l l' xs} (e : l.map Ent.bare = l'.map Ent.bare) (h : Z.Cov t l xs) : Z.Cov t l' xs := by
  have k : ∀ {l l' : List (Ent F)}, l.map Ent.bare = l'.map Ent.bare → ∀ y ∈ l, ∃ y' ∈ l', y'.bare = y.bare := fun e y m =>
    List.mem_map.mp (e ▸ List.mem_map_of_mem m)
  have s : ∀ {l l' : List (Ent F)}, l.map Ent.bare = l'.map Ent.bare → ∀ z ∈ l.flatMap (·.shown), ∃ b, (z.1, b) ∈ l'.flatMap (·.shown) :=
    fun e z m => by
    obtain ⟨y, m, u⟩ := List.mem_flatMap.mp m
    obtain ⟨y', m', x⟩ := k e y m
    have : y'.shown.map (·.1) = y.shown.map (·.1) := by
      rcases y with ⟨_, _ | _⟩ | _ | _ <;> rcases y' with ⟨_, _ | _⟩ | _ | _ <;> simp_all [Ent.bare, Ent.shown]
    obtain ⟨z', v, w⟩ := List.mem_map.mp (this.symm ▸ List.mem_map_of_mem u : z.1 ∈ y'.shown.map (·.1))
    exact ⟨z'.2, List.mem_flatMap.mpr ⟨y', m', w ▸ v⟩⟩
  refine ⟨fun z m => (s e.symm z m).elim fun b x => h.1 (z.1, b) x, fun x m g lt => (h.2 x m g lt).imp ?_ ?_⟩
  · rintro ⟨z, a, u, d⟩
    obtain ⟨⟨z', a'⟩ | _ | _, u', w⟩ := k e _ u <;> simp only [Ent.bare, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at w
    exact ⟨z', a', u', by rwa [w.1, show a'.map (·.1.rc) = (a'.map (·.1)).map (·.rc) by cases a' <;> rfl, w.2, Option.map_map]⟩
  · rintro ⟨r, η, a, u, d, o, p, c, pl, v⟩
    obtain ⟨_ | ⟨r', η'⟩ | _, u', w⟩ := k e _ u <;> simp only [Ent.bare, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at w
    exact ⟨r, η', a, w ▸ u', d, o, (placed_bare (s e) pl).imp fun _ x => ⟨c, x, v⟩⟩

/-- A verifier π of seals on the calls V. has o y: the run accepts and its list holds y. rd reads the oracles. -/
structure Seals (Z : Reads (F.heads is) P) (A : Type) [Fintype A] (ε : ℝ) where
  (Pos Col Str O : Type)
  [iC : Inhabited Col]
  V : Wires A Pos Col Str
  π : PolyMultLevels.Iop Pos Col O
  fmt : π.Format Str A
  has : O → Shown S → Prop
  rd : O → List (Pos → Col) → Shown S → Data F
  safe : Safe V.ν ε (fun o => ∀ y, has o.1 y → Z.Passes (y.fill (rd o.1 o.2 y))) π fmt []
attribute [instance] Seals.iC
namespace Seals
variable {Z : Reads (F.heads is) P} {A : Type} [Fintype A] {ε : ℝ} (Λ : Seals Z A ε) (ts : Λ.V.Tab)
/-- V9: the table of G' holds an accepted seal whose list holds y. -/
def V9 (y : Shown S) : Prop := ∃ z : Λ.O × List Λ.V.Lab, Λ.V.Holds Λ.π Λ.fmt ts z.1 z.2 ∧ Λ.has z.1 y
/-- The reader: one such seal, and rd on the oracles under its roots. It tests nothing. -/
noncomputable def read (e : Ent F) : Ent F :=
  if h : Λ.V9 ts e.bare then e.bare.fill (Λ.rd h.choose.1 (h.choose.2.map (Λ.V.desc ts)) e.bare) else e
noncomputable def v9 (g : Ent F → Ent F) (o : Out F P) : Out F P := {o with moves := o.moves.map (Option.map fun b =>
  {b with more := b.more && decide (∀ e ∈ b.ents, Λ.V9 ts e.bare), ents := b.ents.map g})}
/-- All items of sealed blocks are outputs of the reader. -/
def Done (o : Out F P) : Prop := ∀ b ∈ o.sealed, ∀ e ∈ b.ents, ∃ e', Λ.V9 ts e'.bare ∧ e = Λ.read ts e'
theorem read_bare (e : Ent F) : (Λ.read ts e).bare = e.bare := by unfold read; split_ifs; exacts [bare_fill _ _, rfl]
/-- So after V9 and the reader, whatever else is tested. -/
theorem done (o o' : Out F P) (t : Blk F P → Bool)
    (e : o'.moves = (Λ.v9 ts (Λ.read ts) o).moves.map (Option.map fun b => {b with more := b.more && t b})) : Λ.Done ts o' := by
  intro b hb y hy
  obtain ⟨m, mo⟩ := List.mem_filter.mp hb
  obtain ⟨_ | b1, m1, x⟩ := List.mem_map.mp (e ▸ List.reduceOption_mem_iff.mp m) <;> cases x
  obtain ⟨_ | b0, -, x⟩ := List.mem_map.mp m1 <;> cases x
  obtain ⟨y0, m, rfl⟩ := List.mem_map.mp hy
  exact ⟨y0, of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mo).1).2 y0 m, rfl⟩
end Seals
/-- **κ in any game**, programmed or not: T bounds the calls to G and G' together. -/
theorem Game.kappa (Γ : Game is P) {A : Type} [Fintype A] {ε m : ℝ} (Λ : Seals Γ.toReads A ε) (e0 : 0 ≤ ε) (m0 : 0 ≤ m) {T : ℕ}
    (lazy : Λ.V.Lazy Λ.Done Γ.p (fun _ => none) T) :
    Γ.M.law.P Γ.Misread + m * Γ.M.law.E (fun H => Γ.M.t.nq H) ≤ T * max m ε + 2 * (T + 1) ^ 2 / Fintype.card Λ.V.Lab :=
  Wires.Lazy.bound S.oracle Γ.fl (K := fun o : Out F P => ∃ b ∈ o.sealed, ∃ e ∈ b.ents, ¬ Γ.Passes e) e0 m0 Λ.safe (lazy.imp fun ts o d ⟨b, hb, e, he, n⟩ => by
    obtain ⟨e', v, rfl⟩ := d b hb e he
    rw [Seals.read, dif_pos v] at n
    exact ⟨_, _, v.choose_spec.1, fun g => n (g _ v.choose_spec.2)⟩) fun _ => none

namespace Bare
variable (Y : Bare is P) {ε : ℝ} (Λ : Seals Y.toReads Y.X.A ε) (em : Λ.V.W → Y.X.W)
/-- The same program, followed by V9 and the reader. -/
noncomputable def reading : Bare is P :=
  {Y with p := Y.p.track (fun tr => Λ.v9 (tr ∘ em) (Λ.read (tr ∘ em))) fun _ => none, costs := Wp.costs_track _ _ _ _ _ Y.costs}
theorem broken_read (tr ts o) : Y.Broken tr (Λ.v9 ts (Λ.read ts) o) = Y.Broken tr (Λ.v9 ts id o) := by
  have : Y.moves tr (Λ.v9 ts (Λ.read ts) o) = Y.moves tr (Λ.v9 ts id o) := by
    refine List.map_map.trans ((List.map_congr_left ?_).trans List.map_map.symm)
    rintro (_ | b) -
    · rfl
    have e : (b.ents.map (Λ.read ts)).map Ent.bare = (b.ents.map id).map Ent.bare := by simp [Λ.read_bare]
    exact congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr (and_congr_right' ⟨Reads.Cov.bare e, Reads.Cov.bare e.symm⟩))
  unfold Broken; rw [this]; rfl
theorem lazy (h : Y.X.Beside Λ.V em) : Λ.V.Lazy Λ.Done (Y.reading Λ em).game.p (fun _ => none) Y.Q :=
  h.lazy (fun _ _ => Λ.done _ _ _ _ rfl) Y.p _ _ _ _ Y.costs
end Bare
end
section
open Finset Module TapeTheorems TapeTheorems.CompiledLine BranchLedgers Seal BlockRowFolds
open scoped NNReal
variable {B K K' St J Pos Col : Type} [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K] [Inhabited Col]
variable [Algebra F2 K] [Field K'] [Fintype K'] [Algebra F2 K'] [Fintype St] [Fintype J]
  {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
variable (B K K' St J Pos Col) in
/-- Lists x that fit: an entry, a verifier built to its sizes, a plan, places. eq says, with binding to key y, list by list, that inputs that meet the rows give data
that pass; it can be derived from types. -/
structure Lists (Z : Reads (F.heads is) P) where
  Sh : Type
  E : Sh → Seal.Ent
  hE : ∀ x, E x ∈ ents
  Y : Sh → Type
  [fY : ∀ x, Fintype (Y x)]
  Sg : ∀ x, (ℕ → ℝ≥0) → Stage K (Y x) × IStage Pos Col K (Y x)
  built : ∀ x, Seal.Built B (E x).top (E x).ins (Y x) (Sg x)
  l : Sh → ℕ
  T : ∀ x, Plan K K' St (l x)
  hD : ∀ x, (T x).D ≤ 32
  bd : Sh → List ℕ
  hb : ∀ x c, ((T x).prog c).ds.flatMap (Depth.bits ((T x).prog c).us 5 ((T x).prog c).n) = bd x
  loc : ∀ x, Cube (l x) × St → Option (Y x × J)
  e : Basis J F2 K
  es : J → K
  dual : ∀ j j', Algebra.trace F2 K (es j * e j') = if j' = j then 1 else 0
  cards : Fintype.card B = 2 ^ 32 ∧ Fintype.card K = 2 ^ 128
  has : Sh → Shown S → Prop
  dec : ∀ x, (Cube (l x) → St → F2) → Shown S → Data F
  eq : ∀ x w y, (T x).Rows w → has x y → Z.Passes (y.fill (dec x w y))
attribute [instance] Lists.fY
namespace Lists
variable {Z : Reads (F.heads is) P} (Λ : Lists B K K' St J Pos Col Z)
abbrev O := Σ x, Prop × ((Pos → Col) → (Λ.Y x → K) → Prop)
noncomputable def on (ε : ℕ → ℝ≥0) (x : Λ.Sh) : PolyMultLevels.Iop Pos Col Λ.O :=
  ((Λ.Sg x ε).2 0 (.lift ((Λ.T x).front 7 Λ.es (Λ.loc x)))).bind fun o => .done ⟨x, o⟩
/-- The verifier: the list, the root of level 0, steps 0 to 5. -/
noncomputable def ver : PolyMultLevels.Iop Pos Col Λ.O := .send Λ.Sh (Λ.on 0)
def bits (x : Λ.Sh) : List ℕ := (Λ.E x).lv0.gf :: ((Λ.T x).bits 5 7 (Λ.bd x) ++ Seal.bits (Λ.E x).top (Λ.E x).ins)
/-- The reader takes THE words that the first oracle names, then table, then bodies. -/
noncomputable def seals {A Str : Type} [Fintype A] (V : Wires A Pos Col Str) (fmt : Λ.ver.Format Str A)
    (grinds : ∀ x, Grinds V.ν _ (fmt.2 x) (Λ.bits x)) : Seals Z A (1 / 2 ^ 133) where
  Pos := Pos
  Col := Col
  Str := Str
  O := Λ.O
  V := V
  π := Λ.ver
  fmt := fmt
  has o y := o.2.1 ∧ Λ.has o.1 y
  rd o Us := Λ.dec o.1 (Plan.table Λ.e (Λ.loc o.1) (if h : ∃ φ, o.2.2 (Us.headD default) φ then h.choose else 0))
  safe x := by
    obtain ⟨ε, t, i, g⟩ := (Λ.built x).lst Λ.cards.1 Λ.cards.2 (Λ.hE x) Λ.es (Λ.T x) (Λ.hD x) (Λ.hb x) (Λ.loc x)
    refine Like.safe (G := fun o : Λ.O => ∀ U φ φ', o.2.2 U φ → o.2.2 U φ' → φ = φ')
      (good := fun o => ∃ U, [U] <+: o.2 ∧ (o.1.2.1 → ∃ φ, o.1.2.2 U φ ∧ (Λ.T o.1.1).Rows (Plan.table Λ.e (Λ.loc o.1.1) φ))) ?_
      (p := Λ.on ε x) ((built_like (Λ.built x) _ _ _ _ _ (.refl _)).bind fun _ => .refl _) _ _ _ (g.map _) (grinds x)
      (IAll.bind (fun _ => id) _ (built_one (Λ.built x) Λ.cards.1 (ents_hold _ (Λ.hE x)).last _ _ _))
      (PolyMultLevels.iop_compose (i.rbr [] _ _ (fun _ => PolyMultLevels.iop_lift _ _) _ ((Λ.T x).tower_rbr Λ.e (Λ.loc x) (dim7 Λ.cards.2) Λ.dual t)))
    rintro ⟨o, _⟩ u ⟨U, ⟨_, rfl⟩, k⟩ y ⟨a, b⟩
    obtain ⟨φ, c, d⟩ := k a
    have e : ∃ φ, o.2.2 U φ := ⟨φ, c⟩
    exact Λ.eq _ _ _ (((u U _ _ c e.choose_spec).trans (dif_pos e).symm : φ = if h : ∃ φ, o.2.2 U φ then h.choose else 0) ▸ d) b
end Lists
end
section
open Finset Module TapeTheorems TapeTheorems.CompiledLine BranchLedgers Seal BlockRowFolds PolyMultLevels
open scoped NNReal
variable {K : Type} [Field K] [Fintype K] [Algebra F2 K]
variable {B K' Yy J Pos Col : Type} [Field B] [Fintype B] [Algebra B K] [Inhabited Col] [Field K'] [Fintype K'] [Algebra F2 K']
  [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
variable (B K K' Yy J Pos Col) in
/-- The seal of a branch: programs by type, orders, the permutation and its stages, a verifier built to each entry, field maps. key y is what step 0
hashes of item y; kind τ y, that V may give y type τ. eq says, one way, for one record, that inputs that meet the rows give data
that pass. Binding is built in: programs read key y and step 1's coins only. -/
structure Types (Z : Reads (F.heads is) P) where
  (Ty It Ex : Type)
  [iI : Inhabited It]
  pr : Ty → Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It
  ord : ∀ x, GroupPlan.Ord pr x
  p : Kp Yy
  ι : K ≃+* K'
  em : Stages K' p
  sb : Fin 5 × Yy ↪ Fin 200 × Fin 8
  jb : Fin 16 × Fin 8 ↪ J
  e : Basis J F2 K
  es : J → K
  dual : ∀ j j', Algebra.trace F2 K (es j * e j') = if j' = j then 1 else 0
  cards : Fintype.card B = 2 ^ 32 ∧ Fintype.card K = 2 ^ 128
  Y : {E // E ∈ ents} → Type
  [fY : ∀ E, Fintype (Y E)]
  Sg : ∀ E, (ℕ → ℝ≥0) → BlockRowFolds.Stage K (Y E) × IStage Pos Col K (Y E)
  built : ∀ E, Seal.Built B E.1.top E.1.ins (Y E) (Sg E)
  κ : ∀ E, Fin E.1.lv0.w × Fin E.1.lv0.k ↪ Y E
  key : Shown S → It
  kind : Ty → Shown S → Prop
  dec : ∀ τ, It → (Fin (pr τ).C → Fin 5 × Yy → F2) → Data F
  eq : ∀ τ y v, kind τ y → (pr τ).row (key y) (fun m => up K (p.io (v m))) = 0 → Z.Passes (y.fill (dec τ (key y) v))
attribute [instance] Types.iI Types.fY
namespace Types
variable {Z : Reads (F.heads is) P} (Θ : Types K B K' Yy J Pos Col Z) (d0 : Data F)
/-- Lists that fit, with any further data (pay). -/
abbrev Sh := {x // GroupPlan.Fits Θ.pr x} × Θ.Ex
/-- The first entry that holds the sites. -/
noncomputable def ent (x : Θ.Sh) : {E // E ∈ ents} := ⟨_, List.mem_of_find?_eq_some (first_entry x.1.2.2).choose_spec.1⟩
def At (x : Θ.Sh) (y : Shown S) (z : Fin x.1.1.length × ℕ) : Prop :=
  z.2 < GroupPlan.cnt _ z.1 ∧ Θ.kind x.1.1[z.1].1 y ∧ GroupPlan.rc _ z.1 z.2 = Θ.key y
noncomputable def lists : Lists B K K' (Fin 5 × Yy) J Pos Col Z where
  Sh := Θ.Sh
  E x := Θ.ent x
  hE x := (Θ.ent x).2
  Y x := Θ.Y (Θ.ent x)
  Sg x := Θ.Sg (Θ.ent x)
  built x := Θ.built _
  l x := GroupPlan.lg (Θ.ent x).1.J
  T x := GroupPlan.plan x.1.2 _ (Θ.ord _) Θ.p Θ.ι Θ.em
  hD _ := le_rfl
  bd x := GroupPlan.bits (Θ.ord x.1.1) 5
  hb x c := GroupPlan.bits_eq x.1.2 _ c 5
  loc x := Ent.loc (ents_hold _ (Θ.ent x).2).shape ⟨Nat.ofBits, fun a b e => funext fun i => by
    rw [← Nat.testBit_ofBits_lt a _ i.2, e, Nat.testBit_ofBits_lt]⟩ Θ.sb Θ.jb (Θ.κ _)
  e := Θ.e
  es := Θ.es
  dual := Θ.dual
  cards := Θ.cards
  has x y := ∃ z, Θ.At x y z
  dec x w y := if h : ∃ z, Θ.At x y z then Θ.dec _ (Θ.key y) fun m => Θ.p.In 3 (w (GroupPlan.site _ (Θ.ord _) h.choose.1 h.choose.2 m)) else d0
  eq x w y r h := by
    rw [dif_pos h]
    exact Θ.eq _ _ _ h.choose_spec.2.1 (h.choose_spec.2.2 ▸ (GroupPlan.plan_rows _ _ _ _ _ _ _).1 r _ _ h.choose_spec.1)
end Types
end
section
open TapeTheorems TapeTheorems.CompiledLine BranchLedgers
variable {Bs Ks K' Yy J : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field K'] [Fintype K']
  [Algebra Seal.F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J]
section
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
variable (Bs Ks K' Yy J) in
/-- The seal on the oracle of the specified calls: types; step 0 as any one-to-one nested term of the list; its calls among those that the validator's tests
never make; any parsers; coins with their ground bits. Columns are lists of blocks Bk, messages lists of words Wd. -/
structure Closer (Z : Reads (F.heads is) P) (G : Spec S) (Bk : Type) extends Types Ks Bs K' Yy J ℕ (List Bk) Z where
  (Lb Wd : Type)
  d0 : Data F
  tm : toTypes.Sh → Tm3 Lb
  it : Function.Injective tm
  role : Sq Lb Wd Bk S.Link ↪ G.Lb
  fmt : (toTypes.lists d0).ver.Format (Option toTypes.Sh × List Wd) G.A
  grinds : ∀ x, Grinds G.μ _ (fmt.2 x) ((toTypes.lists d0).bits x)
namespace Closer
variable {Z : Reads (F.heads is) P} {G : Spec S} {Bk : Type} (Θ : Closer Bs Ks K' Yy J Z G Bk)
noncomputable def seals : Seals Z G.A (1 / 2 ^ 133) := (Θ.lists Θ.d0).seals
  (Sq.wires Θ.Wd Bk Θ.it G.μ G.lk fun k => ((G.unif fun x => ind (x = k)).trans (Law.P_uniform_eq k)).le) Θ.fmt Θ.grinds
def call (w : Θ.seals.V.W) : G.W := .other (Θ.role w)
theorem beside : G.calls.Beside Θ.seals.V Θ.call := ⟨fun _ _ e => Θ.role.injective (Wq.other.inj e), fun _ => rfl, nofun⟩
end Closer
end
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers BranchLedgers.Par Prog Prover
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} (is : F.Is) (P : Par S.Hash)
/-- U keys that are never revealed, with public words Ys. A holds all other parties, validator's inputs and readers; it presses
with requests that pass Approve's tests. Each press has a fresh uniform tape. -/
structure World extends Reads (F.heads is) P where
  (Gb U Ω0 Ω1 : Type)
  [finGb : Fintype Gb] [fin0 : Fintype Ω0] [fin1 : Fintype Ω1]
  fl : S.Ask → Law (Gb × S.Ans)
  Q : ℕ
  δ : P.Sched
  d0 : S.Rec × F.Head
  b0 : S.Body
  o0 : Out F P
  apart : ∀ id b l, typed id b l → ¬ appr id
  /-- the device: type, statement on the request's m, port on the key's word, format -/
  Pv : (U → P.Yt) → Crew S
  who : ∀ Ys, (Pv Ys).Req → U × P.Req
  ty : ∀ Ys j, appr ((Pv Ys).at j).id
  one : ∀ Ys j nv nv', S.pick ((Pv Ys).at j).id nv = S.pick ((Pv Ys).at j).id nv'
  req : ∀ Ys e, (who Ys e).2.Ok ∧ P.tid (who Ys e).2.sd = msg ((Pv Ys).x e) ∧ ∃ k, pc ((Pv Ys).y e) = P.Lk k (Ys (who Ys e).1)
  fit : ∀ Ys (e : (Pv Ys).Req) κ lv nv, F.fit ((Pv Ys).at e.1).id (some (S.pick ((Pv Ys).at e.1).id nv)) (.first ((Pv Ys).y e) ((Pv Ys).root e κ lv))
  /-- real keys z with Y = F z, the honest tapes, Z1; ideal words -/
  μ0 : Law Ω0
  zs : Ω0 → U → P.K
  coins : ∀ ω, (Pv (P.Fk ∘ zs ω)).Coins
  z1 : ∀ ω, (Pv _).Z1 (coins ω)
  μ1 : Law Ω1
  ys : Ω1 → U → P.Yt
  A : ∀ Ys, (Pv Ys).Adv Gb (Out F P)
  asks : ∀ Ys, (A Ys).Asks Q
attribute [instance] World.finGb World.fin0 World.fin1
namespace World
variable {is P} (X : World is P)
def opening (Ys) (z : (X.Pv Ys).Req × S.Root) : S.Rec × S.Body :=
  let τ : S.T := .first ((X.Pv Ys).y z.1) z.2
  (⟨((X.Pv Ys).at z.1.1).id, (X.Pv Ys).x z.1, fun _ => {X.d0.1.st 0 with d := S.D ((X.Pv Ys).at z.1.1).id 0 τ, cl := ((X.Pv Ys).at z.1.1).cl τ}, X.d0.1.nv⟩,
    {X.b0 with y := (X.Pv Ys).y z.1, rt := z.2})
/-- The game writes the log of presses, the honest words and the openings into the output. -/
noncomputable def fin (Ys) (x : Option (Out F P)) (hs : List ((X.Pv Ys).Req × S.Root)) : Out F P :=
  let o := x.getD X.o0
  {o with lg := hs.map (fun z => (Ys (X.who Ys z.1).1, (X.who Ys z.1).2)) ++ o.lg.filter (·.2.Ok), Hon := (· ∈ Set.range Ys),
          held := (hs.map (X.opening Ys)).filter fun z => F.fit z.1.id (grp z.1) (z.2.τ 0), stopped := x = none}
noncomputable def play (Ys) (impl : (X.Pv Ys).Impl X.Gb (Out F P)) := (X.A Ys).run (X.fin Ys) impl []
noncomputable def view (tb : Table S.Qry S.Ans X.Gb) (o : Out F P) : View P :=
  let c := trail X.δ (X.ops tb o)
  ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => X.port X.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
/-- Theft, as a test on table and output: the pruned validator's chain, Tr, formats, Thf. No reader is read. -/
def Stolen (tb : Table S.Qry S.Ans X.Gb) (o : Out F P) : Prop :=
  (Tr (X.view tb o).ch ∧ (X.view tb o).Rng X.G) ∧ (X.view tb o).Thf o.Hon
noncomputable def Pr (E : Table S.Qry S.Ans X.Gb → Out F P → Prop) (p : Pg S X.Gb (Out F P)) : ℝ :=
  val S.oracle X.fl (fun tb o => ind (E tb o)) p fun _ => none
def Test (tb : Table S.Qry S.Ans X.Gb) (o : Out F P) : Prop := X.Stolen tb o ∨ o.stopped
noncomputable def last : Pg S X.Gb (Out F P) := draw X.μ1 fun ω => X.play (X.ys ω) (X.Pv _).sim
theorem ends (H) : ∃ Ys, Ends (X.fin Ys) none [] ((X.last.tree X.fl fun _ => none).1.qlog H) ((X.last.tree X.fl fun _ => none).2 H).2 :=
  (runs X.fl X.last _ H).elim fun _ r => ⟨_, sim_ends _ _ _ _ _ _ r⟩
/-- The last game. -/
noncomputable def game : Game is P where
  toReads := X.toReads
  Gb := X.Gb
  fl := X.fl
  p := X.last
  Q := X.Q
  δ := X.δ
  d0 := X.d0
  apart := X.apart
  asks _ := sim_asks _ (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ e n => absurd ((Qry.step.inj e).1 ▸ X.ty _ _) n) _ _ _ (X.asks _)
  prog H := by obtain ⟨_, _, _, -, -, m⟩ := X.ends H; exact m.programs
  sim H := by
    obtain ⟨Ys, x, hs, e, -, m⟩ := X.ends H
    have g : ∀ z nv, grp (X.opening Ys z).1 = some (S.pick ((X.Pv Ys).at z.1.1).id nv) := fun z nv =>
      (if_pos ((X.Pv Ys).at z.1.1).leaf).trans (congrArg some (X.one _ _ _ _))
    rw [e]
    refine ⟨fun r ρ a _ h => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rcases m _ _ _ h with u | ⟨z, hz, ⟨κ, lv, t⟩, u⟩ | ⟨_, _, _, _, u, -⟩
      · cases u
      · have i : r.id = ((X.Pv Ys).at z.1.1).id := (Qry.step.inj u).1
        exact ⟨_, List.mem_filter.mpr ⟨List.mem_map_of_mem hz, decide_eq_true (by
          rw [g z r.nv]; exact (t ▸ X.fit Ys z.1 κ lv r.nv : F.fit _ _ (.first _ z.2)))⟩,
          Prod.ext u.symm ((g z r.nv).trans (by simp only [key, grp, i, if_pos ((X.Pv Ys).at z.1.1).leaf]))⟩
      · cases (Qry.step.inj u).2.2.1
    · rcases List.mem_append.mp hz with h | h
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp h; exact (X.req _ _).1
      · exact of_decide_eq_true (List.mem_filter.mp h).2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
      obtain ⟨-, a, k, b⟩ := X.req Ys y.1
      exact ⟨⟨of_decide_eq_true (List.mem_filter.mp hz).2, rfl⟩, _, k, _, ⟨_, rfl⟩, b, List.mem_append_left _ (List.mem_map_of_mem hy), a⟩
/-- The link opens, for an ideal word, on a key of F or on another word. -/
def Loose (Ys : X.U → P.Yt) : Prop :=
  ∃ u k k', (∃ z, P.Lk k (Ys u) = P.Lk k' (P.Fk z)) ∨ ∃ u' ≠ u, P.Lk k (Ys u) = P.Lk k' (Ys u')
theorem rest : X.game.M.law.P X.game.ledgerGame.Loose ≤ X.μ1.P fun ω => X.Loose (X.ys ω) := by
  refine le_trans (Law.P_mono _ (B := fun H => ∃ Ys : X.U → _, (X.game.out H).Hon = (· ∈ Set.range Ys) ∧ ∀ Y', Set.range Y' = Set.range Ys →
    X.Loose Y') fun H h => ?_) ((val_tree S.oracle X.fl (fun _ (o : Out F P) => ind (∃ Ys : X.U → _, o.Hon = (· ∈ Set.range Ys) ∧
      ∀ Y', Set.range Y' = Set.range Ys → X.Loose Y')) X.last _).trans_le ((val_draw _ _ _ _ _ _).trans_le (Law.E_mono _ fun ω =>
      (val_tree _ _ _ _ _).ge.trans (Law.E_le _ fun H => ind_mono fun ⟨Ys, e, l⟩ => l _ ?_))))
  · obtain ⟨Ys, x, hs, e, -⟩ := X.ends H
    have e : X.game.out H = _ := e
    have hon : X.game.ledgerGame.Hon H = (· ∈ Set.range Ys) := congrArg (·.Hon) e
    obtain ⟨y, k, k', a, h⟩ := h
    refine ⟨Ys, hon, fun Y' r => ?_⟩
    rw [hon, ← r] at a h
    obtain ⟨u, rfl⟩ := a
    exact ⟨u, k, k', h.imp_right fun ⟨_, n, ⟨u', e⟩, b⟩ => ⟨u', fun c => n (c ▸ e.symm), e ▸ b⟩⟩
  · obtain ⟨x, hs, e', -⟩ := sim_ends _ _ _ _ _ _ (runs X.fl _ _ H)
    exact (congrArg (·.Hon) e').symm.trans e
/-- Theft against real devices. salts: unopened leaves hashed under fresh salts against uniform words (prf); words: F on the
real keys against the ideal words (prp); both for the one test Test. stale: the simulator meets a query asked before. -/
theorem theft {prf prp ζ b : ℝ}
    (salts : X.μ0.E (fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) (X.Pv (P.Fk ∘ X.zs ω)).hashLeaf))) ≤
      X.μ0.E (fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) fun _ => Law.uniform _))) + prf)
    (words : X.μ0.E (fun ω => X.Pr X.Test (X.play (P.Fk ∘ X.zs ω) (X.Pv _).sim)) ≤
      X.μ1.E (fun ω => X.Pr X.Test (X.play (X.ys ω) (X.Pv _).sim)) + prp)
    (stale : X.Pr (fun _ o => o.stopped) X.last ≤ ζ)
    (sound : X.game.M.law.P (fun H => X.game.ledgerGame.Acc H ∧ (X.game.ledgerGame.Three H ∨ X.game.ledgerGame.Thf H)) ≤
      b + X.game.M.law.P X.game.ledgerGame.Loose) :
    X.μ0.E (fun ω => X.Pr X.Stolen (X.play _ ((X.Pv _).real (X.coins ω) false))) ≤
      b + prf + prp + ζ + X.μ1.P fun ω => X.Loose (X.ys ω) := by
  have h1 := X.μ0.E_mono fun ω => show X.Pr X.Stolen (X.play _ ((X.Pv _).real (X.coins ω) false)) ≤
      X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) (X.Pv (P.Fk ∘ X.zs ω)).hashLeaf)) from
    ((val_tree _ _ _ _ _).ge.trans ((Law.E_mono _ fun _ => ind_mono .inl).trans_eq (val_tree _ _ (fun tb o => ind (X.Test tb o)) _ _))).trans
      (to_mid _ (fun _ _ => ind_le_one _) (fun _ _ => ind_pos (.inr rfl)) _ _ _ _)
  have h2 := X.μ0.E_mono fun ω => show X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) fun _ => Law.uniform _)) ≤
      X.Pr X.Test (X.play _ (X.Pv _).sim) from to_sim _ (X.z1 ω) _ _ _
  have h3 : X.μ1.E (fun ω => X.Pr X.Test (X.play (X.ys ω) (X.Pv _).sim)) ≤ X.game.M.law.P (fun H => X.game.ledgerGame.Acc H ∧
      (X.game.ledgerGame.Three H ∨ X.game.ledgerGame.Thf H)) + X.Pr (fun _ o => o.stopped) X.last := by
    refine (val_draw _ _ _ _ _ _).ge.trans ((val_tree _ _ _ X.last _).ge.trans ((Law.P_or _ _ _).trans (add_le_add
      (Law.P_mono _ fun H ⟨⟨a, r⟩, t⟩ => ?_) (val_tree _ _ (fun _ (o : Out F P) => ind o.stopped) X.last _).le)))
    have e : ∀ {p : List P.Mined → Prop}, p (View.ch ⟨0, (X.game.chain H).2.1.map fun z => (z.1, fun _ => X.port X.d0.2.2.1.2.1),
      [], [], [], []⟩) → p (X.game.view H).ch := fun h => by
      simp only [View.ch, Game.view, List.map_map] at h ⊢; exact h
    obtain ⟨φ, h1, o, h2, h3, x, h4, h5⟩ := t
    exact ⟨⟨e a, e (p := fun c => ∀ x ∈ c, X.G.tx x.f.sd x.f.parts) r.forms, r.log, r.named, r.files⟩,
      .inr ⟨φ, h1, o, h2, h3, x, e (p := (x ∈ ·)) h4, h5⟩⟩
  linarith [X.rest]
/-- The chance that a query drawn from (ν, qf) at a press, and never shown, was asked before. -/
noncomputable def Hit {α : ∀ Ys, (X.Pv Ys).I → Type} [∀ Ys j, Fintype (α Ys j)] (ν : ∀ Ys j, Law (α Ys j))
    (qf : ∀ Ys (e : (X.Pv Ys).Req), (((X.Pv Ys).at e.1).Pos → S.Hash) → α Ys e.1 → S.Qry) : ℝ := X.μ1.E fun ω =>
  val S.oracle X.fl (fun _ o => ind o)
  ((X.A (X.ys ω)).run (fun _ _ => False) ((X.Pv (X.ys ω)).shadow (ν _) (qf _)) []) fun _ => none
/-- The value of stale. keyed: first digests under a hidden key against uniform digests (prf). -/
theorem stale {Dg : Type} [Fintype Dg] [Nonempty Dg] (qf : ∀ Ys (e : (X.Pv Ys).Req), (((X.Pv Ys).at e.1).Pos → S.Hash) → Dg → S.Qry)
    (inj : ∀ Ys e lv, Function.Injective (qf Ys e lv)) {prf : ℝ}
    (keyed : X.Hit (fun Ys j => ((X.Pv Ys).at j).kl) (fun Ys => (X.Pv Ys).first) ≤ X.Hit (fun _ _ => Law.uniform Dg) qf + prf) :
    X.Pr (fun _ o => o.stopped) X.last ≤ 2 * (X.Q * (X.Q / Fintype.card Dg) + prf) + X.Q * (X.Q / Fintype.card S.Link) :=
  have f : Few (fun _ => none : Table S.Qry S.Ans X.Gb) 0 := ⟨∅, le_rfl, fun _ h => absurd rfl h⟩
  (val_draw _ _ _ _ _ _).trans_le ((E_rel _ fun _ => stop_le (fun _ _ => ind_le_one _) (fun _ _ _ => ind_neg nofun) _ _ _ _ _
    (X.asks _) f (zero_add _).le).trans (add_le_add (mul_le_mul_of_nonneg_left (keyed.trans (add_le_add (Law.E_le _ fun _ =>
      shadow_le (inj _) _ _ _ _ _ (X.asks _) f (zero_add _).le) le_rfl)) zero_le_two) le_rfl))
end World
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers Prog
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
theorem World.lazy (X : World is P) {A : Type} [Fintype A] {ε} (Λ : Seals X.toReads A ε) (o0 : X.o0.moves = []) {T}
    (h : ∀ Ys, (X.A Ys).Lazy Λ.V Λ.Done (fun _ => none) T) : Λ.V.Lazy Λ.Done X.game.p (fun _ => none) T :=
  .coin fun _ => (h _).run (fun _ _ _ => id) (fun _ _ b m => by simp [Out.sealed, World.fin, o0] at m) _
end
section
open TapeTheorems TapeTheorems.CompiledLine BranchLedgers ApprovalProof ApprovalProof.Link
variable {L Key Acc : Type} [Field L] [Fintype L] [Fintype Key] [Fintype Acc] (Pk : Key → Fin 7 → L) (Fk : Key → Fin 3 → L)
  (cut : (Fin 3 → L) → Fin 3 → L)
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
variable (Acc) in
/-- The link of the world is P k + hm Y, its key map is F, its ideal words are three distinct uniform blocks, cut. -/
structure World.Linked (X : World is P) (hm : Hm L) where
  ek : P.K → Key
  ey : P.Yt → Fin 3 → L
  ec : P.Pc → Fin 7 → L
  lk : ∀ k y, ec (P.Lk k y) = Pk (ek k) + hankel (.refl _) (.refl _) hm (ey y)
  onKey : ∀ z, ey (P.Fk z) = Fk (ek z)
  acc : X.U ↪ Acc
  blocks : X.Ω1 → Acc → Fin 3 ↪ L
  unif : Unif X.μ1 blocks
  ys : ∀ ω u, ey (X.ys ω u) = cut (blocks ω (acc u))
variable {Pk Fk cut}
theorem World.Linked.loose {X : World is P} {hm} (h : X.Linked Acc Pk Fk cut hm) : X.μ1.P (fun ω => X.Loose (X.ys ω)) ≤
    ClaimLayer.Pr fun Y : Acc → Fin 3 ↪ L => Link.Short Pk Fk (fun u => cut (Y u)) (hankel (.refl _) (.refl _) hm) := by
  refine (Law.P_mono _ fun ω x => ?_).trans_eq (unif_pr h.unif _)
  obtain ⟨u, k, k', ⟨z, e⟩ | ⟨u', n, e⟩⟩ := x <;> replace e := congrArg h.ec e <;> simp only [h.lk, h.onKey, h.ys] at e
  exacts [.inl ⟨_, _, _, _, e⟩, .inr ⟨_, _, h.acc.injective.ne n.symm, _, _, e⟩]
end
variable {Pk Fk cut} {Ω : Type} [Fintype Ω] {ν : Law Ω} {hm : Ω → Hm L} {S : Ω → Sys} [∀ a, Fintype (S a).Salt]
  [∀ a, Fintype (S a).Hash] [∀ a, Nonempty (S a).Hash] {F : ∀ a, Fmt (S a)} {is : ∀ a, (F a).Is} {P : ∀ a, Par (S a).Hash}
/-- ν draws all constants of G''; the nine words hm are uniform under it. -/
theorem loose_mean (X : ∀ a, World (is a) (P a)) (h : ∀ a, (X a).Linked Acc Pk Fk cut (hm a)) (u : Unif ν hm)
    (hL : Fintype.card L = 2 ^ 128) (hK : Fintype.card Key = 2 ^ 256) (hU : Fintype.card Acc ≤ 2 ^ 254)
    (fib : ∀ y, (Finset.univ.filter fun x => cut x = y).card ≤ 256) :
    ν.E (fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω)) ≤ Fintype.card Acc / 2 ^ 119 :=
  (ν.E_mono fun a => (h a).loose).trans ((mean_pr u fun z : (Acc → Fin 3 ↪ L) × Hm L =>
    Link.Short Pk Fk (fun u => cut (z.1 u)) (hankel (.refl _) (.refl _) z.2)).trans_le (short_cut hL hK hK Pk Fk hU cut fib))
end
section
open TapeTheorems TapeTheorems.CompiledLine LoggedLedger.Frame BranchLedgers BranchLedgers.Real
open WitnessLedger.Real (z47 cutL cutL_fib card_key)
variable {L Key Acc Ω : Type} [Field L] [Fintype L] [Fintype Key] [Fintype Acc] [Fintype Ω] {C : Car}
variable (Z : Side L) (R : Kit (bytes C))
/-- Worlds on Side.par are linked, by Z.Pk, rd ∘ Z.Fk and the cut of the last byte (card_key, cutL_fib), at Z.hm. -/
def linked_real [Fintype R.sys.Salt] [Fintype R.sys.Hash] [Nonempty R.sys.Hash] {F : Fmt R.sys} {is : F.Is} (X : World is Z.par)
    (rd : Wd 48 ≃ (Fin 3 → L)) (hrd : Z.rd = rd) (acc : X.U ↪ Acc) (blocks : X.Ω1 → Acc → Fin 3 ↪ L) (unif : Unif X.μ1 blocks)
    (ys : ∀ ω u, X.ys ω u = z47 (rd.symm (blocks ω (acc u)))) : X.Linked Acc Z.Pk (fun z => rd (Z.Fk z)) (cutL rd) Z.hm :=
  ⟨id, rd, id, fun _ _ => hrd ▸ rfl, fun _ => rfl, acc, blocks, unif, fun ω u => congrArg rd (ys ω u)⟩
/-- The fields enc, enc_inj, h_eq of Reads: the ledger's calls are inputs of the kit's h in domain 31. -/
theorem reads_real (hH : ∀ s, Z.H s = R.h (31, s)) :
    (∀ a b, Z.fm.In a → Z.fm.In b → ((31, Z.enc a) : R.sys.Str) = (31, Z.enc b) → a = b) ∧ ∀ c, Z.par.h c = R.sys.h (31, Z.enc c) :=
  ⟨fun a b x y e => Z.enc_inj a b x y (Prod.mk.inj e).2, fun _ => hH _⟩
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan LoggedLedger.Frame BranchLedgers BranchLedgers.Real
open WitnessLedger.Real (z47 cutL cutL_fib card_key)
variable {E B Gc Gs Cs Sp A K K' : Type} [Field E] [Field B] [Algebra (ZMod 2) B] [Algebra E B] [CharP B 2] [Fintype E] [Fintype B]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {C : Car}
variable {L : Type} [Field L] [Algebra (ZMod 2) L] [Algebra B L] [IsScalarTower (ZMod 2) B L] [Algebra E L] [Fintype L]
  {r : Row} [NeZero r.S] [NeZero r.P] {p : Plan E B L Gc Gs Cs Sp A r} {a : ℕ} [NeZero a] {σ : Ser p}
variable {I : Type} {Q : I → p.Reading a 7 C.Hd (bytes C).Port Unit Unit C.Chal} {R : Kit (bytes C)} {Y : Wire (bytes C)}
  {Z : Circ E L (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit} (U : ∀ j, Press σ (Q j) R Y P F wit) (V : Side L)
/-- The circuit computes the ledger's maps; requests name a key, a plan and k, and pass the device's tests good. -/
structure Setup (Us : Type) (rd : Wd 48 ≃ (Fin 3 → L)) extends Reads ((fm R Y).heads (framed_is R Y)) V.par where
  rk : Gc → ℕ
  ord : Z.Ord rk
  dj : Disjoint P.A F.A
  lays : ∀ j, p.Lays (Q j).Yf (Circ.link P F (mu V.hm) σ.pc)
  l0 : 0 < r.l
  eK : Wd 32 ≃ (K → E)
  eZ : Wd 32 ≃ (K' → E)
  hrd : V.rd = rd
  hP : ∀ k, V.Pk k = P.fn (eK k)
  hF : ∀ z, V.rd (V.Fk z) = F.fn (eZ z)
  hpc : pc = σ.pc
  ty : ∀ j, appr (U j).id
  apart : ∀ id b l, typed id b l → ¬ appr id
  who : (Σ j, (U j).Req) → Us × V.par.Req
  k : (Σ j, (U j).Req) → Wd 32
  good : (Us → Wd 48) → (Σ j, (U j).Req) → Prop
  tests : ∀ Ys e, good Ys e → (who e).2.Ok ∧ V.par.tid (who e).2.sd = msg ((U e.1).x e.2)
namespace Setup
variable {U V} {Us : Type} [Fintype Us] {rd : Wd 48 ≃ (Fin 3 → L)} (T : Setup U V Us rd)
/-- The devices with public words Ys; each computes pc itself. -/
noncomputable def on (Ys : Us → Wd 48) (j : I) : Press σ (Q j) R Y P F wit :=
  { U j with Req := {e // T.good Ys ⟨j, e⟩}, fin := inferInstance, x := fun e => (U j).x e,
             pc := fun e => σ.pcw (V.par.Lk (T.k ⟨j, e⟩) (Ys (T.who ⟨j, e⟩).1)) }
theorem opens (z : Us → Wd 32) (j) (e : (T.on (V.Fk ∘ z) j).Req) : ∃ v, (Circ.link P F (mu V.hm) σ.pc ((T.on _ j).device.x e)
    ((T.on _ j).device.y e)).Holds v ∧ v ∘ P.key = T.eK (T.k ⟨j, e.1⟩) ∧ v ∘ F.key = T.eZ (z (T.who ⟨j, e.1⟩).1) :=
  (Circ.link_iff T.ord P F _ _ _ _).2 T.dj _ _ ((parse_eq _ _).trans (by rw [← T.hP, ← T.hF]; rfl))
theorem three (p : Plan E B L Gc Gs Cs Sp A r) : Nonempty (Fin 3 ↪ L) := Function.Embedding.nonempty_of_card_le (by simp [p.hL])
variable {Gb : Type} [Fintype Gb] (fl : (framed R Y).sys.Ask → Law (Gb × (framed R Y).sys.Ans)) (n : ℕ) (δ : V.par.Sched)
  (d0 : (framed R Y).sys.Rec × (fm R Y).Head) (b0 : (framed R Y).sys.Body) (o0 : Out (fm R Y) V.par)
  (Ad : ∀ Ys, (Crew.mk I fun j => (T.on Ys j).device.prover).Adv Gb (Out (fm R Y) V.par)) (asks : ∀ Ys, (Ad Ys).Asks n)
noncomputable def world : World (framed_is R Y) V.par where
  toReads := T.toReads
  Gb := Gb
  U := Us
  Ω0 := Us → Wd 32
  Ω1 := Us → Fin 3 ↪ L
  fl := fl
  Q := n
  δ := δ
  d0 := d0
  b0 := b0
  o0 := o0
  apart := T.apart
  Pv Ys := (Crew.mk I fun j => (T.on Ys j).device.prover)
  who _ e := T.who ⟨e.1, e.2.1⟩
  ty _ := T.ty
  one Ys j := (T.on Ys j).world.1
  req Ys e := ⟨(T.tests Ys _ e.2.2).1, (T.tests Ys _ e.2.2).2, T.k ⟨e.1, e.2.1⟩, (congrFun T.hpc _).trans (parse_eq _ _)⟩
  fit Ys e := (T.on Ys e.1).world.2 e.2
  μ0 := Law.uniform _
  zs := id
  coins z j := (T.on _ j).device.coins fun e => (T.opens z j e).choose
  z1 z j := (T.on _ j).device.z1 (T.lays j) T.l0 fun e => (T.opens z j e).choose_spec.1
  μ1 := haveI := three p; Law.uniform _
  ys ω u := z47 (rd.symm (ω u))
  A := Ad
  asks := asks
/-- The premise h of loose_mean. -/
noncomputable def linked : (T.world fl n δ d0 b0 o0 Ad asks).Linked Us V.Pk (fun z => rd (V.Fk z)) (cutL rd) V.hm :=
  haveI := three p
  linked_real V (framed R Y) _ rd T.hrd (.refl _) id (unif_of_pr uniform_P) fun _ _ => rfl
end Setup
/-- Over the constants of G'', for any family of setups on one pair of maps: the last term of theft is U 2^-119. -/
theorem loose_real {Ω Us Gb : Type} [Fintype Ω] [Fintype Us] [Fintype Gb] {ν : Law Ω} {rd} {R : Ω → Kit (bytes C)}
    {Y : Ω → Wire (bytes C)} {I : Type} {Q : Ω → I → p.Reading a 7 C.Hd (bytes C).Port Unit Unit C.Chal}
    {U : ∀ o j, Press σ (Q o j) (R o) (Y o) P F wit} {V : Ω → Side L} (T : ∀ o, Setup (U o) (V o) Us rd) {Pk Fk}
    (hV : ∀ o, (V o).Pk = Pk ∧ (V o).Fk = Fk) (u : Unif ν fun o => (V o).hm) (hU : Fintype.card Us ≤ 2 ^ 254)
    (fl : ∀ _o, _) (n : Ω → ℕ) (δ : ∀ _o, _) (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _) (Ad : ∀ _o, _) (asks : ∀ _o, _) :
    let X := fun o => (T o).world (Gb := Gb) (fl o) (n o) (δ o) (d0 o) (b0 o) (o0 o) (Ad o) (asks o)
    ν.E (fun o => (X o).μ1.P fun ω => (X o).Loose ((X o).ys ω)) ≤ Fintype.card Us / 2 ^ 119 :=
  loose_mean (S := fun o => (framed (R o) (Y o)).sys) (Pk := Pk) (Fk := fun z => rd (Fk z)) _
    (fun o => (hV o).1 ▸ (hV o).2 ▸ (T o).linked _ _ _ _ _ _ _ _) u p.hL card_key hU (cutL_fib rd)
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan LoggedLedger.Frame BranchLedgers BranchLedgers.Real
open WitnessLedger.Real (z47 cutL cutL_fib card_key)
variable {E B L Gc Gs Cs Sp A K K' : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {r : Row} [NeZero r.S] [NeZero r.P]
  {p : Plan E B L Gc Gs Cs Sp A r} {a : ℕ} [NeZero a] {C : Car} {σ : Ser p} {I : Type} {Q : I → p.Reading a 7 C.Hd (bytes C).Port Unit Unit C.Chal}
  {R : Kit (bytes C)} {Y : Wire (bytes C)} {Z : Circ E L (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit}
  (U : ∀ j, Press σ (Q j) R Y P F wit)
theorem Setup.stale {V : Side L} {Us Gb : Type} [Fintype Us] [Fintype Gb] {rd} (T : Setup U V Us rd) (fl n δ d0 b0 o0 Ad asks)
    (c : C.Cl) {prf : ℝ} : let X := T.world (Gb := Gb) fl n δ d0 b0 o0 Ad asks
    X.Hit (fun Ys j => ((X.Pv Ys).at j).kl) (fun Ys => (X.Pv Ys).first) ≤
      X.Hit (fun _ _ => Law.uniform (Wd 60)) (fun Ys e _ => (T.on Ys e.1).qf c e.2) + prf →
    X.Pr (fun _ o => o.stopped) X.last ≤ 2 * (n * (n / 2 ^ 480) + prf) + n * (n / Fintype.card C.Link) := fun k =>
  (World.stale _ _ (fun Ys e _ => (T.on Ys e.1).qf_inj c e.2) k).trans_eq (by
    rw [show Fintype.card (Wd 60) = 2 ^ 480 from (card_vector (α := Byte) 60).trans (by
      rw [Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]), Nat.cast_pow, Nat.cast_ofNat]; rfl)
end
section
open Finset TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car BranchLedgers BranchLedgers.Par Prog Prover
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- The parties t beside the devices of X, on calls, and the seal. X's own Gb, fl, Q, A are not read. -/
structure Raid (X : World is P) (G : Spec S) where
  Λ : Seals X.toReads G.A (1 / 2 ^ 133)
  em : Λ.V.W → G.W
  beside : G.calls.Beside Λ.V em
  t : ∀ Ys, Pw G (X.Pv Ys) (Out F P)
  (Q Fd : ℕ)
  costs : ∀ Ys, (t Ys).Costs Q Fd
  idle : X.o0.moves = []
namespace Raid
variable {X : World is P} {G : Spec S} (Y : Raid X G)
/-- The validator's moves: the tests of groups and trees, and V9, on the real table. -/
noncomputable def moves (tr : G.calls.Tab) (o : Out F P) : List (Op P) := (Y.Λ.v9 (tr ∘ Y.em) id o).moves.map fun m =>
  m.elim .undo fun b => .apply b.forms b.mints fun xs => decide (b.more = true ∧ X.Cov (G.V7 tr) b.ents xs)
/-- World.view, from the moves. -/
noncomputable def view (tr : G.calls.Tab) (o : Out F P) : View P :=
  let c := trail X.δ (Y.moves tr o)
  ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => X.port X.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
/-- The chance of E against real devices with real keys. -/
noncomputable def Pr (E : View P → (P.Yt → Prop) → Job P → Prop) : ℝ := X.μ0.E fun ω =>
  ((Y.t _).real (X.fin _) (X.coins ω) []).val (fun _ => G.μ) (fun tr o => ind (E (Y.view tr o) o.Hon o.job)) fun _ => none
variable (X) in
def Stolen (V : View P) (Hon : P.Yt → Prop) (_ : Job P) : Prop := (Tr V.ch ∧ V.Rng X.G) ∧ V.Thf Hon
variable (X) in
def Stuck (V : View P) (Hon : P.Yt → Prop) (j : Job P) : Prop := (Tr V.ch ∧ V.Rng X.G) ∧ (∀ g, ∀ y ∈ Par.F V.ch g, y ≤ P.top) ∧ j.Frz V Hon
variable (X) in
def Snag (V : View P) (_ : P.Yt → Prop) (j : Job P) : Prop := j.Repeat V ∨ Found (fun a => P.cut (S.h a))
  ((X.G.only (V.wide ++ j.wide V)).map X.enc) ∨ Found (fun a => P.bits (S.h a)) ((X.G.only (V.short ++ j.short V)).map X.enc)
noncomputable def vet (tr : G.calls.Tab) (o : Out F P) : Out F P :=
  {o with moves := (Y.Λ.v9 (tr ∘ Y.em) (Y.Λ.read (tr ∘ Y.em)) o).moves.map (Option.map fun b =>
    {b with more := b.more && decide (∀ z ∈ b.shown, G.V7 tr z.1)})}
/-- The world in which the assumptions are made. -/
noncomputable def world : World is P :=
  {X with Gb := Unit, finGb := inferInstance, fl := Calls.fl S, Q := Y.Q
          A := fun Ys => (Y.t Ys).flat Y.vet (fun _ => none) fun _ => none, asks := fun Ys => Pw.asks _ _ _ _ _ (Y.costs Ys)}
theorem lazy : Y.Λ.V.Lazy Y.Λ.Done Y.world.game.p (fun _ => none) Y.Q :=
  Y.world.lazy Y.Λ Y.idle fun Ys => Pw.lazy Y.beside (fun _ _ => Y.Λ.done _ _ _ _ rfl) _ _ _ _ _ (Y.costs Ys)
theorem real (E) : Y.Pr E ≤ X.μ0.E (fun ω => Y.world.Pr (fun tb o => E (Y.world.view tb o) o.Hon o.job)
    (Y.world.play _ ((X.Pv _).real (X.coins ω) false))) + Y.Q * ((Y.Fd + Y.Q : ℕ) / Fintype.card S.Link) := by
  refine (X.μ0.E_mono fun ω => Pw.lifted (fun _ _ => ind_le_one _) (fun _ _ => ind_nonneg _) (fun tr tm hs => le_of_eq ?_)
    (fun tr tm o hs ag => le_of_eq ?_) _ _ [] _ _ [] _ _ Calls.start (Y.costs _) (by simp)).trans_eq
    ((Law.E_add _ _ _).trans (congrArg _ (Law.E_const _ _)))
  · have : Y.moves tr (X.fin _ none hs) = X.ops tm (X.fin _ none hs) := by simp [moves, Reads.ops, Seals.v9, World.fin, Y.idle]
    unfold view; rw [this]; rfl
  · have : Y.moves tr (X.fin _ (some o) hs) = X.ops tm (X.fin _ (some (Y.vet tr o)) hs) := by
      refine List.map_map.trans ((List.map_congr_left ?_).trans (List.map_map.trans List.map_map).symm)
      rintro (_ | b) -
      · rfl
      have e : (b.ents.map (Y.Λ.read (tr ∘ Y.em))).map Ent.bare = (b.ents.map id).map Ent.bare := by simp [Y.Λ.read_bare]
      refine congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr ⟨fun ⟨mo, c⟩ => ?_, fun ⟨mo, _, c⟩ => ?_⟩)
      · replace c := c.bare e.symm
        exact ⟨Bool.and_eq_true_iff.mpr ⟨mo, decide_eq_true c.1⟩, fun z hz => (c.1 z hz).accT ag, c.2⟩
      · exact ⟨(Bool.and_eq_true_iff.mp mo).1, Reads.Cov.bare e ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp mo).2, c⟩⟩
    unfold view; rw [this]; rfl
/-- **Freezing on calls**, short of provers and closers: theft, or a snag. -/
theorem stuck_case : Y.Pr (Stuck X) ≤ Y.Pr (Stolen X) + Y.Pr (Snag X) := by
  refine (X.μ0.E_mono fun ω => Wp.val_add _ (fun tr o => (ind_mono fun ⟨a, t, h⟩ => or_iff_not_imp_right.mpr fun n => ?_).trans
    (ind_or _ _)) _ _).trans_eq (Law.E_add _ _ _)
  exact ⟨a, (Fm.frz (by simp only [view, View.ch, List.map_map]; exact (trail_ok _ _).1) t a.2 _
    (X.back P.cut (not_not.mp fun c => n (.inr (.inl (found_iff.mpr c))))) (X.back P.bits (not_not.mp fun c =>
      n (.inr (.inr (found_iff.mpr c))))) (List.Subset.refl _) (List.Subset.refl _) _ h).resolve_right fun c => n (.inl c)⟩
end Raid
namespace World
variable (X : World is P)
/-- The advantages that theft assumes small: salts (prf), words (prp), stops. -/
noncomputable def salts : ℝ := X.μ0.E (fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) (X.Pv (P.Fk ∘ X.zs ω)).hashLeaf))) -
  X.μ0.E fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) fun _ => Law.uniform _))
noncomputable def words : ℝ := X.μ0.E (fun ω => X.Pr X.Test (X.play (P.Fk ∘ X.zs ω) (X.Pv _).sim)) -
  X.μ1.E fun ω => X.Pr X.Test (X.play (X.ys ω) (X.Pv _).sim)
noncomputable def stops : ℝ := X.Pr (fun _ o => o.stopped) X.last
end World
end
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} {r : NRow} {lv Ws N : ℝ} {π ap} {T : ℕ}
  {Ω Kd : Type} [Fintype Ω] [Fintype Kd] (ν : Law Ω) {R R0 : Ω → Kit C} {F : ∀ a, Fmt (R a).sys} {is : ∀ a, (F a).Is}
  {P : Ω → Par C.Hash} {Y : ∀ a, Bytes (R0 a).sys Z}
variable (r T N Ws) in
/-- ν draws the constants before the run. Budgets hold for each value; work factors and names in the mean (κ names the classes). -/
structure Mean (Γ : ∀ a, Game (is a) (P a)) (Wd : ∀ a, (F a).Kd → ℝ) (κ : ∀ a, Kd ≃ (F a).Kd) : Prop where
  fix : ∀ a, (Γ a).ledgerGame.use.Fix (Γ a).Q T N Ws (Wd a)
  work : ∀ f : Finder Kd, ν.E (fun a => (Γ a).ledgerGame.use.excess T N Ws (Wd a) (f.map (.map (κ a) id) (.map (κ a) id))) ≤ 0
  names : ν.E (fun a => (Γ a).M.law.P (Γ a).ledgerGame.ShortCol) ≤ r.ch * T / 2 ^ 127
variable {ν} {Wd : ∀ a, (F a).Kd → ℝ} {κ : ∀ a, Kd ≃ (F a).Kd} (row : r.Sealed lv) (built : ∀ a, (R a).Built K4 K1 (Y a) r π ap)
  (widths : ∀ a, (R a).Widths ((F a).heads (is a)) r Ws (Wd a)) (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) (hN : N ≤ 2 ^ 46)
include row built in
/-- The premises of the single-value theorems, for each value, give Mean. -/
theorem Mean.of {Γ : ∀ a, Game (is a) (P a)} (work : ∀ a, (Γ a).ledgerGame.use.Hyp (Γ a).Q T N Ws (Wd a))
    (names : ∀ a, (Γ a).M.law.P (Γ a).ledgerGame.ShortCol ≤ r.ch * T / 2 ^ 127) : Mean r Ws N T ν Γ Wd κ :=
  have h := fun a => (work a).excess _ ((built a).ok row.holds).sys
  ⟨fun a => (h a).1, fun _ => ν.E_le fun a => (h a).2 _, ν.E_le names⟩
include row built widths hT hN
theorem mean_block {Γ : ∀ a, Game (is a) (P a)} {A : Ω → Type} [∀ a, Fintype (A a)] (Λ : ∀ a, Seals (Γ a).toReads (A a) (1 / 2 ^ 133))
    (lab : ∀ a, 2 ^ 256 ≤ Fintype.card (Λ a).V.Lab) (lazy : ∀ a, (Λ a).V.Lazy (Λ a).Done (Γ a).p (fun _ => none) T)
    (h : Mean r Ws N T ν Γ Wd κ) : ν.E (fun a => (Γ a).M.law.P (Γ a).ledgerGame.use.Win) + (9 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69) ≤ lv := by
  have k := row.holds
  have one : ∀ a, (Γ a).M.law.P (Γ a).ledgerGame.use.Win ≤ (Γ a).M.law.P (Γ a).ledgerGame.ShortCol + (r.goal + 2 * (T + 1) ^ 2 / 2 ^ 256) +
      ∑ f : Finder Kd, f.elim (fun _ => N * r.wb) (fun _ => 1) *
        (Γ a).ledgerGame.use.excess T N Ws (Wd a) (f.map (.map (κ a) id) (.map (κ a) id)) := fun a => by
    have ok := (built a).ok k
    have a1 : _ ≤ (Γ a).M.law.P (Γ a).ledgerGame.ShortCol + _ + _ + _ + _ :=
      (Γ a).ledgerGame.use.bound' ok.sys ok.weights (h.fix a) (k.max ok ((built a).sized k) (widths a) T.cast_nonneg hT)
    have a2 := Law.P_mono (Γ a).M.law (A := fun H => ¬ (Γ a).M.Clash H ∧ ¬ (Γ a).M.Read H) fun _ h => (Γ a).misread h.2
    have a3 := (Γ a).kappa (Λ a) (by positivity) k.T1.1 (lazy a)
    have a4 := k.flat ok ((built a).sized k) (widths a) T.cast_nonneg hT (Nat.cast_le.mpr (h.fix a).QT) le_rfl hN
    have lk : (2 : ℝ) ^ 256 ≤ Fintype.card (Λ a).V.Lab := by exact_mod_cast lab a
    have b1 : 2 * (T + 1 : ℝ) ^ 2 / Fintype.card (Λ a).V.Lab ≤ 2 * (T + 1) ^ 2 / 2 ^ 256 := by gcongr
    rw [max_eq_left row.m] at a3
    refine a1.trans (add_le_add (by linarith) (le_of_eq (Fintype.sum_equiv (κ := Finder ((F a).heads (is a)).Kd) (((κ a).sumCongr (.refl _)).sumCongr ((κ a).sumCongr (.refl _)))
      _ _ ?_).symm))
    rw [← (built a).wb.1]
    rintro (_ | _) <;> rfl
  have N0 : 0 ≤ N * r.wb := (ν.E_nonneg fun a => (h.fix a).Z0.le.trans_eq (congrArg _ (built a).wb.1)).trans_eq (ν.E_const _)
  have a := ν.E_mono one
  rw [Law.E_add, Law.E_add, Law.E_const, Law.E_sum] at a
  have b := sum_nonpos fun (f : Finder Kd) (_ : f ∈ univ) => (ν.E_mul _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ f.elim (fun _ => N * r.wb) fun _ => 1 by cases f; exacts [N0, zero_le_one]) (h.work f))
  have le := k.le hT
  have b2 : r.ch * (T : ℝ) / 2 ^ 127 + 11 * (T + 1) ^ 2 / 2 ^ 256 ≤ r.ch * r.T1 / 2 ^ 127 + 11 * (r.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  linarith [row.room, h.names]
/-- sealed_calls in the mean. -/
theorem sealed_mean (X : ∀ a, Bare (is a) (P a)) (Λ : ∀ a, Seals (X a).toReads (X a).X.A (1 / 2 ^ 133)) {em : ∀ _a, _}
    (beside : ∀ a, (X a).X.Beside (Λ a).V (em a)) (lab : ∀ a, 2 ^ 256 ≤ Fintype.card (Λ a).V.Lab) (fields : ∀ a, (X a).Fd ≤ 8 * T)
    (h : Mean r Ws N T ν (fun a => ((X a).reading (Λ a) (em a)).game) Wd κ) : ν.E (fun a => (X a).p.val (X a).X.μ
      (fun tr o => ind ((X a).Broken tr ((Λ a).v9 (tr ∘ em a) id o))) fun _ => none) + 1 / 2 ^ 69 ≤ lv := by
  refine le_trans ?_ (mean_block row built widths hT hN Λ lab (fun a => ((X a).lazy _ _ (beside a)).mono (h.fix a).QT) h)
  rw [← add_assoc, ← ν.E_const (9 * _ / _), ← Law.E_add]
  refine add_le_add (ν.E_mono fun a => ?_) le_rfl
  have b := (Wp.val_track (X a).X.μ _ (fun tr o => ind ((X a).Broken tr o)) (X a).p _).ge.trans ((X a).reading (Λ a) (em a)).real
  simp only [Bare.broken_read] at b
  exact b.trans (add_le_add (((LedgerGame.of_win _ le_rfl).1.trans_eq (congrArg _ (Law.P_false _))).trans_eq (add_zero _))
    (lift_le built a (h.fix a).QT (fields a)))
/-- **Theft on the specified calls**: real devices, the validator's tests through V9 on the real table, no reader assumed, all in the mean. -/
theorem raid_mean [Fintype C.Salt] [Fintype C.Hash] [Nonempty C.Hash] {X : ∀ a, World (is a) (P a)} {G : ∀ a, Spec (R a).sys}
    (U : ∀ a, Raid (X a) (G a)) (lab : ∀ a, 2 ^ 256 ≤ Fintype.card (U a).Λ.V.Lab) (fields : ∀ a, (U a).Fd ≤ 8 * T)
    (h : Mean r Ws N T ν (fun a => (U a).world.game) Wd κ) : ν.E (fun a => (U a).Pr (Raid.Stolen (X a))) + 1 / 2 ^ 69 ≤
    lv + ν.E (fun a => (U a).world.salts) + ν.E (fun a => (U a).world.words) + ν.E (fun a => (U a).world.stops) +
      ν.E fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω) := by
  have a := mean_block row built widths hT hN (fun a => (U a).Λ) lab (fun a => (U a).lazy.mono (h.fix a).QT) h
  have b := ν.E_mono fun a => ((U a).real (Raid.Stolen (X a))).trans (add_le_add ((U a).world.theft (prf := (U a).world.salts)
    (prp := (U a).world.words) (ζ := (U a).world.stops) (add_sub_cancel _ _).ge (add_sub_cancel _ _).ge le_rfl
    ((LedgerGame.of_win _ le_rfl).2.trans_eq (congrArg (· + _) ((congrArg _ (Law.P_false _)).trans (add_zero _)))))
    (lift_le built a (h.fix a).QT (fields a)))
  simp only [Law.E_add, Law.E_const] at b
  exact (add_le_add b le_rfl).trans (by
    change _ + ν.E (fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω)) + _ + _ ≤ _
    linarith)
end
section
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan LoggedLedger.Frame BranchLedgers BranchLedgers.Real
open WitnessLedger.Real (z47 cutL cutL_fib card_key)
variable {Bs Ks Kt Yy J Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J]
noncomputable def Closer.raid {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
    {X : World is P} {G} (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (t : ∀ Ys, Pw G (X.Pv Ys) (Out F P)) {n m} (costs : ∀ Ys, (t Ys).Costs n m)
    (idle : X.o0.moves = []) : Raid X G := ⟨Θ.seals, Θ.call, Θ.beside, t, n, m, costs, idle⟩
/-- sealed_spec with the ledger's constants drawn in the game. -/
theorem spec_mean {C : Car} {B K4 K1 Cp L Ω : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
    [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
    [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} [Field L] [Fintype Ω] {ν : Law Ω}
    (R : Ω → Kit (Frame.bytes C)) (V : Ω → Side L) {R0 : Ω → Kit (Frame.bytes C)} {Y : ∀ a, Bytes (R0 a).sys Z}
    {node fill gap lM mid cgap lO lI lC lS dep plc nx g} (hn : ∀ a id, node id = false ↔ (R a).leaf id) :
    let w := Frame.Wire.std C node fill gap lM mid cgap lO lI lC lS dep plc nx g
    ∀ (G : ∀ _a, _) (X : ∀ a, Told (Frame.framed_is (R a) w) (V a).par (G a)) (Θ : ∀ a, Closer Bs Ks Kt Yy J (X a).toReads (G a) Bk)
      (r : NRow) (π ap) (N : ℝ) (T : ℕ), r ∈ srows → (∀ a, (Frame.framed (R a) w).Built K4 K1 (Y a) r π ap) → (T : ℝ) ^ 10 ≤ 2 ^ r.bits →
    N ≤ 2 ^ 46 → (∀ a, (X a).Fd ≤ 8 * T) → Mean (C := Frame.bytes C) (R := fun a => Frame.framed (R a) w) r (r.W r.cm) N T ν
      (fun a => ((X a).bare.reading (Θ a).seals (Θ a).call).game) (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) (fun _ => .refl Bool) →
    ν.E (fun a => (X a).p.val (fun _ => (G a).μ) (fun tr o => ind ((X a).bare.Broken tr ((Θ a).seals.v9 (tr ∘ (Θ a).call) id o)))
      fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  fun _ X Θ r _ _ _ _ row built hT hN => have k := srows_sealed r row
    sealed_mean (C := Frame.bytes C) k built (fun a => Frame.std_widths (R a) (hn a) r le_rfl ⟨k.holds.W0 _, k.holds.W0 _⟩) hT hN
      (fun a => (X a).bare) (fun a => (Θ a).seals) (fun a => (Θ a).beside) fun a => (built a).lk
variable {E B Gc Gs Cs Sp A K K' : Type} [Field E] [Field B] [Algebra (ZMod 2) B] [Algebra E B] [CharP B 2] [Fintype E] [Fintype B]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {C : Car}
  [Algebra (ZMod 2) C.K] [Algebra B C.K] [IsScalarTower (ZMod 2) B C.K] [Algebra E C.K]
  {p : Plan E B C.K Gc Gs Cs Sp A rowP} {σ : Ser p} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit}
/-- Theft on the byte format, on calls. n counts all calls to G and G', a press's rounds twice; m their fields. Assumed in the mean over ν:
work factors and names (Mean), salts (prf), words (prp), first digests under the hidden key (key). -/
theorem raid_bytes {K4 K1 Cp : Type} [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4]
    [Field K1] [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp]
    {Ω Us Kd : Type} [Fintype Ω] [Fintype Us] [Fintype Kd] {ν : Law Ω} {rd} {R R0 : Ω → Kit (bytes C)}
    {Y : Ω → Wire (bytes C)} {I : Type} {Q : Ω → I → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal}
    {U : ∀ o j, Press σ (Q o j) (R o) (Y o) P F wit} (V0 : Side C.K) (hm : Ω → Hm C.K) (T : ∀ o, Setup (U o) {V0 with hm := hm o} Us rd)
    (u : Unif ν hm) (hU : Fintype.card Us ≤ 2 ^ 254) (δ : ∀ o, (Side.par {V0 with hm := hm o}).Sched) (n m : Ω → ℕ)
    {Zs : Sponge B C.K Cp} {Ys : ∀ a, Bytes (R0 a).sys Zs} {r : NRow} (row : r ∈ srows) {π ap}
    (built : ∀ a, (framed (R a) (Y a)).Built K4 K1 (Ys a) r π ap) (G : ∀ a, Spec (framed (R a) (Y a)).sys) (c : C.Cl) :
    ∀ (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _),
    let X := fun o => (T o).world (Calls.fl _) 0 (δ o) (d0 o) (b0 o) (o0 o) (fun _ => .done (o0 o)) fun _ => trivial
    ∀ (Θ : ∀ o, Closer Bs Ks Kt Yy J (X o).toReads (G o) Bk) (t : ∀ o Ys, Pw (G o) ((X o).Pv Ys) _)
      (costs : ∀ o Ys, Pw.Costs (t o Ys) (n o) (m o)) (idle : ∀ _o, _),
    let W := fun o => (Θ o).raid (t o) (costs o) (idle o)
    ∀ (Ws N : ℝ) (Wf : ∀ _a, _) (κ : ∀ a, Kd ≃ (Y a).Kd) (Tm : ℕ) (prf prp key : ℝ),
    (∀ a, (framed (R a) (Y a)).Widths ((fm (R a) (Y a)).heads (framed_is (R a) (Y a))) r Ws (Wf a)) →
    (Tm : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → (∀ a, m a ≤ 8 * Tm) →
    Mean (C := bytes C) (R := fun a => framed (R a) (Y a)) r Ws N Tm ν (fun a => (W a).world.game) Wf κ →
    ν.E (fun a => (W a).world.salts) ≤ prf → ν.E (fun a => (W a).world.words) ≤ prp →
    ν.E (fun a => (W a).world.Hit (fun Ys j => (((W a).world.Pv Ys).at j).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys e.1).qf c e.2) + key →
    ν.E (fun a => (W a).Pr (Raid.Stolen (X a))) + 1 / 2 ^ 69 ≤
      r.level + prf + prp + (2 * (Tm ^ 2 / 2 ^ 480 + key) + Tm ^ 2 / 2 ^ 256) + Fintype.card Us / 2 ^ 119 := by
  intro d0 b0 o0 X Θ t costs idle W Ws N Wf κ Tm prf prp key widths hT hN fields h salts words keyed
  refine (raid_mean (C := bytes C) (R := fun a => framed (R a) (Y a)) (srows_sealed r row) built widths hT hN W (fun a => (built a).lk)
    fields h).trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl salts) words) ?_)
    (loose_real T (fun _ => ⟨rfl, rfl⟩) u hU _ _ _ _ _ _ _ _))
  rw [← sub_le_iff_le_add', ← Law.E_sub] at keyed
  refine (ν.E_mono fun a => ((T a).stale _ (Calls.fl _) _ _ _ _ _ (W a).world.A (W a).world.asks c (add_sub_cancel _ _).ge).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (?_ : _ ≤ (Tm : ℝ) ^ 2 / 2 ^ 480) le_rfl) zero_le_two) (?_ : _ ≤ (Tm : ℝ) ^ 2 / 2 ^ 256))).trans ?_
  · have : ((W a).world.Q : ℝ) ≤ Tm := Nat.cast_le.2 (h.fix a).QT
    rw [sq, mul_div_assoc]; gcongr
  · have : ((W a).world.Q : ℝ) ≤ Tm := Nat.cast_le.2 (h.fix a).QT
    have : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast (built a).lk
    rw [sq, mul_div_assoc]; gcongr
  · simp only [Law.E_add, Law.E_mul, Law.E_const]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl keyed) zero_le_two) le_rfl
end
end LoggedLedger.BranchTops
