import Join.LedgerBound
import Join.ProgrammedTable
import Join.DigestFormat
/-! The validator's tests of groups and trees, as a test on one block. The facts that the ledger game assumes of accepted runs follow from it. -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par
variable {S : Sys} (F : Fmt S) {is : F.Is} (P : Par S.Hash)
/-- An item of a seal, with what the reader returned for it: bodies, or a head. -/
inductive Ent where
  | full (z : S.Occ × S.Body) (a : Option (S.Occ × S.Body))
  | head (r : S.Rec) (η : F.Head)
  | top (z : S.Occ × S.Body)
/-- A block. more is the verdict of all other tests: the seals, the other ledger tests, caps, coinbase, header. -/
structure Blk where
  forms : List P.Form
  mints : List (S.Hash × P.Hn × ℕ)
  ents : List (Ent F)
  more : Bool
variable {F P}
def Ent.shown : Ent F → List (S.Occ × S.Body)
  | .full z a => z :: a.toList
  | .head _ _ => []
  | .top z => [z]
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
  (Q δ : ℕ)
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  asks : p.Asks (fun q => ∀ id i x d cl, q.1 = .step id i x d cl → ¬ appr id → q.2 = none) Q
  prog : ∀ H, Programs ((p.tree fl fun _ => none).1.qlog H)
  sim : ∀ H, let o := ((p.tree fl fun _ => none).2 H).2
    (∀ (r : S.Rec) ρ a, appr r.id → ((r.q 0, some ρ), a) ∈ (p.tree fl fun _ => none).1.qlog H → ∃ z ∈ o.held, key z.1 = key r) ∧
    (∀ z ∈ o.lg, z.2.Ok) ∧ ∀ z ∈ o.held, (F.fit z.1.id (grp z.1) (z.2.τ 0) ∧ (z.1.st 0).d = S.D z.1.id 0 (z.2.τ 0)) ∧
      ∃ Y k r, o.Hon Y ∧ pc z.2.y = P.Lk k Y ∧ (Y, r) ∈ o.lg ∧ P.tid r.sd = msg z.1.hd
attribute [instance] Game.finGb
theorem Prog.Asks.mono {Q Md Ans Gb O : Type} {A A' : Q × Md → Prop} (h : ∀ q, A q → A' q) {p : Prog Q Md Ans Gb O} :
    ∀ {n}, p.Asks A n → p.Asks A' n := by
  induction p with
  | done => exact id
  | coin _ _ _ ih => exact fun x i => ih i (x i)
  | peek _ _ ih => exact fun x i => ih i (x i)
  | ask _ _ ih => exact fun x => ⟨h _ x.1, x.2.1, fun a => ih a (x.2.2 a)⟩
theorem placed_mono {l l' : List (S.Occ × S.Body)} (s : l ⊆ l') {o p} (h : Placed l o p) : Placed l' o p := by
  induction h with
  | top m => exact .top (s m)
  | kid c j _ ih => exact .kid c j ih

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
end LoggedLedger
