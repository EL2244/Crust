import Game.PrivacyGame
import Ledger.LeakOffBadTerms
import PrunedLedger.HidingMoves
/-! # The logged design, stage 1, solo, opaque memos, as a scheme of P-IND (ideal model). H is a random oracle on tags.
Blocks show ports in the place of names; rk, approvals, stubs, ν, tg, ce are fresh oracle names, mk is one call.
The box lists the group statements whose proofs A holds; A may record a group whose words it computed with H. -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
/-- what a block holds of a payment: core, ports, stubs. nfs q lists the values of input place q, by epoch. -/
structure Bun where
  (N : Nat) (v : Int) (info memo : List Nat) (r f chg : Nat) (bs cms rks xs : List Nat) (nfs : List (List Nat))
  deriving DecidableEq
abbrev Led := List (List Bun)
/-- epoch E, lag g, life A, largest value M; host: size N from (inputs, outputs), cap from (N, info, memo, w), floor₁, last
anchor from the r of Pay; public tests: form (Plan), typ (a proof type serves r), node (clear parts of a block) -/
structure Par where
  (E g A M : Nat) (size : Nat → Nat → Nat) (cap : Nat → List Nat → List Nat → Nat → Nat) (low : Nat → List Nat → List Nat → Nat)
  (lmax : Nat → Nat) (form : Nat → Int → List Nat → List Nat → Bool) (typ : Nat → Bool) (node : Led → Multiset Bun → Bool)
variable (P : Par) {U : Nat}
def Par.Ok : Prop := ∀ i o, 2 ≤ P.size i o ∧ i ≤ P.size i o ∧ o < P.size i o      -- all slots and the change fit
def span (r : Nat) : List Nat := List.range' (r / P.E) ((r + P.g + P.A - 1) / P.E + 1 - r / P.E)
inductive Key | B (g : Nat) | out (q : Nat) | rk (g : Nat) | chg | nf (q x : Nat) | fr (i : Nat) deriving DecidableEq
def bun (N : Nat) (v : Int) (info memo : List Nat) (r f : Nat) (wd : Key → Nat) : Bun :=
  ⟨N, v, info, memo, r, f, wd .chg, (List.range ((N + 1) / 2)).map (wd <| .B ·), (List.range (N - 1)).map (wd <| .out ·),
    (List.range ((N + 1) / 2)).map (wd <| .rk ·), (List.range (4 * ((N + 1) / 2))).map (wd <| .fr ·),
    (List.range N).map fun q => (span P r).map (wd <| .nf q ·)⟩
section
variable {W : Type} [NatCast W] (H : Hash W)
local notation:max "♯" n:max => ((n : Nat) : W)
def nk (sk : W) (k : Nat) : W := H .key [sk, ♯2, k]
def pk (sk : W) (k : Nat) : W := H .pk [H .ak [H .key [sk, ♯1, k], H .key [sk, ♯0]], H .nk [nk H sk k]]
structure In (W : Type) where (k : Nat) (rcm c : W)                 -- address number, blind, cm
def nf (sk : W) (x : In W) (f : Nat) : W := H .nf [H .mk [nk H sk x.k, x.rcm, x.c], f]
/-- a plan; ci, co are the coins that order inputs with dummies and outputs with fillers -/
structure Ent (W : Type) where
  (sk z : W) (ins : List (In W)) (outs : List (W × Nat)) (N w cap lmax : Nat) (v : Int) (info memo ci co : List Nat)
def coin (z : W) (role i : Nat) : W := H .co [z, role, i]
variable (e : Ent W)
def Ent.inAt (q : Nat) : Option (In W) := e.ins[(perm e.ci).getD q 0]?
def Ent.outAt (q : Nat) : W × Nat := e.outs[(perm e.co).getD q 0]?.getD (♯0, 0)   -- place q + 1
def Ent.body (g : Nat) : List W := [H .key [e.sk, ♯0], H .own [coin H e.z 3 0, pk H e.sk 0], e.w, e.cap, e.lmax, e.N, g] ++
  [2 * g, 2 * g + 1].map fun q => ((e.inAt q).map (·.c)).getD ♯0
def Ent.B (g : Nat) : W := H .acts (coin H e.z 5 g :: e.body H g)
def Ent.ψ (q : Nat) : W := H .pad (♯q :: (List.range ((e.N + 1) / 2)).map (e.B H))
def Ent.out (q : Nat) : Note W := ⟨(e.outAt q).1, (e.outAt q).2, e.ψ H (q + 1), coin H e.z 3 (q + 1)⟩
def Ent.change (f : Nat) : Note W := ⟨pk H e.sk 0, e.w - f, e.ψ H 0, coin H e.z 3 0⟩
def Ent.word (r f : Nat) : Key → W
  | .B g => e.B H g | .out q => ((e.out H q).tri H).cm H | .rk g => coin H e.z 4 g | .chg => ((e.change H f).tri H).cm H
  | .nf q x => (e.inAt q).elim (H .sp [coin H e.z 2 q, x]) (nf H e.sk · x) | .fr i => H .rng [e.z, r, f, i]
end
def leaves (b : List Bun) : List Nat := b.flatMap fun Y => Y.chg :: Y.cms
def dated (Y : Bun) : List (Nat × Nat) := Y.nfs.flatMap (span P Y.r).zip                 -- epoch, value
/-- block number i + 1 files the values of its own epoch -/
def files (i : Nat) (b : List Bun) : List (Nat × Nat) := (b.flatMap (dated P)).filter (·.1 = (i + P.g) / P.E)
def filed (L : Led) : List (Nat × Nat) := L.zipIdx.flatMap fun b => files P b.2 b.1
def blank (Y : Bun) : Bun := { Y with chg := 0, bs := [], cms := [], rks := [], xs := [], nfs := [] }
def Bun.group (Y : Bun) (g : Nat) : List Nat :=
  (Y.bs.drop g).take 1 ++ ((Y.chg :: Y.cms).drop (2 * g)).take 2 ++ ((Y.nfs.drop (2 * g)).take 2).flatten
abbrev Bun.Form (Y : Bun) : Prop := 2 ≤ Y.N ∧ Y.bs.length = (Y.N + 1) / 2 ∧ Y.cms.length + 1 = Y.N ∧ Y.nfs.length = Y.N
def recs (Y : Bun) : Multiset (Bun × Nat) := (List.range ((Y.N + 1) / 2)).map (Y, ·)
abbrev Proved (B : Multiset (Bun × Nat)) (Y : Bun) : Prop := Y.Form ∧ ∀ g < (Y.N + 1) / 2, (Y, g) ∈ B
abbrev Alive (L : Led) (Y : Bun) : Prop := (Y.r ≤ L.length ∧ L.length < Y.r + P.A) ∧ ∀ l ∈ Y.nfs, l.length = (span P Y.r).length
abbrev Fresh (L : Led) (b : List Bun) : Prop := (∀ z ∈ b.flatMap (dated P), z ∉ filed P L) ∧ (files P L.length b).Nodup
def valid (L : Led) (b : List Bun) (B : Multiset (Bun × Nat)) : Bool :=
  (∀ Y ∈ b, Proved B Y) ∧ (∀ Y ∈ b, Alive P L Y) ∧ Fresh P L b ∧ P.node L (b.map blank)
inductive Own | ask (c : Call) | free (Y : Bun) (g : Nat) (D : List Call)
structure Wal (U : Nat) where (a : Fin U) (n : Nat) (plans : List (Nat × Ent Nat))
abbrev sig (U : Nat) : Sig := ⟨Fin U, K Tag Nat, Multiset (Bun × Nat), Wal U, Nat, List Nat, Bun, Bun, Note Nat,
  Unit, Unit, List Bun, Multiset Bun, Own, Nat × Multiset (Bun × Nat)⟩
abbrev Ho (ω : K Tag Nat → Nat) : Hash Nat := fun t a => ω (.call t a)
def Wal.idx (ω : K Tag Nat → Nat) (w : Wal U) (a : Nat) : Nat :=
  ((List.range (w.n + 1)).map (pk (Ho ω) (ω (.atom (2 * w.a))))).idxOf a
def made (H : Hash Nat) (e : Ent Nat) (y : Ver) : Made (sig U) :=
  ⟨bun P e.N e.v e.info e.memo y.r y.f (e.word H y.r y.f),
    (List.range e.outs.length).map fun k => e.out H ((perm e.co).idxOf k), pk H e.sk 0, e.change H y.f⟩
/-- Release: a type, and the relation read on L: inputs are leaves under r, not filed in an epoch before that of r -/
def release (H : Hash Nat) (e : Ent Nat) (y : Ver) (L : Led) : Option (Sent (sig U)) :=
  if (P.typ y.r ∧ y.r ≤ e.lmax ∧ y.f ≤ e.cap) ∧ y.r ≤ L.length ∧ ∀ x ∈ e.ins,
    x.c ∈ (L.take y.r).flatMap leaves ∧ ∀ a ∈ filed P L, a.1 < y.r / P.E → a.2 ≠ nf H e.sk x a.1
  then some ⟨[], some (made P H e y)⟩ else none
def scheme : Scheme (sig U) where
  box := 0
  new _ _ a := ⟨a, 0, []⟩
  addr ω _ _ ws B := (ws.head?.map fun w => pk (Ho ω) (ω (.atom (2 * w.1.a))) (w.1.n + 1),
    ws.map fun w => { w.1 with n := w.1.n + 1 }, B)
  wake _ _ _ _ B := (some ⟨[], none⟩, [], B)
  pay y p ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let H := Ho ω; let z := ω (.atom (2 * t + 1)); let N := P.size p.ins.length p.outs.length
    let g := ((p.ins.map (·.2.v)).sum : Nat) - ((p.outs.map (·.2)).sum : Nat) - p.v     -- w = rest + f
    let e : Ent Nat := ⟨ω (.atom (2 * w.1.a)), z, p.ins.map fun x => ⟨w.1.idx ω x.1, x.2.rcm, (x.2.tri H).cm H⟩, p.outs,
      N, g.toNat, P.cap N p.info p.memo g.toNat, P.lmax y.r, p.v, p.info, p.memo,
      (List.range N).map (coin H z 0), (List.range (N - 1)).map (coin H z 1)⟩
    if ((∀ c ∈ ws, c.1.a = w.1.a) ∧ (P.low N p.info p.memo ≤ e.cap ∧ e.cap ≤ e.w) ∧ (∀ x ∈ p.outs, x.2 ≤ P.M) ∧
      P.form N p.v p.info p.memo) ∧ 0 ≤ g ∧ g ≤ P.M                            -- Plan; it is kept if Release fails
    then (release P H e y L, [{ w.1 with plans := (y.u, e) :: w.1.plans }], B)
    else (none, [{ w.1 with plans := w.1.plans.filter (·.1 ≠ y.u) }], B)
  redo y ω _ L ws B := ((ws.head?.bind (·.1.plans.lookup y.u)).bind (release P (Ho ω) · y L), [], B)
  take x ω _ L ws B := (ws.head?.bind fun w => let c := (x.2.tri (Ho ω)).cm (Ho ω)
    if w.1.idx ω x.1 ≤ w.1.n ∧ x.2.pk = x.1 ∧ x.2.v ≤ P.M ∧ c ∈ L.flatMap leaves ∧
      ∀ y ∈ w.2, (y.1, (y.2.tri (Ho ω)).cm (Ho ω)) ≠ (x.1, c)                   -- cm is new at this address
    then some (x.2.v, L.findIdx (c ∈ leaves ·) + 1) else none, [], B)
  ask _ _ _ _ _ _ _ B := (none, [], B)
  hear _ _ _ _ _ _ B := (some (⟨[], none⟩, false), [], B)
  serve _ _ _ _ _ B := (none, [], B)
  build k l _ _ L _ B := let b : List Bun := l.map (·.elim id id); let B' := (l.map (·.elim 0 recs)).sum + B
    if k = .block ∧ (∀ Y ∈ l.filterMap Sum.getLeft?, Proved B Y) ∧ valid P L b B'   -- a block, up to order
    then (some b, [], B') else (none, [], B)
  valid b _ L B := valid P L b B
  has b Y _ _ _ := Y ∈ b
  hand Y B := (Y, recs Y + B)
  call c ω _ B := match c with
    | .ask c => ((c.val (Ho ω), B), B)
    | .free Y g D => let B := if Y.group g ⊆ D.map (·.val (Ho ω)) then (Y, g) ::ₘ B else B; ((0, B), B)

/-! ## The further clauses; E is the epoch of the game -/
def sizeOf (p : Side (sig U)) : Nat := P.size p.ins.length p.outs.length
section
variable (K : Book (sig U)) (p : Side (sig U))
def capOf : Nat := P.cap (sizeOf P p) p.info p.memo (p.rest K 0).toNat
abbrev Owns : Prop := ∀ a ∈ K.owners p.ins, a = p.w
abbrev Caps : Prop := P.low (sizeOf P p) p.info p.memo ≤ capOf P K p ∧ capOf P K p ≤ (p.rest K 0).toNat
abbrev Timely (y : Ver) : Prop := P.typ y.r ∧ (∀ z ∈ K.vers.find? fun z : Ver => z.u = y.u, y.r ≤ P.lmax z.r) ∧
  ∀ p ∈ K.pays.lookup y.u, y.f ≤ (p.rest K 0).toNat → y.f ≤ capOf P K p
end
def tri (y : Ver) : Frm := ⟨y.u, y.r, y.f⟩                                    -- a triple has r in the place of e
/-- the history on triples: those booked on both sides whose form is shown, with the new query counted -/
def tris (E : Nat) (C : Pub (sig U)) (q : Query (sig U)) : Hist (sig U) := { C.add E q with
  forms := ((C.pre false q).vers.map tri).filter fun y =>
    y ∈ (C.pre true q).vers.map tri ∧ ⟨y.u, y.e / E, y.f⟩ ∈ (C.add E q).forms }
abbrev Long (H : Hist (sig U)) (β : Bij) : Prop := ∀ y ∈ H.forms, ∀ z ∈ H.forms,
  (∃ x ∈ span P y.e, x ∈ span P z.e) → ∀ p ∈ H.pays.lookup y.u, ∀ p' ∈ H.pays.lookup z.u,
  ∀ j < (p false).slots.length, ∀ j' < (p' false).slots.length, ((p false).name y.u j = (p' false).name z.u j' ↔
    (p true).name y.u (β y.u j) = (p' true).name z.u (β z.u j'))
abbrev timely (d : Bool) (C : Pub (sig U)) (q : Query (sig U)) : Prop := ∀ y ∈ C.vers d q, Timely P (C.pre d q) y
/-- for each u seen or named: 0 One owner, 1 Floor (and cap), 3 Size; 2 the versions named pass the tests of Release
on both sides or neither; 5 Long window (J2 on triples and spans) -/
def onShow (c : List Nat) (E : Nat) (C : Pub (sig U)) (q : Query (sig U)) (β : Bij) : Bool :=
  (∀ p ∈ (C.add E q).pays, (0 ∈ c → (Owns (C.K false) (p.2 false) ↔ Owns (C.K true) (p.2 true))) ∧
    (1 ∈ c → (Caps P (C.K false) (p.2 false) ↔ Caps P (C.K true) (p.2 true))) ∧
    (3 ∈ c → sizeOf P (p.2 false) = sizeOf P (p.2 true))) ∧ (5 ∈ c → Long P (tris E C q) β) ∧
  (2 ∈ c → (timely P false C q ↔ timely P true C q))
/-- the clauses named in c; 4 Same anchor; 6 Year 40 (a proof type serves the anchor) -/
def Xs (c : List Nat) (E : Nat) (C : Pub (sig U)) (q : Query (sig U)) : Bool := match q with
  | .seen i β => (i false).ver 0 = none ∨ onShow P c E C q β
  | .build k _ β => k = .merged ∨ onShow P c E C q β ∧ (4 ∈ c → k = .block →
      ((C.vers false q).map fun y => (y.u, y.r, y.f)).Perm ((C.vers true q).map fun y => (y.u, y.r, y.f))) ∧
      (6 ∈ c → k = .none → ∀ d, ∀ y ∈ C.vers d q, P.typ y.r)
  | _ => true
def X (E : Nat) : Pub (sig U) → Query (sig U) → Bool := Xs P [0, 1, 2, 3, 4, 5] E
/-- the plain wallet: N = max(n + 1, 2), cap = w, no typed r passes the last anchor -/
def Par.Plain : Prop := (∀ i o, P.size i o = max (i + o + 1) 2) ∧ (∀ N i m w, P.cap N i m w = w) ∧ ∀ r r', P.typ r → r ≤ P.lmax r'
end PrivacyGame.Logged
