import InBand.PrivacyGame
import Mathlib.Logic.Equiv.List
import Ledger.LeakOffBadTerms
import PrunedLedger.HidingMoves
/-! # The logged design, stage 1, solo, in band, as a scheme of P-IND (ideal model). H is a random oracle on tags.
Encryption is ideal: a part is H(rcm, ek, v, text, pk); a table that A does not see lists the parts handed out or asked for.
Blocks show ports in the place of names; rk, approvals, stubs, ν, tg, ce are fresh oracle names, mk is one call.
The box lists the group statements whose proofs A holds; A may record a group whose words it computed with H. -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
/-- what a block holds of a payment: core, ports, stubs. nfs q lists the values of input place q, by epoch;
p0 is part 0, pts q the part of output place q + 1. -/
structure Bun where
  (N : Nat) (v : Int) (info memo : List Nat) (r f chg p0 : Nat) (bs cms pts rks xs : List Nat) (nfs : List (List Nat))
  deriving DecidableEq
abbrev Led := List (List Bun)
/-- epoch E, lag g, life A, largest value M; host: size N from (inputs, outputs, k), cap from (N, info, memo, w), floor₁, last
anchor from the r of Pay; public tests: form (Plan), typ (a proof type serves r), node (clear parts of a block),
shw (the device shows a text) -/
structure Par where
  (E g A M : Nat) (size : Nat → Nat → Nat → Nat) (cap : Nat → List Nat → List Nat → Nat → Nat) (low : Nat → List Nat → List Nat → Nat)
  (lmax : Nat → Nat) (form : Nat → Int → List Nat → List Nat → Bool) (typ shw : Nat → Bool) (node : Led → Multiset Bun → Bool)
variable (P : Par) {U : Nat}
def Par.Ok : Prop := ∀ i o k, o ≤ k → 2 ≤ P.size i o k ∧ i ≤ P.size i o k ∧ o < P.size i o k   -- slots and change fit
def span (r : Nat) : List Nat := List.range' (r / P.E) ((r + P.g + P.A - 1) / P.E + 1 - r / P.E)
inductive Key | B (g : Nat) | out (q : Nat) | rk (g : Nat) | chg | nf (q x : Nat) | fr (i : Nat) | pt (q : Nat)
  deriving DecidableEq
def bun (N : Nat) (v : Int) (info memo : List Nat) (r f : Nat) (wd : Key → Nat) : Bun :=
  ⟨N, v, info, memo, r, f, wd .chg, wd (.rk N), (List.range ((N + 1) / 2)).map (wd <| .B ·),
    (List.range (N - 1)).map (wd <| .out ·), (List.range (N - 1)).map (wd <| .pt ·), (List.range ((N + 1) / 2)).map (wd <| .rk ·), (List.range (4 * ((N + 1) / 2))).map (wd <| .fr ·),
    (List.range N).map fun q => (span P r).map (wd <| .nf q ·)⟩
section
variable {W : Type} [NatCast W] (H : Hash W)
local notation:max "♯" n:max => ((n : Nat) : W)
def nk (sk : W) (k : Nat) : W := H .key [sk, ♯2, k]
def pk (sk : W) (k : Nat) : W := H .pk [H .ak [H .key [sk, ♯1, k], H .key [sk, ♯0]], H .nk [nk H sk k]]
def sel (sk : W) (k : Nat) : W := H .link [sk, k]                   -- picks the key of address k
def ek (sk : W) (i : Nat) : W := H .rk [H .key [sk, ♯3, i]]         -- key number i
structure Out (W : Type) where (pk ek : W) (v txt : Nat)
/-- a place (the B words of a bundle, an output number); an open opening and the rest add note and text -/
structure Opn (W : Type) where (id : List W) (q : Nat) (full : Option (Note W × Nat))
structure In (W : Type) where (k : Nat) (rcm c : W)                 -- address number, blind, cm
def nf (sk : W) (x : In W) (f : Nat) : W := H .nf [H .mk [nk H sk x.k, x.rcm, x.c], f]
/-- a plan; ci, co are the coins that order inputs with dummies and outputs with fillers -/
structure Ent (W : Type) where
  (sk z : W) (ins : List (In W)) (outs : List (Out W)) (N w cap lmax : Nat) (v : Int) (info memo ci co : List Nat)
def coin (z : W) (role i : Nat) : W := H .co [z, role, i]
variable (e : Ent W)
def Ent.inAt (q : Nat) : Option (In W) := e.ins[(perm e.ci).getD q 0]?
def Ent.outAt (q : Nat) : Out W := e.outs[(perm e.co).getD q 0]?.getD ⟨♯0, ♯0, 0, 0⟩   -- place q + 1
def Ent.body (g : Nat) : List W := [H .key [e.sk, ♯0], H .own [coin H e.z 3 0, pk H e.sk 0], e.w, e.cap, e.lmax, e.N, g] ++
  [2 * g, 2 * g + 1].map fun q => ((e.inAt q).map (·.c)).getD ♯0
def Ent.B (g : Nat) : W := H .acts (coin H e.z 5 g :: e.body H g)
def Ent.id : List W := (List.range ((e.N + 1) / 2)).map (e.B H)
def Ent.ψ (q : Nat) : W := H .pad (♯q :: e.id H)
def Ent.cell (q : Nat) : List W := [coin H e.z 3 (q + 1), (e.outAt q).ek, (e.outAt q).v, (e.outAt q).txt, (e.outAt q).pk]
def Ent.out (q : Nat) : Note W := ⟨(e.outAt q).pk, (e.outAt q).v, e.ψ H (q + 1), coin H e.z 3 (q + 1)⟩
def Ent.change (f : Nat) : Note W := ⟨pk H e.sk 0, e.w - f, e.ψ H 0, coin H e.z 3 0⟩
def Ent.word (r f : Nat) : Key → W
  | .B g => e.B H g | .out q => ((e.out H q).tri H).cm H | .rk g => coin H e.z 4 g | .chg => ((e.change H f).tri H).cm H
  | .nf q x => (e.inAt q).elim (H .sp [coin H e.z 2 q, x]) (nf H e.sk · x) | .fr i => H .rng [e.z, r, f, i]
  | .pt q => H .msg (e.cell H q)
end
def leaves (b : List Bun) : List Nat := b.flatMap fun Y => Y.chg :: Y.cms
def dated (Y : Bun) : List (Nat × Nat) := Y.nfs.flatMap (span P Y.r).zip                 -- epoch, value
/-- block number i + 1 files the values of its own epoch -/
def files (i : Nat) (b : List Bun) : List (Nat × Nat) := (b.flatMap (dated P)).filter (·.1 = (i + P.g) / P.E)
def filed (L : Led) : List (Nat × Nat) := L.zipIdx.flatMap fun b => files P b.2 b.1
def blank (Y : Bun) : Bun := { Y with chg := 0, p0 := 0, bs := [], cms := [], pts := [], rks := [], xs := [], nfs := [] }
def Bun.group (Y : Bun) (g : Nat) : List Nat :=
  (Y.bs.drop g).take 1 ++ ((Y.chg :: Y.cms).drop (2 * g)).take 2 ++ ((Y.nfs.drop (2 * g)).take 2).flatten
abbrev Bun.Form (Y : Bun) : Prop := 2 ≤ Y.N ∧ Y.bs.length = (Y.N + 1) / 2 ∧ Y.cms.length + 1 = Y.N ∧ Y.nfs.length = Y.N
def recs (Y : Bun) : Multiset (Bun × Nat) := (List.range ((Y.N + 1) / 2)).map (Y, ·)
abbrev Proved (B : Multiset (Bun × Nat)) (Y : Bun) : Prop := Y.Form ∧ ∀ g < (Y.N + 1) / 2, (Y, g) ∈ B
abbrev Alive (L : Led) (Y : Bun) : Prop := (Y.r ≤ L.length ∧ L.length < Y.r + P.A) ∧ ∀ l ∈ Y.nfs, l.length = (span P Y.r).length
abbrev Fresh (L : Led) (b : List Bun) : Prop := (∀ z ∈ b.flatMap (dated P), z ∉ filed P L) ∧ (files P L.length b).Nodup
def valid (L : Led) (b : List Bun) (B : Multiset (Bun × Nat)) : Bool :=
  (∀ Y ∈ b, Proved B Y) ∧ (∀ Y ∈ b, Alive P L Y) ∧ Fresh P L b ∧ P.node L (b.map blank)
inductive Own | ask (c : Call) | free (Y : Bun) (g : Nat) (D : List Call) | dec (d c : Nat)
/-- what the holder of key k reads in a part: 0, or 1 + the code of its plaintext; 0 is no key -/
def rd (k : Nat) (g : Option (List Nat)) : Nat := (g.filter (·[1]? = some k ∧ k ≠ 0)).elim 0 (Encodable.encode · + 1)
structure Wal (U : Nat) where (a : Fin U) (n : Nat) (plans : List (Nat × Ent Nat))
abbrev Tab := List (Nat × List Nat)
structure Ad where (pk ek : Nat) deriving DecidableEq
abbrev sig (U : Nat) : Sig := ⟨Fin U, K Tag Nat, Multiset (Bun × Nat) × Tab, Wal U, Ad, List Nat, Bun × Tab, Bun, Opn Nat,
  Unit, Unit, List Bun, Multiset Bun, Own, Nat × Multiset (Bun × Nat)⟩
abbrev Ho (ω : K Tag Nat → Nat) : Hash Nat := fun t a => ω (.call t a)
def adr (H : Hash Nat) (sk k : Nat) : Ad := ⟨pk H sk k, ek H sk (sel H sk k % 8)⟩      -- one of eight keys
def Wal.idx (ω : K Tag Nat → Nat) (w : Wal U) (a : Ad) : Nat :=
  ((List.range (w.n + 1)).map (adr (Ho ω) (ω (.atom (2 * w.a))))).idxOf a
def cellAt (L : Led) (x : Opn Nat) : Option (Bun × Nat) := (L.flatten.find? (·.bs = x.id)).bind fun Y => Y.pts[x.q]?.map (Y, ·)
/-- the trial at a place under the key of a: the part opens to (rcm, v), names a, and the cm of the place fits -/
def trial (H : Hash Nat) (a : Ad) (x : Opn Nat) (Y : Bun) (l : List Nat) : Option (Note Nat) :=
  let N : Note Nat := ⟨a.1, l.getD 2 0, H .pad ((x.q + 1) :: x.id), l.getD 0 0⟩
  if l.length = 5 ∧ ⟨l.getD 4 0, l.getD 1 0⟩ = a ∧ Y.cms[x.q]? = some ((N.tri H).cm H) then some N else none
def noteAt (H : Hash Nat) (L : Led) (B : Tab) (k : Nat) (x : Ad × Opn Nat) : Option (Note Nat) :=
  if k = 0 then x.2.full.map (·.1) else (cellAt L x.2).bind fun y => (B.lookup y.2).bind (trial H x.1 x.2 y.1)
def tabled (H : Hash Nat) (D : List Call) : Tab := (D.filter (·.1 = .msg)).map fun c => (c.val H, c.2)
def made (H : Hash Nat) (e : Ent Nat) (y : Ver) : Made (sig U) :=
  ⟨(bun P e.N e.v e.info e.memo y.r y.f (e.word H y.r y.f), (List.range (e.N - 1)).map fun q => (H .msg (e.cell H q), e.cell H q)),
    (List.range e.outs.length).map fun k => let q := (perm e.co).idxOf k; ⟨e.id H, q, some (e.out H q, (e.outAt q).txt)⟩,
    (List.range e.outs.length).map fun k => ⟨e.id H, (perm e.co).idxOf k, none⟩,
    adr H e.sk 0, ⟨e.id H, 0, some (e.change H y.f, 0)⟩⟩
/-- Release: a type, and the relation read on L: inputs are leaves under r, not filed in an epoch before that of r -/
def release (H : Hash Nat) (e : Ent Nat) (y : Ver) (L : Led) : Option (Sent (sig U)) :=
  if (P.typ y.r ∧ y.r ≤ e.lmax ∧ y.f ≤ e.cap) ∧ y.r ≤ L.length ∧ ∀ x ∈ e.ins,
    x.c ∈ (L.take y.r).flatMap leaves ∧ ∀ a ∈ filed P L, a.1 < y.r / P.E → a.2 ≠ nf H e.sk x a.1
  then some ⟨[], some (made P H e y)⟩ else none
def scheme : Scheme (sig U) where
  box := (0, [])
  new _ _ a := ⟨a, 0, []⟩
  addr ω _ _ ws B := (ws.head?.map fun w => adr (Ho ω) (ω (.atom (2 * w.1.a))) (w.1.n + 1),
    ws.map fun w => { w.1 with n := w.1.n + 1 }, B)
  wake _ _ _ _ B := (some ⟨[], none⟩, [], B)
  pay y p ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let H := Ho ω; let z := ω (.atom (2 * t + 1)); let N := P.size p.ins.length p.outs.length p.memo.length
    let i := p.ins.map fun x => (w.1.idx ω x.1, (noteAt H L B.2 (w.1.idx ω x.1) x).getD .zero)
    let g := ((i.map (·.2.v)).sum : Nat) - ((p.outs.map (·.2)).sum : Nat) - p.v     -- w = rest + f
    let e : Ent Nat := ⟨ω (.atom (2 * w.1.a)), z, i.map fun x => ⟨x.1, x.2.rcm, (x.2.tri H).cm H⟩,
      (p.outs.zip p.txts).map fun o => ⟨o.1.1.1, o.1.1.2, o.1.2, o.2⟩, N, g.toNat, P.cap N p.info p.memo g.toNat, P.lmax y.r, p.v, p.info, p.memo,
      (List.range N).map (coin H z 0), (List.range (N - 1)).map (coin H z 1)⟩
    if ((∀ c ∈ ws, c.1.a = w.1.a) ∧ (P.low N p.info p.memo ≤ e.cap ∧ e.cap ≤ e.w) ∧ (∀ x ∈ p.outs, x.2 ≤ P.M) ∧
      P.form N p.v p.info p.memo ∧ ∀ x ∈ p.txts, P.shw x) ∧ 0 ≤ g ∧ g ≤ P.M ∧ p.outs.length < N   -- Plan; kept if Release fails
    then (release P H e y L, [{ w.1 with plans := (y.u, e) :: w.1.plans }], B)
    else (none, [{ w.1 with plans := w.1.plans.filter (·.1 ≠ y.u) }], B)
  redo y ω _ L ws B := ((ws.head?.bind (·.1.plans.lookup y.u)).bind (release P (Ho ω) · y L), [], B)
  take x ω _ L ws B := (ws.head?.bind fun w => let k := w.1.idx ω x.1; (noteAt (Ho ω) L B.2 k x).bind fun N =>
    let c := (N.tri (Ho ω)).cm (Ho ω)
    if k ≤ w.1.n ∧ N.pk = x.1.1 ∧ N.v ≤ P.M ∧ c ∈ L.flatMap leaves ∧             -- cm is new at this address
      ∀ y ∈ w.2, y.1 = x.1 → ∀ N' ∈ noteAt (Ho ω) L B.2 k y, (N'.tri (Ho ω)).cm (Ho ω) ≠ c
    then some (N.v, L.findIdx (c ∈ leaves ·) + 1) else none, [], B)
  ask _ _ _ _ _ _ _ B := (none, [], B)
  hear _ _ _ _ _ _ B := (some (⟨[], none⟩, false), [], B)
  serve _ _ _ _ _ B := (none, [], B)
  build k l _ _ L _ B := let b : List Bun := l.map (·.elim id (·.1)); let B' := (l.map (·.elim 0 (recs ·.1))).sum + B.1
    if k = .block ∧ (∀ Y ∈ l.filterMap Sum.getLeft?, Proved B.1 Y) ∧ valid P L b B'   -- a block, up to order
    then (some b, [], B', B.2 ++ (l.map (·.elim (fun _ => []) (·.2))).flatten) else (none, [], B)
  valid b _ L B := valid P L b B.1
  has b Y _ _ _ := Y.1 ∈ b
  hand Y B := (Y.1, recs Y.1 + B.1, B.2 ++ Y.2)
  call c ω _ B := match c with
    | .ask c => ((c.val (Ho ω), B.1), B.1, B.2 ++ tabled (Ho ω) [c])
    | .dec d c => ((rd (Ho ω .rk [d]) (B.2.lookup c), B.1), B)               -- d opens the parts under H(d)
    | .free Y g D => let B' := if Y.group g ⊆ D.map (·.val (Ho ω)) then (Y, g) ::ₘ B.1 else B.1
      ((0, B'), B', B.2 ++ tabled (Ho ω) D)

/-! ## The further clauses; E is the epoch of the game -/
def sizeOf (p : Side (sig U)) : Nat := P.size p.ins.length p.outs.length p.memo.length
section
variable (K : Book (sig U)) (p : Side (sig U))
def capOf : Nat := P.cap (sizeOf P p) p.info p.memo (p.rest K 0).toNat
abbrev Owns : Prop := ∀ a ∈ K.owners p.ins, a = p.w
abbrev Caps : Prop := P.low (sizeOf P p) p.info p.memo ≤ capOf P K p ∧ capOf P K p ≤ (p.rest K 0).toNat
abbrev Shows : Prop := ∀ o ∈ p.outs, P.shw (p.txt o.1)
def seenW : List (Fin U) := (K.adr.filter (·.1.isLeft)).map (·.2)            -- the owners of the seen addresses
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
/-- for each u seen or named: 0 One owner, 1 Floor (and cap), 3 Size, 8 Text; 2 the versions named pass the tests of Release
on both sides or neither; 5 Long window (J2 on triples and spans) -/
def onShow (c : List Nat) (E : Nat) (C : Pub (sig U)) (q : Query (sig U)) (β : Bij) : Bool :=
  (∀ p ∈ (C.add E q).pays, (0 ∈ c → (Owns (C.K false) (p.2 false) ↔ Owns (C.K true) (p.2 true))) ∧
    (1 ∈ c → (Caps P (C.K false) (p.2 false) ↔ Caps P (C.K true) (p.2 true))) ∧
    (3 ∈ c → (p.2 false).memo = (p.2 true).memo → sizeOf P (p.2 false) = sizeOf P (p.2 true)) ∧
    (8 ∈ c → (Shows P (p.2 false) ↔ Shows P (p.2 true)))) ∧ (5 ∈ c → Long P (tris E C q) β) ∧
  (2 ∈ c → (timely P false C q ↔ timely P true C q))
def Shared (C : Pub (sig U)) : Ins (sig U) → Ins (sig U) → Bool
  | .addr w, .addr w' => ∀ x ∈ (seenW (C.K false)).zip (seenW (C.K true)), (x.1 = w ↔ x.2 = w') | _, _ => true
/-- the clauses named in c; 4 Same anchor; 6 Year 40 (a proof type serves the anchor); 7 Shared keys; 9 the game's own bound on k -/
def Xs (c : List Nat) (E : Nat) (C : Pub (sig U)) (q : Query (sig U)) : Bool := match q with
  | .seen i β => ((9 ∈ c → inBand q) ∧ (7 ∈ c → Shared C (i false) (i true))) ∧ ((i false).ver 0 = none ∨ onShow P c E C q β)
  | .unseen .. => 9 ∈ c → inBand q
  | .build k _ β => k = .merged ∨ onShow P c E C q β ∧ (4 ∈ c → k = .block →
      ((C.vers false q).map fun y => (y.u, y.r, y.f)).Perm ((C.vers true q).map fun y => (y.u, y.r, y.f))) ∧
      (6 ∈ c → k = .none → ∀ d, ∀ y ∈ C.vers d q, P.typ y.r)
  | _ => true
def X (E : Nat) : Pub (sig U) → Query (sig U) → Bool := Xs P [0, 1, 2, 3, 4, 5, 7, 8, 9] E
/-- the plain wallet: N = max(n, k + 1, 2), cap = w, no typed r passes the last anchor -/
def Par.Plain : Prop := (∀ i o k, P.size i o k = max (max (i + o) (k + 1)) 2) ∧ (∀ N i m w, P.cap N i m w = w) ∧ ∀ r r', P.typ r → r ≤ P.lmax r'
end PrivacyGame.Logged
