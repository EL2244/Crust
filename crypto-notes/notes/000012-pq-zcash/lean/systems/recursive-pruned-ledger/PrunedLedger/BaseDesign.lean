import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Cast.Defs
/-! The ledger. Words are naturals. Honest code is generic in the type W of
words (numbers enter by the cast), so that the hiding game can run it on terms. -/
namespace PrunedLedger
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000

/-! ## Hashes, breaks, trees -/
inductive Tag | key | ak | nk | pk | own | cm | mk | nf | sp | out | cell | rk | link | acts | fee
  | tx | pub | gap | an | nd | hn | pad | rho | msg | rng | co
  | spn | iv | is | jn | ls | it | cr | ct | un | sv | svc | mint | acc | kid | tk | pol | hv | mem | lf | vr | spr | ok
  | g | cc | ot | lb | dl | dr | nm | prf | lz | eta | memo | shr deriving DecidableEq, Repr
abbrev Hash (W : Type) := Tag → List W → W
abbrev Call := Tag × List Nat
def Call.val (H : Hash Nat) (c : Call) : Nat := H c.1 c.2
def Clean (H : Hash Nat) (D : List Call) : Prop :=
  (∀ c ∈ D, ∀ c' ∈ D, c.val H = c'.val H → c = c') ∧ ∀ c ∈ D, c.val H ≠ 0
/-- two calls that collide, or a first call with value 0 -/
abbrev Break (H : Hash Nat) (b : Call × Call) : Prop :=
  (b.1 ≠ b.2 ∧ b.1.val H = b.2.val H) ∨ b.1.val H = 0
def finder (H : Hash Nat) (D : List Call) : Option (Call × Call) :=
  (D.flatMap fun c => D.map fun c' => (c, c')).find? (Break H ·)
def UpTo (H : Hash Nat) (D : List Call) (claim : Prop) : Prop :=
  claim ∨ ∃ b, finder H D = some b ∧ Break H b

structure Params where (C M nmax E L ν K d d' : Nat)
structure Params.Ok (P : Params) : Prop where
  C : 0 < P.C
  M : (P.nmax + 2) * P.M < 2 ^ 64
  L : P.L < P.E
  ν : P.nmax < P.ν
  cap : P.E * P.ν < 2 ^ P.d
  d : 1 ≤ P.d
  d' : 1 ≤ P.d'

def tree (h : List Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | d + 1, x :: l => h [tree h d ((x :: l).take (2 ^ d)), tree h d ((x :: l).drop (2 ^ d))]
def forest (P : Params) (h : List Nat → Nat) (ls : List (List Nat)) : Nat :=
  tree h P.d' (ls.map (tree h P.d))
abbrev Path := List (Bool × Nat)
def side (x : Nat) (s : Bool × Nat) : List Nat := if s.1 then [s.2, x] else [x, s.2]
def climb (h : List Nat → Nat) (x : Nat) (π : Path) : Nat := π.foldl (fun x s => h (side x s)) x
def spell : Path → Nat | [] => 0 | s :: π => s.1.toNat + 2 * spell π
def index (P : Params) (π : Path) : Nat := spell (π.drop P.d)
abbrev Climbs (P : Params) (h : List Nat → Nat) (x : Nat) (π : Path) (root : Nat) : Prop :=
  π.length = P.d + P.d' ∧ climb h x π = root

/-! ## Keys, notes, cells -/
section generic
variable {W : Type} [NatCast W] (P : Params) (H : Hash W)
local notation:max "♯" n:max => ((n : Nat) : W)

structure Scheme (W : Type) where
  pub : W → W
  sign : W → W → W
  ver : W → W → W → Bool
def Scheme.Correct (S : Scheme W) : Prop := ∀ r m, S.ver (S.pub r) m (S.sign r m) = true
/-- what the host derives from avk and vr -/
structure Keys (W : Type) where
  (avk hk : W) (β nk : Nat → W)
  /-- recursive design, wide quorums: λ and the places of the signers, by the first word of text and ext -/
  (bd : List Nat → Option (Nat × List Nat))
def sigKey (sk : W) : W := H .key [sk, ♯5]
def keys (S : Scheme W) (sk : W) : Keys W :=
  let vr := H .key [sk, ♯4]
  ⟨S.pub (sigKey H sk), H .key [vr, ♯3], fun k => H .key [vr, ♯1, k], fun k => H .key [vr, ♯2, k], fun _ => none⟩

structure Tri (W : Type) where (κ ψ : W) (v : Nat) deriving DecidableEq
structure Note (W : Type) where (pk : W) (v : Nat) (ψ rcm : W) deriving DecidableEq
structure Full (W : Type) where (ak nk : W) (v : Nat) (ψ rcm : W) deriving DecidableEq
def Tri.cm (t : Tri W) : W := H .cm [t.κ, t.ψ, t.v]
def Note.tri (N : Note W) : Tri W := ⟨H .own [N.rcm, N.pk], N.ψ, N.v⟩
def Full.pk (N : Full W) : W := H .pk [N.ak, H .nk [N.nk]]
def Full.note (N : Full W) : Note W := ⟨N.pk H, N.v, N.ψ, N.rcm⟩
def Full.tri (N : Full W) : Tri W := (N.note H).tri H
def Full.cm (N : Full W) : W := (N.tri H).cm H
def Full.mk' (N : Full W) : W := H .mk [N.nk, N.ak, N.rcm, N.ψ]
def Full.nf (N : Full W) (f : Nat) : W := H .nf [N.mk' H, f]
def Full.Of (N : Full W) (avk β : W) : Prop := N.ak = H .ak [avk, β]
def Keys.full (K : Keys W) (k : Nat) (N : Note W) : Full W :=
  ⟨H .ak [K.avk, K.β k], K.nk k, N.v, N.ψ, N.rcm⟩

def alpha (spend : Bool) (θ cm : W) : W := H (if spend then .sp else .out) [θ, cm]
def bArgs (αs : List W) (αstar : W) : List W := αs ++ List.replicate (P.C - αs.length) ♯0 ++ [αstar]
structure Opening (W : Type) where (rk B ρ : W) (σ o eb : Nat) deriving DecidableEq, Inhabited
def Opening.rest (x : Opening W) : W := H .link [x.B, x.ρ, x.σ, x.o, x.eb]
def Opening.desc (x : Opening W) : W := H .cell [x.rk, x.rest H]

structure Eff (W : Type) where (n : Nat) (vb : Int) (id : Nat) (ext memo : List Nat) (A : List W)
  deriving DecidableEq
def nats (l : List Nat) : List W := ♯(l.length) :: l.map (↑)
def Eff.args (x : Eff W) : List W :=
  [♯x.n, ♯x.vb.toNat, ♯(-x.vb).toNat, ♯x.id] ++ nats x.ext ++ nats x.memo ++ x.A
def Eff.tx (x : Eff W) : W := H .tx x.args
def Eff.c (x : Eff W) : Nat := x.A.length
def Eff.a (x : Eff W) (j : Nat) : W := x.A.getD j ♯0
def msg (tx : W) (lo hi : Nat) : W := H .msg [tx, lo, hi]

/-- a used position of a witness of V, with its ak -/
inductive Act (W : Type) | spend (N : Full W) (θ : W) | out (ak : W) (v : Nat) (θ κ s : W)
  deriving DecidableEq
def Act.isSpend : Act W → Bool | .spend .. => true | .out .. => false
def Act.ak : Act W → W | .spend N _ => N.ak | .out ak .. => ak
def Act.θ : Act W → W | .spend _ θ => θ | .out _ _ θ .. => θ
def Act.tri (ρ : W) : Act W → Tri W
  | .spend N _ => N.tri H | .out _ v _ κ s => ⟨κ, H .pad [ρ, s], v⟩
def Act.v : Act W → Nat | .spend N _ => N.v | .out _ v .. => v
def Act.net (a : Act W) : Int := if a.isSpend then a.v else -a.v
def Act.pair (ρ : W) (e : Nat) : Act W → W × W
  | .spend N _ => (N.nf H e, N.nf H (e + 1))
  | a => ((a.tri H ρ).cm H, (a.tri H ρ).ψ)
/-- the witness of V less what depends on the chain; a separate field holds the ak of unused positions -/
structure Cell (W : Type) where
  prev : Opening W
  (γ ρ τ g : W) (acts : List (Act W)) (vacant : List W) (eb : Nat) (new clear : Bool)
  (κs : W) (w cap : Nat) deriving DecidableEq, Inhabited
def Cell.ins (c : Cell W) : List (Full W) :=
  c.acts.filterMap fun | .spend N _ => some N | _ => none
def Cell.outs (c : Cell W) : List (Tri W) := (c.acts.filter (!·.isSpend)).map (·.tri H c.ρ)
def Cell.aks (c : Cell W) : List W := c.acts.map (·.ak) ++ c.vacant
def Cell.rk (c : Cell W) : W := H .rk (c.γ :: c.aks)
def Cell.bArgs (c : Cell W) (last : Bool) : List W :=
  PrunedLedger.bArgs P (c.acts.map fun a => alpha H a.isSpend a.θ ((a.tri H c.ρ).cm H))
    (if last then H .fee [c.κs, c.w, c.cap] else ♯0)
def Cell.net (c : Cell W) (last : Bool) : Int := (c.acts.map (·.net)).sum - if last then c.w else 0
def Cell.owed (c : Cell W) : Bool := (c.new || c.prev.o != 0) && !c.clear
/-- the opening that the witness computes; vb is 0 unless the cell is first -/
def Cell.opening (c : Cell W) (vb : Int) (last : Bool) : Opening W :=
  ⟨c.rk H, H .acts (c.bArgs P H last), c.ρ, ((c.prev.σ + c.net last - vb) % 2 ^ 64).toNat,
    c.owed.toNat, c.eb⟩
structure SWit (W : Type) where (avk γ rest : W) (β : List W) (lo hi : Nat) (sig : W)
  deriving DecidableEq, Inhabited

/-! ### Device -/
structure DAct (W : Type) where (spend : Bool) (N : Note W) (θ : W) deriving DecidableEq
structure FeeNote (W : Type) where (pk rcm : W) (w cap : Nat) deriving DecidableEq
structure DCell (W : Type) where
  (acts : List (DAct W)) (β : List W) (ζ ρ : W) (σ o eb : Nat) (fee : Option (FeeNote W))
  deriving DecidableEq, Inhabited
/-- a request to the device of avk; cells lists the cells lo, …, hi-1; it is also the display -/
structure Run (W : Type) where (avk : W) (eff : Eff W) (lo hi : Nat) (cells : List (DCell W))
  deriving DecidableEq
def FeeNote.κ (f : FeeNote W) : W := H .own [f.rcm, f.pk]
def DCell.bArgs (c : DCell W) : List W :=
  PrunedLedger.bArgs P (c.acts.map fun a => alpha H a.spend a.θ ((a.N.tri H).cm H))
    (match c.fee with | some f => H .fee [f.κ H, f.w, f.cap] | none => ♯0)
def rkArgs (γ avk : W) (β : List W) : List W := γ :: β.map fun b => H .ak [avk, b]
def Run.opening (R : Run W) (c : DCell W) : Opening W :=
  ⟨H .rk (rkArgs H (H .rng [c.ζ, R.lo, R.hi]) R.avk c.β), H .acts (c.bArgs P H), c.ρ, c.σ, c.o, c.eb⟩
def Run.lastFee (R : Run W) : Option (FeeNote W) := R.cells.getLast?.bind (·.fee)
def Run.net (R : Run W) : Int :=
  ((R.cells.flatMap (·.acts)).map fun a => if a.spend then (a.N.v : Int) else -a.N.v).sum
    - (R.lastFee.map (·.w)).getD 0
def Run.msg (R : Run W) : W := PrunedLedger.msg H (R.eff.tx H) R.lo R.hi
abbrev Run.D1 (R : Run W) : Prop := R.lo < R.hi ∧ R.hi ≤ R.eff.c ∧ R.lo + R.cells.length = R.hi ∧
  ∀ x ∈ R.cells.zipIdx R.lo, x.1.acts.length ≤ P.C ∧ x.1.β.length = P.C ∧
    (R.opening P H x.1).desc H = R.eff.a x.2
abbrev Run.D2 (R : Run W) : Prop := (R.lastFee.isSome → R.net ≤ R.eff.vb) ∧
  (R.lastFee.isNone → R.net ≤ 0) ∧ (R.eff.id ≠ 0 → R.net ≤ R.eff.vb)
abbrev Run.Ok (R : Run W) : Prop := R.D1 P H ∧ R.D2

/-! ### Plan -/
structure Req (W : Type) where
  (ins : List (Nat × Note W)) (outs : List (W × Nat)) (pks : W) (w cap : Nat) (vb : Int) (id : Nat)
  (ext : List Nat) (eb : Nat) (text : List Nat)
def Req.n (q : Req W) : Nat := q.ins.length + q.outs.length
def Req.args (q : Req W) : List W :=
  ♯q.ins.length :: q.ins.flatMap (fun x => [♯x.1, x.2.pk, ♯x.2.v, x.2.ψ, x.2.rcm]) ++
  ♯q.outs.length :: q.outs.flatMap (fun x => [x.1, ♯x.2]) ++
  [q.pks, ♯q.w, ♯q.cap, ♯q.vb.toNat, ♯(-q.vb).toNat, ♯q.id, ♯q.eb] ++ nats q.ext ++ nats q.text
/-- Plan refuses unless this holds -/
abbrev Req.Ok (K : Keys W) (q : Req W) : Prop :=
  1 ≤ q.n ∧ q.n ≤ P.nmax ∧ q.vb.natAbs ≤ P.M ∧ (∀ x ∈ q.ins, x.2.v ≤ P.M) ∧
  (∀ x ∈ q.outs, x.2 ≤ P.M) ∧ q.cap ≤ q.w ∧ q.w ≤ P.M ∧
  (q.ins.map fun x => (x.2.tri H).cm H).Nodup ∧ (∀ x ∈ q.ins, x.2.pk = (K.full H x.1 x.2).pk H) ∧
  ((q.ins.map (·.2.v)).sum : Int) - (q.outs.map (·.2)).sum - q.w = q.vb ∧ (q.ins ≠ [] ∨ q.id ≠ 0)
/-- roles: 0 order, 1 θ, 2 s, 3 rcm, 4 β of an output, 5 β of a vacant place, 6 ζ, 7 mask, τ and rcm* -/
def coinArgs (K : Keys W) (q : Req W) (z : W) (role i : Nat) : List W :=
  K.hk :: z :: q.args ++ [♯(8 * i + role)]
structure Item (W : Type) where (act : Act W) (d : DAct W) (β : W)
structure Plan (W : Type) where
  (ins : List (Nat × Note W)) (cells : List (Cell W)) (run : Run W) (sw : W → List (SWit W))
def chunk {α} (l : List α) (j : Nat) : List α := (l.drop (j * P.C)).take P.C
section plan
variable (K : Keys W) (q : Req W) (z : W) (dec : W → Nat)
def coin (role i : Nat) : W := H .co (coinArgs K q z role i)
def zeta (j : Nat) : W := match K.bd (q.text.getD 0 0 :: q.ext) with
  | none => coin H K q z 6 j | some b => H .spr [coin H K q z 6 j, j, ♯(b.2.getD (b.1 * j + b.1 - 1) (b.2.getLastD 0)), b.1]
/-- the actions of the request, numbered, in the order of the coins -/
def order : List (((Nat × Note W) ⊕ (W × Nat)) × Nat) :=
  (q.ins.map Sum.inl ++ q.outs.map Sum.inr).zipIdx.insertionSort
    fun x y => dec (coin H K q z 0 x.2) ≤ dec (coin H K q z 0 y.2)
def ground : W := if q.id ≠ 0 then H .pub [q.id] else
  match (order H K q z dec).findSome? (·.1.getLeft?) with | some x => (x.2.tri H).cm H | none => ♯0
def clearAt : Nat := if q.id ≠ 0 then 0 else (order H K q z dec).findIdx (·.1.isLeft) / P.C
def rho : W := H .rho [coin H K q z 7 1, ground H K q z dec]
def items : List (Item W) := (order H K q z dec).map fun x =>
  let co := fun role => coin H K q z role x.2
  match x.1 with
  | .inl (k, N) => ⟨.spend (K.full H k N) (co 1), ⟨true, N, co 1⟩, K.β k⟩
  | .inr (pk, v) => ⟨.out (H .ak [K.avk, co 4]) v (co 1) (H .own [co 3, pk]) (co 2),
      ⟨false, ⟨pk, v, H .pad [rho H K q z dec, co 2], co 3⟩, co 1⟩, co 4⟩
def Req.c : Nat := (q.n + P.C - 1) / P.C
def vacantβ (j : Nat) : List W :=
  (List.range (P.C - (chunk P (items H K q z dec) j).length)).map (coin H K q z 5)
def dcell (j : Nat) : DCell W :=
  let its := items H K q z dec
  { acts := (chunk P its j).map (·.d), β := (chunk P its j).map (·.β) ++ vacantβ P H K q z dec j
    ζ := zeta H K q z j, ρ := rho H K q z dec
    σ := ((dec (coin H K q z 7 0) - q.vb + ((its.take ((j + 1) * P.C)).map fun i : Item W => i.act.net).sum
          - if j + 1 = q.c P then q.w else 0) % 2 ^ 64).toNat
    o := (decide (j < clearAt P H K q z dec)).toNat, eb := q.eb
    fee := if j + 1 = q.c P then some ⟨q.pks, coin H K q z 7 2, q.w, q.cap⟩ else none }
def popen (j : Nat) : Opening W :=
  Run.opening P H ⟨K.avk, ⟨0, 0, 0, [], [], []⟩, 0, q.c P, []⟩ (dcell P H K q z dec j)
def pcell (j : Nat) : Cell W :=
  let clear := j = clearAt P H K q z dec
  let last := j + 1 = q.c P
  { prev := popen P H K q z dec ((j + q.c P - 1) % q.c P)
    γ := H .rng [zeta H K q z j, ♯0, q.c P], ρ := rho H K q z dec
    τ := if clear then coin H K q z 7 1 else ♯0, g := if clear then ground H K q z dec else ♯0
    acts := (chunk P (items H K q z dec) j).map (·.act)
    vacant := (vacantβ P H K q z dec j).map fun b => H .ak [K.avk, b]
    eb := q.eb, new := j = 0, clear := clear
    κs := if last then H .own [coin H K q z 7 2, q.pks] else ♯0
    w := if last then q.w else 0, cap := if last then q.cap else 0 }
/-- Plan(req, z); memo is any list; dec reads the coins of order and mask (the identity on words);
sw gives the witnesses of S from the signature -/
def plan (memo : List Nat) : Plan W :=
  let js := List.range (q.c P)
  { ins := q.ins, cells := js.map (pcell P H K q z dec)
    run := ⟨K.avk, ⟨q.n, q.vb, q.id, q.ext, memo, js.map fun j => (popen P H K q z dec j).desc H⟩,
      0, q.c P, js.map (dcell P H K q z dec)⟩
    sw := fun sig => js.map fun j => ⟨K.avk, (pcell P H K q z dec j).γ,
      (popen P H K q z dec j).rest H, (dcell P H K q z dec j).β, 0, q.c P, sig⟩ }
end plan
end generic

/-! ## Forms, chain state, statements, validator (on words) -/
variable (P : Params) (H : Hash Nat) (S : Scheme Nat)
structure Form where
  (eff : Eff Nat) (ℓ e : Nat) (pairs : List (Nat × Nat)) (fee cms : Nat) deriving DecidableEq
abbrev Chain := List (List Form)
/-- the forms of a chain in order, each with its height -/
def forms {α} (ch : List (List α)) : List (Nat × α) :=
  ch.zipIdx.flatMap fun b => b.1.map fun Y => (b.2, Y)
def leaves (b : List Form) : List Nat := b.flatMap fun Y => Y.pairs.map (·.1) ++ [Y.cms]
/-- an action on the chain: epoch y of its block, epoch e of its form, its pair -/
structure Shown where (y e : Nat) (tg : Nat × Nat) deriving DecidableEq
def shown (ch : Chain) : List Shown :=
  (forms ch).flatMap fun x => x.2.pairs.map fun p => ⟨x.1 / P.E, x.2.e, p⟩
/-- date and word that an action files -/
def Shown.filed (a : Shown) : Nat × Nat := (a.y, if a.y = a.e then a.tg.1 else a.tg.2)
def F (ch : Chain) (f : Nat) : List Nat := ((shown P ch).filter (·.y = f)).map (·.filed.2)
def ins (x : Nat) : List Nat → List Nat
  | [] => [x] | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: ins x l
def gaps (s : List Nat) : List (Nat × Nat) := let q := s.foldr ins []; (0 :: q).zip (q ++ [0])
def file (s : List Nat) : List Nat := (gaps s).map fun g => H .gap [g.1, g.2]
def files (ch : Chain) (e : Nat) : List (List Nat) := (List.range e).map fun f => file H (F P ch f)
def ep (ℓ : Nat) : Nat := (ℓ - 1 - P.L) / P.E
def rt (ch : Chain) : Nat := forest P (H .nd) (ch.map leaves)
def hist (ch : Chain) : Nat := forest P (H .hn) (files P H ch (ep P ch.length))
/-- an_ℓ is anchor (ch.take ℓ) -/
def anchor (ch : Chain) : Nat := H .an [ep P ch.length, rt P H ch, hist P H ch]

structure Read where (lo hi : Nat) (π : Path) deriving DecidableEq
abbrev Read.Ok (r : Read) (q f hist : Nat) : Prop := index P r.π = f ∧ r.lo < q ∧
  (q < r.hi ∨ r.hi = 0) ∧ Climbs P (H .hn) (H .gap [r.lo, r.hi]) r.π hist
structure Evid where (π : Path) (reads : List Read) deriving DecidableEq
def Evid.birth (x : Evid) : Nat := index P x.π / P.E
/-- first holds vb, last holds (fee, cm*) -/
structure Inst where
  (an e id prev A : Nat) (pairs : List (Nat × Nat)) (first : Option Int) (last : Option (Nat × Nat))
  deriving DecidableEq
/-- ev has one entry for each spend of the cell, in order -/
structure Wit extends Cell Nat where (rt hist : Nat) (ev : List Evid) deriving DecidableEq, Inhabited
def Wit.spends (w : Wit) : List (Full Nat × Evid) := w.ins.zip w.ev
section Values
variable (x : Inst) (w : Wit)
abbrev V1 : Prop := x.an = H .an [x.e, w.rt, w.hist]
abbrev V2 : Prop := w.prev.o ≤ 1 ∧ w.prev.σ < 2 ^ 64 ∧ w.prev.desc H = x.prev
abbrev V3 : Prop := w.aks.length = P.C ∧ (w.opening P H (x.first.getD 0) x.last.isSome).desc H = x.A
abbrev V4 : Prop := (x.first.isSome → w.new) ∧ (w.new → w.prev.o = 0) ∧ (¬ w.new → w.ρ = w.prev.ρ) ∧
  (w.clear → w.ρ = H .rho [w.τ, w.g] ∧
    ((∃ N ∈ w.ins, w.g = N.cm H) ∨ (x.id ≠ 0 ∧ w.g = H .pub [x.id])))
abbrev V5 : Prop := (∀ a ∈ w.acts, a.v ≤ P.M) ∧ x.e ≤ w.eb ∧ ∀ l ∈ x.last,
  l.1 ≤ w.cap ∧ w.cap ≤ w.w ∧ w.w ≤ P.M ∧ l.2 = Tri.cm H ⟨w.κs, x.A, w.w - l.1⟩
abbrev V6 : Prop := x.pairs = w.acts.map (·.pair H w.ρ x.e)
abbrev V7 : Prop := w.ev.length = w.ins.length ∧ ∀ s ∈ w.spends, Climbs P (H .nd) (s.1.cm H) s.2.π w.rt
abbrev V8 : Prop := (∀ s ∈ w.spends, ∀ f < x.e, s.2.birth P ≤ f →
    ∃ r ∈ s.2.reads, r.Ok P H (s.1.nf H f) f w.hist) ∧ (w.ev.map (·.reads.length)).sum ≤ P.K
def V : Prop := V1 H x w ∧ V2 H x w ∧ V3 P H x w ∧ V4 H x w ∧ V5 P H x w ∧ V6 H x w ∧ V7 P H w ∧ V8 P H x w
instance : Decidable (V P H x w) := by unfold V; infer_instance
end Values
/-- the conditions on a witness of S at the instance (A, j, tx) -/
abbrev Sj (A j tx : Nat) (s : SWit Nat) : Prop :=
  (s.β.length = P.C ∧ A = H .cell [H .rk (rkArgs H s.γ s.avk s.β), s.rest]) ∧ (s.lo ≤ j ∧ j < s.hi) ∧
  S.ver s.avk (msg H tx s.lo s.hi) s.sig = true
def Form.inst (Y : Form) (an j : Nat) : Inst :=
  ⟨an, Y.e, Y.eff.id, Y.eff.a ((j + Y.eff.c - 1) % Y.eff.c), Y.eff.a j, chunk P Y.pairs j,
    if j = 0 then some Y.eff.vb else none, if j + 1 = Y.eff.c then some (Y.fee, Y.cms) else none⟩
def Form.shows (Y : Form) : List Nat := Y.pairs.flatMap fun p => [p.1, p.2]

abbrev N1 (Y : Form) : Prop := 1 ≤ Y.eff.n ∧ Y.eff.n ≤ P.nmax ∧ Y.pairs.length = Y.eff.n ∧
  Y.eff.c = (Y.eff.n + P.C - 1) / P.C ∧ Y.eff.vb.natAbs ≤ P.M
abbrev N2 (h : Nat) (Y : Form) : Prop := Y.ℓ ≤ h ∧ h / P.E ≤ Y.e + 1 ∧ Y.e ≤ ep P Y.ℓ
abbrev N3 (Y : Form) : Prop := (Y.shows ++ [Y.cms]).Nodup
/-- no action shows, under its date, a word that an earlier action filed -/
abbrev N4 (ch : Chain) : Prop := (shown P ch).Pairwise fun a b =>
  a.filed ≠ (b.e, b.tg.1) ∧ a.filed ≠ (b.e + 1, b.tg.2)
/-- pv and ps say which statements have accepted proofs -/
abbrev N5 (pv : Inst → Prop) (ps : Nat × Nat × Nat → Prop) (an : Nat) (Y : Form) : Prop :=
  ∀ j < Y.eff.c, pv (Y.inst P an j) ∧ ps (Y.eff.a j, j, Y.eff.tx H)
/-- all that the theorems use of the transparent side -/
abbrev N6 (ch : Chain) : Prop := (forms ch).Pairwise fun x y => x.2.eff.id ≠ 0 → x.2.eff.id ≠ y.2.eff.id
/-- bounds on blocks and N1 to N4 -/
abbrev Rules (ch : Chain) : Prop := ch.length < 2 ^ P.d' ∧ (∀ b ∈ ch, (leaves b).length ≤ P.ν) ∧
  (∀ x ∈ forms ch, N1 P x.2 ∧ N2 P x.1 x.2 ∧ N3 x.2) ∧ N4 P ch
/-- accepted under the rules and N5 -/
abbrev Valid (pv : Inst → Prop) (ps : Nat × Nat × Nat → Prop) (ch : Chain) : Prop :=
  Rules P ch ∧ ∀ x ∈ forms ch, N5 P H pv ps (anchor P H (ch.take x.2.ℓ)) x.2
def pool (ch : Chain) : Int := -((forms ch).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum

/-! ### Witnessed forms and chains -/
structure WForm extends Form where (vw : List Wit) (sw : List (SWit Nat)) deriving DecidableEq
abbrev WChain := List (List WForm)
def WChain.pub (ch : WChain) : Chain := ch.map (·.map (·.toForm))
namespace WForm
variable (Y : WForm)
def v (j : Nat) : Wit := Y.vw.getD j default
def s (j : Nat) : SWit Nat := Y.sw.getD j default
abbrev WitV (an : Nat) : Prop := ∀ j < Y.eff.c, V P H (Y.inst P an j) (Y.v j)
abbrev WitS : Prop := ∀ j < Y.eff.c, Sj P H S (Y.eff.a j) j (Y.eff.tx H) (Y.s j)
def spends : List (Full Nat × Evid) := (List.range Y.eff.c).flatMap fun j => (Y.v j).spends
def ins : List (Full Nat) := (List.range Y.eff.c).flatMap fun j => (Y.v j).ins
def outs : List (Tri Nat) := (List.range Y.eff.c).flatMap fun j => (Y.v j).outs H
def last : Wit := Y.v (Y.eff.c - 1)
def change : Tri Nat := ⟨Y.last.κs, Y.eff.a (Y.eff.c - 1), Y.last.w - Y.fee⟩
def makes : List (Tri Nat) := Y.outs H ++ [Y.change]
def grounds : List Nat := Y.ins.map (·.cm H) ++ if Y.eff.id ≠ 0 then [H .pub [Y.eff.id]] else []
def net (j : Nat) : Int := (Y.v j).net (j + 1 = Y.eff.c)
end WForm
/-- accepted under N1 to N4, with witnesses of all V -/
abbrev WitV (ch : WChain) : Prop :=
  Rules P ch.pub ∧ ∀ x ∈ forms ch, x.2.WitV P H (anchor P H (ch.pub.take x.2.ℓ))
abbrev WitS (ch : WChain) : Prop := ∀ x ∈ forms ch, x.2.WitS P H S
def spent (ch : WChain) : List (Full Nat) := (forms ch).flatMap (·.2.ins)
def made (ch : WChain) : List (Tri Nat) := (forms ch).flatMap (·.2.makes H)
/-- no witness of S in Y is a forgery under avk, given the log of runs -/
abbrev NoForgery (runs : List (Run Nat)) (avk : Nat) (Y : WForm) : Prop := ∀ j < Y.eff.c,
  (Y.s j).avk = avk → S.ver avk (msg H (Y.eff.tx H) (Y.s j).lo (Y.s j).hi) (Y.s j).sig = true →
  ∃ R ∈ runs, R.avk = avk ∧ R.msg H = msg H (Y.eff.tx H) (Y.s j).lo (Y.s j).hi

/-! ### Host: Accept and Prove -/
abbrev Leaf (ch : Chain) (x : Nat) : Prop := ∃ b ∈ ch, x ∈ leaves b
abbrev Credited (ch : Chain) (N : Full Nat) : Prop :=
  Leaf ch (N.cm H) ∧ ∀ a ∈ shown P ch, a.tg.1 ≠ N.nf H a.e
abbrev Accept (K : Keys Nat) (ch : Chain) (k : Nat) (N : Note Nat) : Prop :=
  N.pk = (K.full H k N).pk H ∧ Credited P H ch (K.full H k N)
/-- the true siblings of member i, lowest first -/
def sibs (h : List Nat → Nat) : Nat → List Nat → Nat → Path
  | 0, _, _ => []
  | d + 1, l, i => if i < 2 ^ d then sibs h d (l.take (2 ^ d)) i ++ [(false, tree h d (l.drop (2 ^ d)))]
      else sibs h d (l.drop (2 ^ d)) (i - 2 ^ d) ++ [(true, tree h d (l.take (2 ^ d)))]
def pathTo (h : List Nat → Nat) (ls : List (List Nat)) (i x : Nat) : Path :=
  sibs h P.d (ls.getD i []) ((ls.getD i []).idxOf x) ++ sibs h P.d' (ls.map (tree h P.d)) i
/-- the first block with x as a leaf -/
def born (ch : Chain) (x : Nat) : Nat := ch.findIdx (x ∈ leaves ·)
def readOf (ch : Chain) (q f : Nat) : Option Read :=
  if q ∈ F P ch f then none else
  ((gaps (F P ch f)).find? fun g => g.1 < q ∧ (q < g.2 ∨ g.2 = 0)).map fun g =>
    ⟨g.1, g.2, pathTo P (H .hn) (files P H ch (ep P ch.length)) f (H .gap [g.1, g.2])⟩
def evid (ch : Chain) (N : Full Nat) : Evid :=
  let i := born ch (N.cm H)
  if i < ch.length then ⟨pathTo P (H .nd) (ch.map leaves) i (N.cm H),
    (List.range' (i / P.E) (ep P ch.length - i / P.E)).filterMap fun f => readOf P H ch (N.nf H f) f⟩
  else ⟨[], []⟩
/-- the form that Prove builds from the first ℓ blocks, ch -/
def build (p : Plan Nat) (sig : Nat) (ch : Chain) (fee : Nat) : WForm :=
  let e := ep P ch.length
  let l := p.cells.getD (p.run.eff.c - 1) default
  { eff := p.run.eff, ℓ := ch.length, e := e, fee := fee
    pairs := p.cells.flatMap fun c => c.acts.map (·.pair H c.ρ e)
    cms := Tri.cm H ⟨l.κs, p.run.eff.a (p.run.eff.c - 1), l.w - fee⟩
    vw := p.cells.map fun c => ⟨c, rt P H ch, hist P H ch, c.ins.map (evid P H ch)⟩
    sw := p.sw sig }
def prove (K : Keys Nat) (p : Plan Nat) (sig : Nat) (ch : Chain) (ℓ fee : Nat) : Option WForm :=
  let Y := build P H p sig (ch.take ℓ) fee
  if ℓ ≤ ch.length ∧ (∀ x ∈ p.ins, Accept P H K ch x.1 x.2) ∧ Y.WitV P H (anchor P H (ch.take ℓ))
  then some Y else none
abbrev Unused (ch : Chain) (id : Nat) : Prop := id = 0 ∨ ∀ x ∈ forms ch, x.2.eff.id ≠ id
/-- (p, ℓ, fee) is due; p is the plan of q -/
abbrev Due (K : Keys Nat) (q : Req Nat) (p : Plan Nat) (ch : Chain) (ℓ fee : Nat) : Prop :=
  ℓ ≤ ch.length ∧ ch.length < (ep P ℓ + 2) * P.E ∧ ep P ℓ ≤ q.eb ∧ fee ≤ q.cap ∧
  (∀ x ∈ q.ins, Credited P H ch (K.full H x.1 x.2) ∧ Leaf (ch.take ℓ) ((K.full H x.1 x.2).cm H)) ∧
  Unused ch q.id ∧ ∀ c ∈ p.cells, (c.ins.map fun N => ep P ℓ - born ch (N.cm H) / P.E).sum ≤ P.K
/-- Y passes N1 to N5 after the forms b of the block that follows ch -/
abbrev Passes (ch : Chain) (b : List Form) (Y : WForm) : Prop :=
  N1 P Y.toForm ∧ N2 P ch.length Y.toForm ∧ N3 Y.toForm ∧ N4 P (ch ++ [b ++ [Y.toForm]]) ∧
  Y.WitV P H (anchor P H (ch.take Y.ℓ)) ∧ Y.WitS P H S
end PrunedLedger
