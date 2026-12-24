import Game.PrivacyGame
import Ledger.LeakOffBadTerms
import PrunedLedger.HidingMoves
/-! # The prime design (ψ is the txid, here m) as a scheme of P-IND. H is a random oracle on tags. The public digests
m, M, d, f, a, aF, wd are the records that they hash; an anchor is its height. The box lists the headers that A holds. -/
namespace PrunedLedger.Tag   -- the tags of the scheme, on top of the common tags
abbrev pol := pub
abbrev hv := hn
abbrev bt := key
abbrev fb := rho
abbrev fcw := fee
abbrev fm := gap
abbrev th := rng
abbrev be := own
abbrev k := cell
abbrev fr := acts
abbrev cg := an
abbrev on := msg
end PrunedLedger.Tag
namespace PrivacyGame.PrimeOpaque
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
/-- device modes: Joint granted; whole (refuses foreign words); owned (also foreign transparent inputs) -/
inductive Mode | joint | whole | owned deriving DecidableEq
/-- the epoch flag (off: the change hashes 0 for its epoch); alg, t, kr of each account: any words, known to A; the mode; the transparent
inputs in info: id, and the honest account whose key must sign it (none: A's; a shared account has none);
cap: the host's feemax from info and the first fee (none: w); top: the largest fee note that Pay takes (default plan: change is a slot) -/
class Dial where
  (ep : Bool) (pol : Nat → Nat × Nat × Nat) (mode : Mode) (tin : List Nat → List (Nat × Option Nat))
  (cap : List Nat → Option (Nat → Nat)) (top : List Nat → Option Nat)
structure Sg where (names : List Nat) (fw : Nat) (v : Int) (info memo : List Nat) deriving DecidableEq   -- m
structure Body where (sg : Sg) (r : Nat) (pairs : List (Nat × Nat)) (f chg : Nat) deriving DecidableEq
abbrev Led := List (List Body)
/-- epoch; height h of the game is height h + off of the chain, and the lag is off + d; MAX, most actions, most published entries in a Build; the expiry in info; the indices a plan lasts (none: far); other rules of nodes, on a bundle and on the chain; the keyless
test of an answer; any test for 't places under (alg, t, kr) signed M = (m, c, avk)'; whether A has the call free -/
structure Par where
  (E off d M nmax cap : Nat) (exp : List Nat → Nat) (last : List Nat → Option Nat) (parse : Body → Bool) (node : Led → Bool)
  (hear : List (Nat × Nat) → List Nat → Led → Bool)
  (sigs : Nat × Nat × Nat → Sg × List (Bool × Nat) × Nat → List Nat → Bool) (loose : Bool)
def Par.be (P : Par) (h : Nat) : Nat := (h + P.off) / P.E                   -- the epoch of a block, by which words are filed
def Par.ix (P : Par) (r : Nat) : Nat := (r - P.d) / P.E                     -- the index of an anchor
def Par.em (P : Par) (info : List Nat) (r : Nat) : Option Nat := (P.last info).map (P.ix r + ·)   -- emax, hidden under fcw
def code (em : Option Nat) : Nat := em.elim 0 (· + 1)
/-- roots d, f, and a (false) or aF (true) -/
inductive Rc | d (rk : Nat) (p : Nat × Nat) (t : Sg) | f (fw fee chg : Nat) (v : Int) (e : Nat) (t : Sg) | a (k : Bool) (w : Nat) (m : Sg)
  deriving DecidableEq
def Rc.words : Rc → List Nat | .d n p _ => [n, p.1, p.2] | .f n _ c .. => [n, c] | .a _ n _ => [n]
def srt (p : Nat × Nat) : Nat × Nat := (min p.1 p.2, max p.1 p.2)            -- validators take a pair ascending
def recs (P : Par) (Y : Body) : List Rc := .f Y.sg.fw Y.f Y.chg Y.sg.v (P.ix Y.r) Y.sg :: (Y.sg.names.zip Y.pairs).map
  (fun x => .d x.1 (srt x.2) Y.sg) ++ .a true Y.sg.fw Y.sg :: Y.sg.names.map (.a false · Y.sg)
/-- wd is one word of a Stamp: by Gather a Stamp at r is any list of the words held at r -/
inductive Ty | act (net : Int) | bun (last : Nat) | auths (o : Nat) | wd deriving DecidableEq
structure Obj where (ty : Ty) (r : Nat) (A : Multiset Rc) deriving DecidableEq
def wd (P : Par) (Y : Body) : Obj := ⟨.wd, Y.r, recs P Y⟩
def vals (b : List Body) : List Nat := b.flatMap fun Y => Y.chg :: Y.pairs.flatMap fun p => [p.1, p.2]
def marks (b : List Body) : List Nat := b.flatMap fun Y => Y.sg.names ++ vals [Y]
def Sg.ser (m : Sg) : List Nat := [m.fw, m.v.toNat, (-m.v).toNat, m.names.length, m.info.length] ++ m.names ++ m.info ++ m.memo
inductive Key | A (q : Nat) | tg (q : Nat) (b : Bool) | chg | fw deriving DecidableEq
def body (n : Nat) (v : Int) (info memo : List Nat) (r f : Nat) (wd : Key → Nat) : Body :=
  ⟨⟨(List.range n).map (wd <| .A ·), wd .fw, v, info, memo⟩, r,
    (List.range n).map fun q => (wd (.tg q false), wd (.tg q true)), f, wd .chg⟩
/-- a member of a group: signer, kind (0 spend, 1 output, 2 fee), policy, a spend's ak; id: a spend's cm, the fee note's feemax; note (no ψ yet unless spent) -/
structure Row (W : Type) where (who kind : Nat) (avk ak id : W) (N : Note W)
variable [Dial]
def funders (info : List Nat) : List Nat := (Dial.tin info).filterMap (·.2)
def ids (info : List Nat) : List Nat := ((Dial.tin info).filter (·.2.isSome)).map (·.1)
def me (e : Nat) : Nat := if Dial.ep then e else 0
def room (info : List Nat) (f : Nat) : Option Nat := (Dial.cap info).map (· f)
section
variable {W : Type} [NatCast W] (H : Hash W)
local notation:max "♯" n:max => ((n : Nat) : W)
def avk (a : Nat) (vr : W) : W := H .pol [(Dial.pol a).1, (Dial.pol a).2.1, (Dial.pol a).2.2, H .hv [vr]]
def ak (a : Nat) (vr : W) (k : Nat) : W := H .ak [avk H a vr, H .bt [vr, k]]
def nk (vr : W) (k : Nat) : W := H .nk [vr, k]
def pk (a : Nat) (vr : W) (k : Nat) : W := H .pk [ak H a vr k, nk H vr k]
def hn (t : Tag) (N : Note W) : W := H t [N.rcm, N.pk, N.v, N.ψ]             -- cm, pad
def mk (rcm nk id : W) : W := H .mk [rcm, nk, id]
def rk (sp : Bool) (θ : W) (l : List W) (au : W) : W := H .rk [H (if sp then .sp else .out) (θ :: l), au]
def fcw (N : Note W) (fm au : W) : W := H .fcw [H .fm [N.v, H .fb [N.pk, N.rcm], N.ψ, fm], au]   -- N.v is w; N.ψ holds emax
def txid (m : Sg) : W := H .tx (m.ser.map (♯·))
def coin (z : W) (role i : Nat) : W := H .co [z, role, i]                   -- z the hosts' coins; 0 throw-away policy, 1 rcm
def mint (z ψ : W) (i : Nat) (o : W × Nat) : Note W := ⟨o.1, o.2, ψ, coin H z 1 i⟩
def change (rcm fw : W) (e : Nat) (o : W × Nat) : Note W := ⟨o.1, o.2, fw, H .cg [rcm, me e]⟩
def once (avk : W) (m : Sg) : W := H .on [avk, H .tx (m.ser.map (♯·))]
/-- owners sign their spends; outputs and fee note o go to the group of the funder, else of a spending owner (payer a
first), else of a throw-away policy -/
def payer (z : W) (ins : List (Row W)) (a : Nat) (vr : W) (info : List Nat) : W :=
  ((ins.find? (·.who = (funders info).headD a)).or (if funders info = [] then ins.head? else none)).elim
    (if funders info = [] then H .pol [♯0, ♯1, coin H z 0 0, coin H z 0 1] else avk H a vr) (·.avk)
/-- Fold: the host's cap, but w if another account's device holds fcw (it refuses w > feemax on a pk not its own) -/
def feemax (ins : List (Row W)) (a : Nat) (info : List Nat) (w : Nat) (c : Option Nat) : Nat :=
  if ((ins.find? (·.who = (funders info).headD a)).or (if funders info = [] then ins.head? else none)).all (·.who = a) then c.elim w (min w) else w
def rows (z : W) (ins : List (Row W)) (outs : List (W × Nat)) (a : Nat) (p : W) (o : W × Nat) (em : Option Nat) (fm : Nat) := ins ++
  outs.zipIdx.map (fun x => ⟨a, 1, p, ♯0, ♯0, mint H z ♯0 (x.2 + 1) x.1⟩) ++ [⟨a, 2, p, ♯0, ♯fm, o.1, o.2, ♯(code em), H .fr [z]⟩]
variable (z : W) (info : List Nat) (l : List (Row W)) (j : Nat)
def row : Row W := l.getD j ⟨0, 0, ♯0, ♯0, ♯0, .zero⟩
def drv (t : Tag) : W := H t [z, j]                                          -- theta_j, k_j: fresh words of the hosts
def au : W := let x := row l j; H .ak [x.avk, H .be (drv H z j .k :: if x.kind = 2 then (ids info).map (♯·) else [])]
def rkAt : W := let x := row l j; rk H (x.kind = 0) (drv H z j .th)
  (if x.kind = 0 then [x.id] else [x.N.rcm, x.N.pk, ♯x.N.v]) (if x.kind = 0 then x.ak else au H z info l j)
def fwAt : W := fcw H (row l j).N (row l j).id (au H z info l j)
end
/-- the devices of payer a and owners l sign: one funder, who is held (its group has fcw); past Joint one device holds
every word; in mode owned it owns every transparent input -/
def serves {U} (a : Fin U) (l : List (Fin U)) (info : List Nat) : Bool := let f := funders info; let l := l.map (·.1)
  (∀ c ∈ f, c ∈ a.1 :: l ∧ ∀ c' ∈ f, c = c') ∧ (Dial.mode ≠ .joint → ∀ x ∈ f ++ l, (∀ y ∈ f ++ l, x = y) ∧
    (Dial.mode = .owned → ∀ i ∈ Dial.tin info, i.2.isSome))
/-- a kept plan: coins, inputs (mk, height of the filing), outputs, fee note (address, w), approved rk by action, fcw -/
structure Ent where (z : Nat) (ins outs : List (Nat × Nat)) (a w : Nat) (v : Int) (info memo c : List Nat) (fw : Nat) (em : Option Nat) (fm t : Nat)
variable (P : Par) {U : Nat} (H : Hash Nat)
def Ent.n (e : Ent) : Nat := e.ins.length + e.outs.length
def Ent.out (e : Ent) (k : Nat) : Note Nat := mint H e.z e.t (k + 1) (e.outs.getD k (0, 0))           -- ψ = t
def Ent.tg (e : Ent) (b : Bool) (k : Nat) : Nat :=                          -- cm; the pad hashes rk in the place of ψ
  if b then hn H .pad { e.out H k with ψ := e.c.getD (e.ins.length + k) 0 } else hn H .cm (e.out H k)
def Ent.act (e : Ent) (q : Nat) : Nat := (perm e.c).getD q 0                 -- the action at place q: rk ascending
def Ent.word (e : Ent) (ep f : Nat) : Key → Nat
  | .A q => e.c.getD (e.act q) 0 | .chg => hn H .cm (change H (H .fr [e.z]) e.t ep (e.a, e.w - f)) | .fw => e.fw
  | .tg q b => e.ins[e.act q]?.elim (e.tg H b (e.act q - e.ins.length))
      fun x => H .nf [x.1, ep + b.toNat]
/-- run by A. spend is one step: filed at height h, absent from each epoch before the anchor's -/
inductive Wit | spend (v ψ rcm ak nk h r θ : Nat) (t : Sg) | out (rcm pk v : Nat) (pad : List Nat) (θ au r : Nat) (t : Sg)
  | merge (o o' : Obj) | feeJoin (o : Option Obj) (pk rcm w au f : Nat) (v : Int) (r e : Nat) (em : Option Nat) (fm : Nat) (t : Sg) | close (o : Obj)
  | auth (p : Nat × Nat × Nat) (hv : Nat) (m : Sg) (l : List (Bool × Nat × Nat)) (sig : List Nat)
  | lift (o : Obj) (r : Nat) | free (r : Nat) (A : Multiset Rc)
instance : NatCast (Option Nat) := ⟨some⟩
/-- H on the calls D, with answers vs -/
def tbl (D : List Call) (vs : List Nat) : Hash (Option Nat) := fun t a => (a.mapM id).bind fun a => (D.zip vs).lookup (t, a)
def step (D : List Call) (vs : List Nat) (L : Led) (B : Multiset Obj) (w : Wit) : Option Obj := let H := tbl D vs; match w with
  | .spend v ψ rcm ak nk h r θ t => do
    let c ← hn H .cm ⟨H .pk [ak, nk], v, ψ, rcm⟩; let nf (e : Nat) := H .nf [mk H rcm nk c, e]
    guard (v ≤ P.M ∧ 0 < h ∧ h ≤ r ∧ r ≤ L.length ∧ c ∈ vals (L.getD (h - 1) []) ∧ ∀ e < P.ix r, P.be h ≤ e →
      (nf e).any (· ∉ vals ((L.take (e * P.E + P.E - P.off - 1)).drop (e * P.E - P.off - 1)).flatten))
    return ⟨.act v, r, {.d (← rk H true θ [c] ak) (srt (← nf (P.ix r), ← nf (P.ix r + 1))) t}⟩
  | .out rcm pk v pad θ au r t => do
    let k ← rk H false θ [rcm, pk, v] au; guard (v ≤ P.M)
    return ⟨.act (-v), r, {.d k (srt (← hn H .cm ⟨pk, v, txid H t, rcm⟩, ← H .pad (pad.map some))) t}⟩
  | .merge o o' => if o ∈ B ∧ o' ∈ B then match o.ty, o'.ty with                 -- merge of actions, join of authorizations
      | .act x, .act y => if o.r = o'.r then some ⟨.act (x + y), o.r, o.A + o'.A⟩ else none
      | .bun x, .auths y => if x < y then some ⟨.bun y, o.r, o.A + o'.A⟩ else none     -- each authorization joins once
      | _, _ => none else none
  | .feeJoin o pk rcm w au f v r e em fm t => do                                       -- fee seed and fee join
    guard (((f ≤ fm ∧ fm ≤ w) ∧ ∀ m ∈ em, e ≤ m) ∧ w ≤ P.M ∧ v.natAbs ≤ P.M ∧ o.elim (w = 0 ∧ v = 0 : Bool) fun o => o ∈ B ∧ o.r = r ∧
      (match o.ty with | .act x => (x - v - w) % 2 ^ 72 = 0 | _ => false : Bool))
    let c ← fcw H ⟨pk, w, code em, rcm⟩ fm au; return ⟨.bun 0, r, .f c f (← hn H .cm (change H rcm (txid H t) e (pk, w - f))) v e t ::ₘ o.elim 0 (·.A)⟩
  | .close o => if o ∈ B ∧ o.ty matches .bun _ then some { o with ty := .wd } else none
  | .auth p hv m l sig => do                                                    -- sign t times, walk the authorizations to c_0
    let a ← H .pol [p.1, p.2.1, p.2.2, hv]
    let c ← l.mapM fun x => (H (if x.1 then .fcw else .rk) [x.2.1, H .ak [a, x.2.2]]).map (x.1, ·)
    guard (P.sigs p (m, c, a) sig); return ⟨.auths (← once H a m), 0, c.map fun x => Rc.a x.1 x.2 m⟩
  | .lift o r => if o ∈ B ∧ P.ix o.r = P.ix r ∧ o.r ≤ r then some { o with r := r } else none
  | .free r A => if P.loose ∧ ∀ x ∈ A, x.words ⊆ vs ∨ x ∈ (B.filter (·.r = r)).bind (·.A) then some ⟨.wd, r, A⟩ else none
inductive Own | ask (c : Call) | step (w : Wit) (D : List Call)
structure Wal (U : Nat) where (a : Fin U) (n : Nat) (plans : List (Nat × Ent)) (reqs : List (Nat × List (Nat × Nat)))
/-- an opening names the filing: the first above height lo -/
structure Opn where (N : Note Nat) (lo : Nat)
abbrev sig (U : Nat) : Sig := ⟨Fin U, K Tag Nat, Multiset Obj, Wal U, Nat, List Nat, Body, Body, Opn,
  List (Nat × Nat), List Nat, List Body, Multiset Body, Own, Nat × Multiset Obj⟩
abbrev Ho (ω : K Tag Nat → Nat) : Hash Nat := fun t a => ω (.call t a)
def Wal.idx (ω : K Tag Nat → Nat) (w : Wal U) (a : Nat) : Nat :=              -- atom 2a is vr of account a
  ((List.range (w.n + 1)).map (pk (Ho ω) w.a (ω (.atom (2 * w.a))))).idxOf a
def born (L : Led) (c lo : Nat) : Nat := lo + (L.drop lo).findIdx (c ∈ vals ·) + 1
def Opn.born (L : Led) (x : Opn) : Nat := PrimeOpaque.born L (hn H .cm x.N) x.lo
def made (e : Ent) (r f : Nat) : Made (sig U) := ⟨body e.n e.v e.info e.memo r f (e.word H (P.ix r) f),
  (List.range e.outs.length).map (⟨e.out H ·, 0⟩), e.a, change H (H .fr [e.z]) e.t (P.ix r) (e.a, e.w - f), 0⟩
def unspent (L : Led) (m : Nat) : Bool := (List.range (P.be L.length + 2)).all (H .nf [m, ·] ∉ vals L.flatten)
/-- the word is granted on true statements: distinct inputs, on L by height r, none of their nullifiers on L -/
def release (e : Ent) (y : Ver) (L : Led) : Option (Sent (sig U)) :=
  if y.r ≤ L.length ∧ ((y.f ≤ e.fm ∧ e.fm ≤ e.w) ∧ ∀ m ∈ e.em, P.ix y.r ≤ m) ∧ (e.ins.map (·.1)).Nodup ∧ ∀ x ∈ e.ins, x.2 ≤ y.r ∧ unspent P H L x.1
  then some ⟨[], some (made P H e y.r y.f)⟩ else none
/-- the last height of index e on L -/
def top (L : Led) (e : Nat) : Nat := max (if e = 0 then 0 else e * P.E + P.d) (min L.length (e * P.E + P.d + P.E - 1))
def lift (L : Led) (Y : Body) : Body := { Y with r := top P L (P.ix Y.r) }
abbrev Verifies (L : Led) (B : Multiset Obj) (Y : Body) : Prop :=
  Y.pairs.length = Y.sg.names.length ∧ Y.r ≤ L.length ∧ wd P Y ∈ B ∧ P.parse Y
/-- words, no txid twice in the block, a live anchor, expiry, no published entry twice in two epochs -/
def valid (L : Led) (b : List Body) (B : Multiset Obj) : Bool :=
  (∀ Y ∈ b, Verifies P L B Y) ∧ (b.map (·.sg)).Nodup ∧ (∀ Y ∈ b, P.be (L.length + 1) ≤ P.ix Y.r + 1 ∧
    (P.exp Y.sg.info = 0 ∨ L.length + 1 ≤ P.exp Y.sg.info)) ∧
  (vals ((L ++ [b]).drop ((P.be (L.length + 1) - 1) * P.E - P.off - 1)).flatten).Nodup ∧ P.node (L ++ [b])
def holds (b : List Body) (Y : Body) : Bool :=
  ∃ Z ∈ b, Z.sg = Y.sg ∧ Z.pairs.map srt = Y.pairs.map srt ∧ Z.f = Y.f ∧ Z.chg = Y.chg ∧ P.ix Z.r = P.ix Y.r
def scheme : Scheme (sig U) where
  box := 0
  new _ _ a := ⟨a, 0, [], []⟩
  addr ω _ _ ws B := (ws.head?.map fun w => pk (Ho ω) w.1.a (ω (.atom (2 * w.1.a))) (w.1.n + 1),
    ws.map fun w => { w.1 with n := w.1.n + 1 }, B)
  wake _ _ _ _ B := (some ⟨[], none⟩, [], B)
  pay y p ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let H := Ho ω; let l := p.ins.zip ws.tail                                -- each input with its owner
    let g := ((p.ins.map (·.2.N.v)).sum : Nat) - ((p.outs.map (·.2)).sum : Nat) - p.v
    let vr (a : Fin U) := ω (.atom (2 * a)); let z := ω (.atom (2 * t + 1)); let a := pk H w.1.a (vr w.1.a) 0
    let I := l.map fun x => Row.mk x.2.1.a 0 (avk H x.2.1.a (vr x.2.1.a)) (ak H x.2.1.a (vr x.2.1.a) (x.2.1.idx ω x.1.1))
      (hn H .cm x.1.2.N) x.1.2.N
    let fm := feemax I w.1.a p.info g.toNat (room p.info y.f)
    let R := rows H z I p.outs w.1.a (payer H z I w.1.a (vr w.1.a) p.info) (a, g.toNat) (P.em p.info y.r) fm
    let c := (List.range (R.length - 1)).map (rkAt H z p.info R); let fw := fwAt H z p.info R (R.length - 1)
    let e : Ent := ⟨z, l.map fun x => (mk H x.1.2.N.rcm (nk H (vr x.2.1.a) (x.2.1.idx ω x.1.1)) (hn H .cm x.1.2.N), x.1.2.born H L),
      p.outs, a, g.toNat, p.v, p.info, p.memo, c, fw, P.em p.info y.r, fm,
      txid H ⟨(perm c).map (c.getD · 0), fw, p.v, p.info, p.memo⟩⟩
    if (e.n ≤ P.nmax ∧ (e.n = 0 → p.v = 0) ∧ p.v.natAbs ≤ P.M ∧ serves w.1.a (ws.tail.map (·.1.a)) p.info) ∧
      (∀ o ∈ p.outs, o.2 ≤ P.M) ∧ ((0 ≤ g ∧ g ≤ P.M) ∧ ∀ c ∈ Dial.top p.info, g ≤ c) ∧
      (l.length = p.ins.length ∧ ∀ x ∈ l, x.2.1.idx ω x.1.1 ≤ x.2.1.n) ∧ (release (U := U) P H e y L).isSome
    then (release P H e y L, [{ w.1 with plans := w.1.plans ++ [(y.u, e)] }], B) else (none, [], B)
  redo y ω _ L ws B := ((ws.head?.bind (·.1.plans.lookup y.u)).bind (release P (Ho ω) · y L), [], B)
  take x ω _ L ws B := (ws.head?.bind fun w =>
    if w.1.idx ω x.1 ≤ w.1.n ∧ x.2.N.pk = x.1 ∧ x.2.N.v ≤ P.M ∧ (x.2.born (Ho ω) L ≤ L.length ∧ (0 < x.2.lo → 0 < x.2.N.v)) ∧
      ∀ y ∈ w.2, (y.1, y.2.N.rcm, hn (Ho ω) .cm y.2.N) ≠ (x.1, x.2.N.rcm, hn (Ho ω) .cm x.2.N)  -- a filing once
    then some (x.2.N.v, x.2.born (Ho ω) L) else none, [], B)
  ask x lo hi ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let y := x.elim (fun x => (w.1.idx ω x.1, x.2.N.rcm, hn (Ho ω) .cm x.2.N)) (0, ·, 0)   -- decoy d: rcm = d at the inner address
    let q := (List.range' lo (hi - lo)).map fun i => (i, Ho ω .nf [mk (Ho ω) y.2.1 (nk (Ho ω) (ω (.atom (2 * w.1.a))) y.1) y.2.2, i])
    (some ⟨[q], none⟩, [{ w.1 with reqs := w.1.reqs ++ [(t, q)] }], B)
  hear s y _ _ L ws B := (some (⟨[], none⟩, (ws.head?.bind (·.1.reqs.lookup s)).any (P.hear · y L)), [], B)
  serve _ _ _ _ _ B := (some [], [], B)
  build k l _ _ L _ B := let ys : List Body := l.map fun x => lift P L (x.elim id id)   -- up to order
    if (∀ Y ∈ l.filterMap (·.getLeft?), Verifies P L B Y) ∧ (k = .merged → ∀ Y ∈ ys, ∀ Z ∈ ys, Y.r = Z.r) ∧
      (vals ys).length ≤ P.cap ∧ (marks ys).Nodup ∧ (ys.map fun Y => (Y.sg.fw, Y.f)).Nodup                   -- nullifiers are new
    then (some ys, [], (ys.map (wd P) : List Obj) + B) else (none, [], B)
  valid b _ L B := valid P L b B
  has b Y _ _ _ := holds P b Y
  hand Y B := (Y, ([wd P Y] : List Obj) + B)
  call c ω L B := match c with
    | .ask c => ((c.val (Ho ω), B), B)
    | .step w D => let B := (step P D (D.map (·.val (Ho ω))) L B w).elim B (· ::ₘ B); ((0, B), B)
/-- each payment seen or named passes the test g on both sides or on neither -/
def Both (g : Fin U → List (Fin U) → List Nat → Bool) (C : Pub (sig U)) (q : Query (sig U)) : Bool :=
  ∀ y ∈ C.vers false q, ∀ p ∈ (C.pays ++ C.news q).lookup y.u,
    g (p false).w ((C.K false).owners (p false).ins) (p false).info = g (p true).w ((C.K true).owners (p true).ins) (p true).info
def form (y : Ver) : Frm := ⟨y.u, P.ix y.r, y.f⟩                              -- a form by index
/-- the history by index: versions whose form is shown, and whose form by index is booked on both sides -/
def lagged (C : Pub (sig U)) (q : Query (sig U)) : Hist (sig U) := { C.add P.E q with forms :=
  ((C.pre false q).vers.filter fun y => y.form P.E ∈ (C.add P.E q).forms ∧ form P y ∈ (C.pre true q).vers.map (form P)).map (form P) }
/-- Lag: the clause J holds by index too, and a Build names the same forms by index -/
def Lag (C : Pub (sig U)) (q : Query (sig U)) : Bool := match q with
  | .seen i β => (i false).common.length = 1 ∨ J (lagged P C q) β
  | .build k _ β => J (lagged P C q) β ∧ (k ≠ .none → ((C.vers false q).map (form P)).Perm ((C.vers true q).map (form P)))
  | _ => true
def inTime (K : Book (sig U)) : Ins (sig U) → Bool
  | .redo u r _ => ∀ p ∈ K.pays.lookup u, ∀ k ∈ P.last p.info, ∃ y ∈ K.vers.find? fun y : Ver => y.u = u, P.ix r ≤ P.ix y.r + k | _ => true
/-- Last epoch: a Redo stays within the bound set at its Pay -/
def Life (C : Pub (sig U)) : Query (sig U) → Bool | .seen i _ => ∀ d, inTime P (C.K d) (i d) | .unseen d i => inTime P (C.K d) i | _ => true
def capped (K : Book (sig U)) : Ins (sig U) → Bool
  | .pay _ p _ f => (∀ c ∈ room p.info f, f ≤ c) ∧ ∀ c ∈ Dial.top p.info, p.rest K 0 ≤ c
  | .redo u _ f => ∀ p ∈ K.pays.lookup u, ∀ g ∈ Dial.cap p.info, ∃ y ∈ K.vers.find? fun y : Ver => y.u = u, f ≤ g y.f | _ => true
/-- Fee cap: each fee stays within the cap set at its Pay (folded); rest + fee stays within top (default plan) -/
def Cap (C : Pub (sig U)) : Query (sig U) → Bool | .seen i _ => ∀ d, capped (C.K d) (i d) | .unseen d i => capped (C.K d) i | _ => true
def X (C : Pub (sig U)) (q : Query (sig U)) : Bool := ((Life P C q && Cap C q) && Both serves C q) && (P.d = 0 || Lag P C q)
end PrivacyGame.PrimeOpaque
