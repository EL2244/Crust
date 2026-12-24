import InBand.PrivacyGame
import Mathlib.Logic.Equiv.List
import Ledger.LeakOffBadTerms
import PrunedLedger.HidingMoves
/-! # The prime design (ψ is the txid, here m) in band, as a simplified model of the builder of checked memos; ideal encryption; a cell is H(note, coin, key,
text), key number kx k for address k, k sorted cells with fillers; a table that only Take, Pay, Ask and dec read lists the cells. H is a random oracle on tags. The public digests
m, M, d, f, a, aF, wd are the records that they hash; an anchor is its height. The box lists the headers that A holds. -/
namespace PrunedLedger.Tag   -- the tags of the scheme, on top of the common tags
abbrev pol := pub
abbrev hv := hn
abbrev bt := key
abbrev fb := rho
abbrev wf := link   -- F, by arity
abbrev fcw := fee
abbrev fm := gap
abbrev th := rng
abbrev be := own
abbrev k := acts
abbrev ek := nd
abbrev fr := acts
abbrev cg := an
abbrev on := msg
end PrunedLedger.Tag
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
/-- the epoch flag (off: the change hashes 0 for its epoch); alg, t, kr of each account: any words, known to A; the transparent
inputs in info: id, and the honest account whose key must sign it (none: A's; a shared account has none); the key of address k -/
class Dial where
  (ep : Bool) (pol : Nat → Nat × Nat × Nat) (tin : List Nat → List (Nat × Option Nat)) (kx : Nat → Nat)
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
inductive Key | A (q : Nat) | tg (q : Nat) (b : Bool) | chg | fw | X (c : Option Bool) deriving DecidableEq   -- X: the change output's rk, cm, pad
def kA (o : Option Nat) : Key := o.elim (.X none) .A
def kT (o : Option Nat) (b : Bool) : Key := o.elim (.X b) (.tg · b)
/-- the n slots and the change output (none), rk ascending -/
def ord (n : Nat) (wd : Key → Nat) : List (Option Nat) := (none :: (List.range n).map some).insertionSort fun a b => wd (kA a) ≤ wd (kA b)
def body (n : Nat) (v : Int) (info memo : List Nat) (r f : Nat) (wd : Key → Nat) : Body :=
  ⟨⟨(ord n wd).map (wd <| kA ·), wd .fw, v, info, memo⟩, r, (ord n wd).map fun q => (wd (kT q false), wd (kT q true)), f, wd .chg⟩
/-- a member of a group: signer, kind (0 spend, 1 output, 2 fee), policy, a spend's ak; id: a spend's cm, the fee note's feemax; note (no ψ yet unless spent) -/
structure Row (W : Type) where (who kind : Nat) (avk ak id : W) (N : Note W)
variable [Dial]
def funders (info : List Nat) : List Nat := (Dial.tin info).filterMap (·.2)
def ids (info : List Nat) : List Nat := ((Dial.tin info).filter (·.2.isSome)).map (·.1)
def me (e : Nat) : Nat := if Dial.ep then e else 0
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
def coin (z : W) (role i : Nat) : W := H .co [z, role, i]                   -- roles: 0 throw-away policy, 3 z (fresh root); 1 r, 2 mu, 4 + k word k of the memo
def ek (vr : W) (k : Nat) : W := H .ek [H .bt [vr, ♯0, k]]                  -- the transmission key
def plain (N : Note W) (c : W) (x : W × Nat) : List W := [N.rcm, c, N.pk, N.v, x.1, x.2]   -- note less ψ, coin, key, text
def root (vr z : W) : W := H .wf [H .bt [vr], z]                            -- F(ok; z): all other coins hang on it
def mint (z ψ : W) (i : Nat) (o : W × Nat) : Note W := ⟨o.1, o.2, ψ, coin H z 1 i⟩
def fin (x : Nat) (N : Note W) : Note W := { N with rcm := H .wf [N.rcm, N.v, x] }   -- mint holds r; rcm = F(r; v, text)
def change (rcm fw : W) (e : Nat) (o : W × Nat) : Note W := ⟨o.1, o.2, fw, H .cg [rcm, me e]⟩
def once (avk : W) (m : Sg) : W := H .on [avk, H .tx (m.ser.map (♯·))]
/-- owners sign their spends; outputs and fee note o go to the group of the funder, else of a spending owner (payer a
first), else of a throw-away policy -/
def payer (z : W) (ins : List (Row W)) (a : Nat) (vr : W) (info : List Nat) : W :=
  ((ins.find? (·.who = (funders info).headD a)).or (if funders info = [] then ins.head? else none)).elim
    (if funders info = [] then H .pol [♯0, ♯1, coin H z 0 0, coin H z 0 1] else avk H a vr) (·.avk)
def rows (z : W) (ins : List (Row W)) (outs : List (W × Nat)) (a : Nat) (p : W) (o : W × Nat) (em : Option Nat) (fm : Nat) (tx : Nat → Nat) := ins ++
  outs.zipIdx.map (fun x => ⟨a, 1, p, ♯0, ♯0, fin H (tx x.2) (mint H z ♯0 (x.2 + 1) x.1)⟩) ++ [⟨a, 2, p, ♯0, ♯fm, o.1, o.2, ♯(code em), H .fr [z]⟩]
def xrow (z : W) (a : Nat) (p : W) (o : W × Nat) : Row W := ⟨a, 1, p, ♯0, ♯0, fin H 0 (mint H z ♯0 0 o)⟩   -- the change output
variable (z : W) (info : List Nat) (l : List (Row W)) (j : Nat)
def row : Row W := l.getD j ⟨0, 0, ♯0, ♯0, ♯0, .zero⟩
def drv (t : Tag) : W := H t [z, j]                                          -- theta_j, k_j: fresh words of the hosts
def au : W := let x := row l j; H .ak [x.avk, H .be (drv H z j .k :: if x.kind = 2 then (ids info).map (♯·) else [])]
def rkAt : W := let x := row l j; rk H (x.kind = 0) (drv H z j .th)
  (if x.kind = 0 then [x.id] else [x.N.rcm, x.N.pk, ♯x.N.v]) (if x.kind = 0 then x.ak else au H z info l j)
def fwAt : W := fcw H (row l j).N (row l j).id (au H z info l j)
end
/-- Own inputs: the record is the signer's, so the payer's device holds every spent note and every input under an honest key -/
def serves {U} (a : Fin U) (l : List (Fin U)) (info : List Nat) : Bool := ∀ x ∈ funders info ++ l.map (·.1), x = a.1
/-- words of the memo for n actions -/
def cnt (n : Nat) (info : List Nat) : Nat := max 1 (n - if Dial.tin info = [] then 5 else 4) + 4
/-- a kept plan: coins, inputs (mk, height of the filing), outputs with (key, text), fee note (address, w), approved rk by action, fcw; change output: worth x, rk cx -/
structure Ent where (z0 z : Nat) (ins outs eks : List (Nat × Nat)) (a a' w : Nat) (v : Int) (info memo c : List Nat) (fw : Nat) (em : Option Nat) (fm x cx t : Nat)
abbrev Ad := Nat × Nat                                                      -- pk, ek
scoped instance (priority := high) : BEq Ad := instBEqOfDecidableEq
abbrev Op := Note Nat × Nat ⊕ Sg × Nat                            -- a note and coin, or a place: signed part, index
abbrev Tab := List (Nat × List Nat)
def parse (F : List Nat → Nat) (ψ : Nat) (a : Ad) : List Nat → Option (Note Nat) | [r, _, p, v, k, x] => if k = a.2 then some ⟨p, v, ψ, F [r, v, x]⟩ else none | _ => none
/-- decryption under the key of the address alone; ψ is the txid of the place -/
def note (H : Hash Nat) (T : Tab) (x : Ad × Op) : Option (Note Nat) :=
  x.2.elim (some ·.1) fun y => (y.1.memo[y.2]?.bind (T.lookup ·)).bind (parse (H .wf) (txid H y.1) x.1)
def tabled (D : List Call) (vs : List Nat) : Tab := (D.zip vs).filterMap fun x => if x.1.1 = .cell then some (x.2, x.1.2) else none
variable (P : Par) {U : Nat} (H : Hash Nat)
def Ent.n (e : Ent) : Nat := e.ins.length + e.outs.length
def Ent.out (e : Ent) (k : Nat) : Note Nat := mint H e.z e.t (k + 1) (e.outs.getD k (0, 0))           -- ψ = t; with r, as cells and openings hold it
def Ent.note (e : Ent) (k : Nat) : Note Nat := fin H (e.eks.getD k (0, 0)).2 (e.out H k)
def Ent.tg (e : Ent) (b : Bool) (k : Nat) : Nat :=                          -- cm; the pad hashes rk in the place of ψ
  if b then hn H .pad { e.note H k with ψ := e.c.getD (e.ins.length + k) 0 } else hn H .cm (e.note H k)
def Ent.xn (e : Ent) : Note Nat := fin H 0 (mint H e.z e.t 0 (e.a, e.x))
def Ent.act (e : Ent) (q : Nat) : Nat := (perm e.c).getD q 0                 -- the action at place q: rk ascending
def Ent.word (e : Ent) (ep f : Nat) : Key → Nat
  | .A q => e.c.getD (e.act q) 0 | .chg => hn H .cm (change H (H .fr [e.z]) e.t ep (e.a, e.w - f)) | .fw => e.fw
  | .X none => e.cx | .X (some false) => hn H .cm (e.xn H) | .X (some true) => hn H .pad { e.xn H with ψ := e.cx }
  | .tg q b => e.ins[e.act q]?.elim (e.tg H b (e.act q - e.ins.length))
      fun x => H .nf [x.1, ep + b.toNat]
def worth (m x w k : Nat) : Nat := if k + 3 = m then x else if k + 2 = m then w else 0
def lay (l : List Nat) : List Nat := l.drop (l.length - 4) ++ (l.take (l.length - 4)).insertionSort (· ≤ ·)   -- header first
def Ent.cell (e : Ent) (k : Nat) : Nat × List Nat :=                        -- entries, fillers, then z, change and feemax masked (ideal words), mark
  let l := plain (e.out H k) (coin H e.z 2 (k + 1)) (e.eks.getD k (0, 0))
  if k < e.outs.length then (H .cell l, l) else (if k + 4 = e.memo.length then coin H e.z0 3 0 else coin H e.z (k + 4) (worth e.memo.length e.x e.w k), [])
def Ent.tab (e : Ent) : Tab := (List.range e.memo.length).map (e.cell H)
def Ent.cells (e : Ent) : List Nat := lay ((e.tab H).map (·.1))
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
inductive Own | ask (c : Call) | step (w : Wit) (D : List Call) | dec (d c : Nat)
/-- what the holder of key k reads in a cell: 0, or 1 + the code of its plaintext -/
def rd (k : Nat) (g : Option (List Nat)) : Nat := (g.filter (·[4]? = some k)).elim 0 (Encodable.encode · + 1)
structure Wal (U : Nat) where (a : Fin U) (n : Nat) (plans : List (Nat × Ent)) (reqs : List (Nat × List (Nat × Nat)))
abbrev sig (U : Nat) : Sig := ⟨Fin U, K Tag Nat, Multiset Obj × Tab, Wal U, Ad, List Nat, Body × Tab, Body, Op,
  List (Nat × Nat), List Nat, List Body, Multiset Body, Own, Nat × Multiset Obj⟩
abbrev Ho (ω : K Tag Nat → Nat) : Hash Nat := fun t a => ω (.call t a)
def adv (ω : K Tag Nat → Nat) (w : Fin U) (k : Nat) : Ad := (pk (Ho ω) w (ω (.atom (2 * w))) k, ek (Ho ω) (ω (.atom (2 * w))) (Dial.kx k))
def Wal.idx (ω : K Tag Nat → Nat) (w : Wal U) (a : Ad) : Nat := ((List.range (w.n + 1)).map (adv ω w.a)).idxOf a   -- the atom is vr
def born (L : Led) (c : Nat) : Nat := L.findIdx (c ∈ vals ·) + 1              -- the first filing; later ones are not credited
def made (e : Ent) (r f : Nat) : Made (sig U) := let Y := body e.n e.v e.info (e.cells H) r f (e.word H (P.ix r) f)
  ⟨(Y, e.tab H), (List.range e.outs.length).map fun k => .inl (e.out H k, coin H e.z 2 (k + 1)),
    (List.range e.outs.length).map fun k => .inr (Y.sg, (e.cells H).idxOf (e.cell H k).1), (e.a, e.a'),
    .inl (e.xn H, 0)⟩   -- the rest is the change output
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
  box := (0, [])
  new _ _ a := ⟨a, 0, [], []⟩
  addr ω _ _ ws B := (ws.head?.map fun w => adv ω w.1.a (w.1.n + 1),
    ws.map fun w => { w.1 with n := w.1.n + 1 }, B)
  wake _ _ _ _ B := (some ⟨[], none⟩, [], B)
  pay y p ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let ins := p.ins.map fun x => (x.1, (note (Ho ω) B.2 x).getD .zero); let outs := p.outs.map fun o => (o.1.1, o.2)
    let H := Ho ω; let l := ins.zip ws.tail                                  -- each input with its owner
    let g := ((ins.map (·.2.v)).sum : Nat) - ((p.outs.map (·.2)).sum : Nat) - p.v
    let vr (a : Fin U) := ω (.atom (2 * a)); let z0 := ω (.atom (2 * t + 1)); let z := root H (vr w.1.a) (coin H z0 3 0); let a := adv ω w.1.a 0
    let I := l.map fun x => Row.mk x.2.1.a 0 (avk H x.2.1.a (vr x.2.1.a)) (ak H x.2.1.a (vr x.2.1.a) (x.2.1.idx ω x.1.1))
      (hn H .cm x.1.2) x.1.2
    let ek := (p.outs.map (·.1.2)).zip p.txts
    let π := payer H z0 I w.1.a (vr w.1.a) p.info
    let R := rows H z I outs w.1.a π (a.1, y.f) (P.em p.info y.r) y.f fun k => (ek.getD k (0, 0)).2
    let cx := rkAt H z p.info (R ++ [xrow H z w.1.a π (a.1, g.toNat - y.f)]) R.length
    let c := (List.range (R.length - 1)).map (rkAt H z p.info R); let fw := fwAt H z p.info R (R.length - 1)
    let e : Ent := ⟨z0, z, l.map fun x => (mk H x.1.2.rcm (nk H (vr x.2.1.a) (x.2.1.idx ω x.1.1)) (hn H .cm x.1.2), born L (hn H .cm x.1.2)),
      outs, ek, a.1, a.2, y.f, p.v, p.info, p.memo,
      c, fw, P.em p.info y.r, y.f, g.toNat - y.f, cx, 0⟩
    let tx : Nat := txid H ⟨(cx :: (perm c).map (c.getD · 0)).insertionSort (· ≤ ·), fw, p.v, p.info, Ent.cells H e⟩; let e : Ent := { e with t := tx }   -- cells do not read t
    if (e.n < P.nmax ∧ p.memo.length = cnt (e.n + 1) p.info ∧ p.v.natAbs ≤ P.M ∧ serves w.1.a (ws.tail.map (·.1.a)) p.info) ∧
      (∀ o ∈ p.outs, o.2 ≤ P.M) ∧ ((0 ≤ g ∧ g ≤ P.M) ∧ y.f ≤ g ∧ (∀ o ∈ p.outs, 0 < o.2) ∧ p.outs.length + 4 ≤ p.memo.length) ∧ p.outs.length ≤ p.memo.length ∧
      (l.length = p.ins.length ∧ ∀ x ∈ l, x.2.1.idx ω x.1.1 ≤ x.2.1.n) ∧ (release (U := U) P H e y L).isSome
    then (release P H e y L, [{ w.1 with plans := w.1.plans ++ [(y.u, e)] }], B) else (none, [], B)
  redo y ω _ L ws B := ((ws.head?.bind (·.1.plans.lookup y.u)).bind (release P (Ho ω) · y L), [], B)
  take x ω _ L ws B := (ws.head?.bind fun w => (note (Ho ω) B.2 x).bind fun N =>
    let key (N : Note Nat) := (N.rcm, hn (Ho ω) .cm N)
    if x.2.elim (fun _ => w.1.idx ω x.1 == 0) (fun y => y.1 ∈ L.flatten.map (·.sg)) ∧   -- the rest, or a place on L
      w.1.idx ω x.1 ≤ w.1.n ∧ N.pk = x.1.1 ∧ N.v ≤ P.M ∧ born L (hn (Ho ω) .cm N) ≤ L.length ∧
      ∀ y ∈ w.2, (y.1, (note (Ho ω) B.2 y).map key) ≠ (x.1, some (key N))            -- a filing once
    then some (N.v, born L (hn (Ho ω) .cm N)) else none, [], B)
  ask x lo hi ω t L ws B := ws.head?.elim (none, [], B) fun w =>
    let y := x.elim (fun x => let N := (note (Ho ω) B.2 x).getD .zero; (w.1.idx ω x.1, N.rcm, hn (Ho ω) .cm N)) (0, ·, 0)   -- decoy d: rcm = d
    let q := (List.range' lo (hi - lo)).map fun i => (i, Ho ω .nf [mk (Ho ω) y.2.1 (nk (Ho ω) (ω (.atom (2 * w.1.a))) y.1) y.2.2, i])
    (some ⟨[q], none⟩, [{ w.1 with reqs := w.1.reqs ++ [(t, q)] }], B)
  hear s y _ _ L ws B := (some (⟨[], none⟩, (ws.head?.bind (·.1.reqs.lookup s)).any (P.hear · y L)), [], B)
  serve _ _ _ _ _ B := (some [], [], B)
  build k l _ _ L _ B := let ys : List Body := l.map fun x => lift P L (x.elim id (·.1))   -- up to order
    if (∀ Y ∈ l.filterMap (·.getLeft?), Verifies P L B.1 Y) ∧ (k = .merged → ∀ Y ∈ ys, ∀ Z ∈ ys, Y.r = Z.r) ∧
      (vals ys).length ≤ P.cap ∧ (marks ys).Nodup ∧ (ys.map fun Y => (Y.sg.fw, Y.f)).Nodup                   -- nullifiers are new
    then (some ys, [], (ys.map (wd P) : List Obj) + B.1, B.2 ++ (l.filterMap (·.getRight?)).flatMap (·.2)) else (none, [], B)
  valid b _ L B := valid P L b B.1
  has b Y _ _ _ := holds P b Y.1
  hand Y B := (Y.1, ([wd P Y.1] : List Obj) + B.1, B.2 ++ Y.2)
  call c ω L B := match c with
    | .ask c => ((c.val (Ho ω), B.1), B.1, B.2 ++ tabled [c] [c.val (Ho ω)])
    | .dec d c => ((rd (Ho ω .ek [d]) (B.2.lookup c), B.1), B)               -- d opens the cells under H(d)
    | .step w D => let vs := D.map (·.val (Ho ω)); let B' := (step P D vs L B.1 w).elim B.1 (· ::ₘ B.1)
      ((0, B'), B', B.2 ++ tabled D vs)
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
def adrs (K : Book (sig U)) (w : Fin U) : List (Ad ⊕ Nat) := (K.adr.filter (·.2 = w)).map (·.1)
/-- the seen addresses that share the key of the next address -/
def kin (K : Book (sig U)) : Ins (sig U) → List Ad
  | .addr w => ((adrs K w).zipIdx.filter fun x => Dial.kx (x.2 + 1) = Dial.kx ((adrs K w).length + 1)).filterMap (·.1.getLeft?) | _ => []
/-- Shared keys: they are the same on both sides -/
def Keys (C : Pub (sig U)) : Query (sig U) → Bool | .seen i _ => ∀ d, kin (C.K d) (i d) ⊆ kin (C.K (!d)) (i (!d)) | _ => true
def inTime (K : Book (sig U)) : Ins (sig U) → Bool
  | .redo u r _ => ∀ p ∈ K.pays.lookup u, ∀ k ∈ P.last p.info, ∃ y ∈ K.vers.find? fun y : Ver => y.u = u, P.ix r ≤ P.ix y.r + k | _ => true
/-- Last epoch: a Redo stays within the bound set at its Pay -/
def Life (C : Pub (sig U)) : Query (sig U) → Bool | .seen i _ => ∀ d, inTime P (C.K d) (i d) | .unseen d i => inTime P (C.K d) i | _ => true
def oneFee (K : Book (sig U)) : Ins (sig U) → Bool
  | .pay _ p .. => (∀ o ∈ p.outs, 0 < o.2.2.2) ∧ p.outs.length + 4 ≤ p.memo.length
  | .redo u _ f => ∃ y ∈ K.vers.find? fun y : Ver => y.u = u, f = y.f | _ => true
/-- Three clauses. Nonzero: each line has value. Shape: the lines fit the entries. One fee: a Redo names the fee of its Pay -/
def Fee (C : Pub (sig U)) : Query (sig U) → Bool | .seen i _ => ∀ d, oneFee (C.K d) (i d) | .unseen d i => oneFee (C.K d) i | _ => true
def X (C : Pub (sig U)) (q : Query (sig U)) : Bool := inBand q && Keys C q && ((Life P C q && Fee C q) && Both serves C q) && (P.d = 0 || Lag P C q)
end PrivacyGame.PrimeChecked
