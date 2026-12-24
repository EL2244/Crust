import LedgerRules.RecursiveNode
/-! Keys, device, Build, Prove (first proof, Reprove, Bump), Scan, strangers.
    All pure functions of keys, request, coins and advice; advice comes from public data (Arch). -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)

structure Note (W : Type) where
  (pk psi rcm : W)
  v : U
  deriving DecidableEq
/-- What a host holds for address j: authority word, blind, nullifier key, key hk. -/
structure PK (W : Type) where (au bl nk hk : W)
def key (sd : W) (r j : Nat) : W := o.H DomainTagNumber.key [sd, o.num r, o.num j]
/-- from the authority word and the view root vr, which the host holds -/
def pakV (au vr : W) (j : Nat) : PK W := ⟨au, key o vr 1 j, key o vr 2 j, key o vr 3 0⟩
def pak (sd : W) (j : Nat) : PK W := pakV o (Au.au o sd) (key o sd 4 0) j
def PK.hd (k : PK W) : W := owOf (val o) k.au k.bl
def PK.pk (k : PK W) : W := o.H DomainTagNumber.pk [u (val o) P .i_pk_o (k.hd o), o.H DomainTagNumber.nk [k.nk]]
def Note.cm (n : Note W) : W := cmOf (val o) (kOf (val o) n.rcm n.pk) n.psi n.v
def PK.mkk (k : PK W) (n : Note W) : W := mkOf (val o) P k.nk (k.hd o) n.rcm n.psi
def ofInt (z : Int) : U := .ofNat (z % 2 ^ 64).toNat

/-- An action as a device sees it. -/
structure Act (W : Type) where
  sp : Bool
  nt : Note W
  th : W
  vr : Option (Row W U Bool) := none    -- a virtual action
  deriving DecidableEq
def Act.a (h : W) (a : Act W) : W := match a.vr with
  | some r => P.vt.a (val o) h r | none => desc (val o) P a.sp a.th (a.nt.cm o)
/-- A cell as a device sees it; fee = (pk, rcm, w, cap). -/
structure Cell (W : Type) where
  acts : List (Act W)
  blinds : List W         -- the cell's blinding words bl, one per slot
  (z rho : W)
  (s x1 : U)
  owed : Bool
  fee : Option (W × W × U × U)
  deriving DecidableEq
def alOf (z : W) (lo hi : U) : W := o.H DomainTagNumber.al [z, u (val o) P .i_al_rng ((val o).n2 lo hi)]
def Cell.as (au : W) (c : Cell W) : List W :=
  (c.acts.zipIdx.map fun y => y.1.a o P (owOf (val o) au (c.blinds.getD y.2 au))) ++ .replicate (P.C - c.acts.length) (zero o) ++
  [match c.fee with | some f => feeDesc (val o) P (kOf (val o) f.2.1 f.1) f.2.2.1 f.2.2.2 | none => zero o]
def Cell.link (au : W) (lo hi : U) (c : Cell W) : Link W U Bool :=
  ⟨rkOf (val o) P (alOf o P c.z lo hi) (c.blinds.map (owOf (val o) au)), o.H DomainTagNumber.B (c.as o P au), c.rho, c.s, c.x1, c.owed⟩
/-- A foreign output shown as a condition: action i of cell j. -/
structure Cond (W : Type) where
  (j i : Nat)
  lk : Link W U Bool
  as : List W
  nt : Note W
  th : W
  deriving DecidableEq
structure SReq (W : Type) where
  hd : Hd W
  lo : Nat
  cells : List (Cell W)
  conds : List (Cond W)
  tau : Option W := none  -- the host's one-plan account, for a range of outputs only
  deriving DecidableEq
def SReq.hi (q : SReq W) : Nat := q.lo + q.cells.length
def SReq.acts (q : SReq W) (sp : Bool) : List (Note W) := ((q.cells.flatMap (·.acts)).filter fun a => a.vr.isNone && a.sp == sp).map (·.nt)
def SReq.fee (q : SReq W) : Option (W × W × U × U) := q.cells.getLast?.bind (·.fee)
def SReq.chg (q : SReq W) : Option (Note W) :=
  q.fee.map fun f => ⟨f.1, u (val o) P .i_cmF_A (q.hd.As.getD (q.hi - 1) (zero o)), f.2.1, f.2.2.1⟩
def SReq.msg (q : SReq W) : W := msgOf (val o) P (q.hd.m o P) (.ofNat q.lo) (.ofNat q.hi)
def sumV (l : List (Note W)) : Int := (l.map fun n => (n.v.toNat : Int)).sum
def SReq.plain (q : SReq W) : Bool := q.cells.all (·.acts.all (·.vr.isNone))
def SReq.net (q : SReq W) : Int := sumV (q.acts true) - sumV (q.acts false) - sumV (q.chg o P).toList
/-- dLife (slot 77): an approval ends, by its public expiry or by the hidden last index of one of its cells -/
def SReq.ends (q : SReq W) : Bool := q.hd.till != 0 || q.cells.any (·.x1 != 0 - 1)
def SReq.cks (chk : W → SReq W → Bool) (sd : W) (q : SReq W) : List (Ck × Bool) := let au := q.tau.getD (Au.au o sd)
  [(.dCell, q.cells.zipIdx.all fun (c, i) =>
      q.hd.As[q.lo + i]? == some ((c.link o P au (.ofNat q.lo) (.ofNat q.hi)).cell (val o) P)),
   (.dLen, q.hd.short),
   (.dTmp, q.tau.isNone || q.cells.all (·.acts.all fun a => a.vr.isNone && !a.sp)),
   (.dNet, (q.fee.isSome || q.net o P ≤ 0) && (q.hd.coin == 0 || q.net o P ≤ toInt q.hd.vbal)),
   (.dVirt, (q.plain || P.vt.on) && chk sd q),
   (.dFor, q.conds.all fun c => q.hd.As[c.j]? == some (c.lk.cell (val o) P) && c.lk.b == o.H DomainTagNumber.B c.as &&
      c.as[c.i]? == some (desc (val o) P false c.th (c.nt.cm o))),
   (.dDup, (q.conds.all fun c => c.j < q.lo || q.hi ≤ c.j) && (q.conds.map fun c => (c.j, c.i)).Nodup),
   (.dSome, !q.cells.isEmpty && q.cells.all (·.blinds.length == P.C)),
   (.dNet, q.fee.isNone || q.net o P ≤ toInt q.hd.vbal),      -- so no value crosses between ranges
   (.slot 5, q.conds.all fun _ => false),                     -- conditions are for signF only
   (.slot 77, P.win == 0 || q.ends)]
def SReq.display (q : SReq W) : Display (Note W) W :=
  let ins := q.acts true; let outs := q.acts false; let chg := q.chg o P
  { txid := q.hd.m o P, ins, outs, chg, conds := q.conds.map (·.nt), pub := toInt q.hd.vbal, memo := q.hd.memo
    rest := q.hd.n.toNat - (q.cells.flatMap (·.acts)).length - q.conds.length + (if chg.isSome then 0 else 1)
    net := q.net o P, cap := (q.fee.map (·.2.2.2.toNat)).getD 0
    ext := ⟨q.hd.coin, q.hd.till.toNat⟩, last := (q.cells.map (·.x1.toNat + 1)).min? }
/-- Also shown: branch, lane digest, range (lo, hi, c), and which of outputs and change open on address j of the seed. -/
def SReq.more (sd : W) (q : SReq W) (js : List Nat) : U × W × (Nat × Nat × Nat) × List Bool := (q.hd.branch, q.hd.lane, (q.lo, q.hi, q.hd.As.length),
   ((q.acts false ++ (q.chg o P).toList).zip js).map fun y => y.1.pk == (pak o Au sd y.2).pk o P)
/-- The device: seed and request only. chk: the payment protocol's Check (memo, change, virtual actions). -/
def sign (chk : W → SReq W → Bool) (sd : W) (q : SReq W) : Option (Display (Note W) W × List (W × W)) :=
  if (q.cks o P Au chk sd).all fun c => P.off c.1 || c.2 then
    some (q.display o P, if q.tau.isNone then [(Au.au o sd, q.msg o P)] else []) else none

/-- host part of an action: s of an output, key index of a spend, clears rho -/
abbrev HX (W : Type) := W × Nat × Bool
/-- Actions in request order (none: folded into the change), each with bl and host part. -/
structure Draft (W : Type) where
  hd : Hd W
  acts : List (Option (Act W × W × HX W))
  (ck au tr gr rho chg : W)   -- ck: coin key
  (w cap x1 : U)
  rc : Option W := none   -- rcm of the change, if the payment protocol sets it
  db : U := 0             -- first index of the bare key
  bz : Bool := false      -- no input: the bare key is the ground, fixed at close
  sds : List W := []      -- note seeds (closed: old psi, new psi, ..)
def Draft.outs (d : Draft W) : List (Note W) := d.acts.filterMap (·.bind fun y => if y.1.sp || y.1.vr.isSome then none else some y.1.nt)
/-- A plan: the device request, the host words by cell, the opening of the cell before the range. -/
structure Plan (W : Type) where
  dr : Draft W
  q : SReq W
  (au tmp : W)            -- tmp: seed of the one-plan account
  hx : List (List (HX W))
  prev : Link W U Bool
  nw : Bool := true       -- brings rho (false: a later party of a joint bundle)
def insBy (f : α → W) (x : α) : List α → List α
  | [] => [x] | y :: r => if o.lt (f y) (f x) then y :: insBy f x r else x :: y :: r
def parW : List W := [(val o).pk P.branch P.pid P.win P.MAX,
  (val o).pk (.ofNat (P.C + 256 * P.lgE + 65536 * P.dI + 2 ^ 24 * P.dH)) (.ofNat P.L) (.ofNat P.maxN) (.ofNat P.own.toNat),
  (val o).n2 (.ofNat P.lag) (.ofNat P.room)]
/-- cells from sorted actions (action, bl, host part); s and owed run along -/
def mkCells (co : Nat → W) (rho : W) (x1 : U) (fee : Option (W × W × U × U)) (bz : Bool) :
    Nat → U → Bool → List (List (Act W × W × HX W)) → List (Cell W)
  | _, _, _, [] => []
  | j, s, ow, l :: r =>
    let f := if r.isEmpty then fee else none
    let s := l.foldl (fun s a => if a.1.sp then s + a.1.nt.v else s - a.1.nt.v) s - (f.map (·.2.2.1)).getD 0
    let ow := ow && !l.any (·.2.2.2.2) && !(bz && r.isEmpty)
    ⟨l.map (·.1), l.map (·.2.1) ++ (List.range (P.C - l.length)).map (fun i => co (8 * i + 6)), co (8 * j + 5), rho, s, x1, ow, f⟩ ::
      mkCells co rho x1 fee bz (j + 1) s ow r
/-- Build, first half. x: epoch of the tip (for the window); z: fresh coin; live: the spent test;
    vs: virtual actions (bl, row) of the payment protocol, bound in q.memo. -/
def draft (live : W → Bool) (ks : Acct → PK W) (x : Nat) (q : Req (Note W) W) (z : W) (vs : List (W × Row W U Bool) := [])
    (carry : Option W := none) (lane : W := zero o) : Option (Draft W) := do
  let A := val o; let k0 := ks (0, 0); let M := P.MAX.toNat
  let view := o.H DomainTagNumber.dig (parW o P ++ o.H DomainTagNumber.dig (k0.au :: lane :: vs.map fun y => P.vt.a A y.1 y.2) :: o.H DomainTagNumber.mm q.memo :: q.chg ::
    o.num q.ext.coin :: A.pk (ofInt q.pub) (.ofNat q.cap) (.ofNat x) (.ofNat q.ext.till) :: A.n (.ofNat q.ins.length) ::
    q.ins.map (·.2.cm o) ++ q.outs.flatMap fun y => [y.1, o.num y.2.1, y.2.2])
  let ck := o.H DomainTagNumber.ck [k0.hk, z, view]; let co (i : Nat) := o.H DomainTagNumber.co [ck, A.n (.ofNat i)]
  let tot := sumV (q.ins.map (·.2)) - q.pub
  let fold (y : W × Nat × W) := P.own && tot ≤ M && y.1 == q.chg && !(q.ins.isEmpty && q.outs.all (·.1 == q.chg))
  let outs := q.outs.filter (!fold ·); let w := tot - (outs.map fun y => (y.2.1 : Int)).sum
  let n := q.ins.length + outs.length + vs.length
  guard (q.cap + (q.outs.map fun y => (y.2.1 : Int)).sum == tot && w ≤ M && q.pub.natAbs ≤ M &&
    q.ins.length + q.outs.length + vs.length ≤ P.maxN && outs.all (·.2.1 ≤ M) && (q.ins.map (·.2.cm o)).Nodup &&
    q.ins.all (fun y => live ((ks y.1).mkk o P y.2)) &&
    x + P.win.toNat + 1 < UInt64.size && q.ext.coin < 2 ^ 256 && q.ext.till < 2 ^ 32 && q.memo.length ≤ 32768)
  let hd : Hd W := ⟨.ofNat n, [], ofInt q.pub, P.branch, .ofNat q.ext.till, q.ext.coin, lane, q.memo⟩
  let gr ← if carry.isSome then some (zero o) else if hd.coin = 0 then some ((q.ins.head?.map (·.2.cm o)).getD (zero o)) else some (hd.u o)
  let rho := carry.getD (o.H DomainTagNumber.r [co 0, gr])
  let sps := q.ins.zipIdx.map fun (y, i) =>
    some ((⟨true, y.2, co (4 * i + 4), none⟩ : Act W), (ks y.1).bl, zero o, y.1.2, hd.coin == 0 && y.2.cm o == gr)
  let ous := q.outs.zipIdx.map fun (y, i) => let psi := u A P .i_psi (o.H DomainTagNumber.pad [u A P .i_pad_rho rho, co (4 * i + 2)])
    if fold y then none else some ((⟨false, ⟨y.1, psi, o.H DomainTagNumber.rcm [y.2.2, psi], .ofNat y.2.1⟩, co (4 * i + 1), none⟩ : Act W),
      co (4 * i + 3), co (4 * i + 2), 0, false)
  let vts := vs.map fun y => let z := zero o; some ((⟨false, ⟨z, z, z, 0⟩, z, some y.2⟩ : Act W), y.1, z, 0, false)
  pure ⟨hd, sps ++ ous ++ vts, ck, k0.au, co 0, gr, rho, q.chg, ofInt w, .ofNat q.cap, if P.win = 0 ∨ hd.till ≠ 0 then 0 - 1 else .ofNat x + P.win, none,
    .ofNat (x - 1), carry.isNone && hd.coin == 0 && q.ins.isEmpty, q.outs.map (·.2.2)⟩
/-- the ground of a plan with no input reads the last cell's rk, so its notes are fixed at close -/
def Draft.reroot (d : Draft W) (rk : W) : Draft W := let A := val o
  let gr := o.H DomainTagNumber.dk [u A P (.slot 148) rk, A.n (uN A P (.slot 149) d.db)]; let rho := o.H DomainTagNumber.r [d.tr, gr]
  { d with gr, rho, acts := d.acts.zipIdx.map fun (a, i) => a.map fun y => if y.1.vr.isSome then y else
      let psi := u A P .i_psi (o.H DomainTagNumber.pad [u A P .i_pad_rho rho, y.2.2.1])
      ({ y.1 with nt := { y.1.nt with psi, rcm := o.H DomainTagNumber.rcm [d.sds.getD i (zero o), psi] } }, y.2) }
/-- Second half, once a draft: place the actions by ord. low: a word's low limb (the mask). -/
def Draft.close (low : W → U) (d : Draft W) (ord : List Nat) : Option (Plan W) := do
  guard (ord.isPerm (List.range d.acts.length))
  let co (i : Nat) := o.H DomainTagNumber.co [d.ck, o.H DomainTagNumber.dig (d.rc.getD d.ck :: ord.map fun i : Nat => o.num i), (val o).n (.ofNat i)]
  let lay (d : Draft W) := chunks P.C (P.cells d.hd.n.toNat) (ord.filterMap fun i => (d.acts[i]?).join)
  let mk (d : Draft W) := mkCells P co d.rho d.x1 (some (d.chg, d.rc.getD (co 0), d.w, d.cap)) d.bz 0 (low (co 1) - d.hd.vbal) (d.hd.coin == 0) (lay d)
  let tau := if (lay d).flatten.all (fun y => y.1.vr.isNone && !y.1.sp) then some (Au.au o (co 2)) else none; let au := tau.getD d.au
  let lc ← (mk d).getLast?
  let d := if d.bz then d.reroot o P (lc.link o P au 0 (.ofNat (mk d).length)).rk else d
  let ls := lay d; let cells := mk d
  let lks := cells.map (·.link o P au 0 (.ofNat cells.length))
  pure ⟨{ d with hd.memo := [] }, ⟨{ d.hd with As := lks.map (·.cell (val o) P) }, 0, cells, [], tau⟩, au, co 2, ls.map (·.map (·.2.2)), ← lks.getLast?, true⟩
/-- a wallet's uniform order, from the coins -/
def Draft.shuffle (d : Draft W) : List Nat := (List.range d.acts.length).foldr (insBy o fun i => o.H DomainTagNumber.co [d.ck, d.ck, o.num i]) []
/-- a closed plan forgets the request's order and the coin key -/
def Plan.shut (p : Plan W) : Plan W := { p with dr.acts := [], dr.ck := zero o, dr.au := p.au, dr.sds := [] }
def Plan.outs (p : Plan W) : List (Note W) := if p.dr.acts.isEmpty then p.q.acts false else p.dr.outs
/-- list the inputs in wire order, and rename them in the order -/
def wired (q : Req (Note W) W) (ord : List Nat) : Req (Note W) W × List Nat := let k := q.ins.length
  ({ q with ins := ord.filterMap (q.ins[·]?) }, ord.map fun i => if i < k then (ord.filter (· < k)).idxOf i else i)
def build (low : W → U) (live : W → Bool) (ks : Acct → PK W) (x : Nat) (q : Req (Note W) W) (z : W) (vs : List (W × Row W U Bool) := [])
    (lane : W := zero o) : Option (Plan W) := do
  let r := wired q ((← draft o P live ks x q z vs none lane).shuffle o)
  ((← draft o P live ks x r.1 z vs none lane).close o P Au low r.2).map (·.shut o)
/-- Memo and lane digest may be functions of the request's payload and the notes made: no cell word reads them. -/
def Plan.withMemo (p : Plan W) (memo : List W) (lane := p.q.hd.lane) : Plan W := { p with q.hd := { p.q.hd with memo, lane } }

/-- An anchor opening: chain length n and the roots rt, hr, sp. -/
structure Anc (W : Type) where
  n : Nat
  (rt hr sp : W)
def Anc.word (a : Anc W) : W := ancOf (val o) P (.ofNat (P.x a.n)) a.rt a.hr a.sp
def noPath : Path W Bool := .replicate (P.dI + P.dH) (false, zero o)
def noRow : Row W U Bool := let s := P.vt.shape
  ⟨.replicate s.1 (zero o), .replicate s.2.1 0, .replicate s.2.2.1 false, .replicate s.2.2.2 (false, zero o)⟩
def Cell.pos (au : W) (e : U) (c : Cell W) (nk : Nat → W) (hx : List (HX W)) (find : W → Option (Path W Bool)) : Option (List (Pos W U Bool)) :=
  c.blinds.zipIdx.mapM fun (bl, i) => let h := owOf (val o) au bl; let z := zero o
    let p : Pos W U Bool := match c.acts[i]?, hx[i]? with
      | some a, some y => ⟨a.sp, y.2.2, a.vr.isSome, a.nt.v, h, if a.sp then nk y.2.1 else y.1, a.th,
          if a.sp then a.nt.psi else kOf (val o) a.nt.rcm a.nt.pk,
          if a.sp then a.nt.rcm else z, noPath o P, a.vr.getD (noRow o P)⟩
      | _, _ => ⟨false, false, false, 0, h, z, z, z, z, noPath o P, noRow o P⟩
    let l := p.leaf (val o) P c.rho e
    if l.1 then (find l.2).map ({ p with path := · }) else some p
/-- Witnesses of the plan's cells at an anchor. find and hist are advice; a bad answer makes R false. -/
def Plan.wits (p : Plan W) (nk : Nat → W) (an : Anc W) (find : W → Option (Path W Bool))
    (hist : List (Bool × W × U) → Option (List (Row W U Bool))) (sig : List (Row W U Bool)) :
    Option (List (VWit W U Bool × SWit W U Bool)) :=
  let A := val o; let lo : U := .ofNat p.q.lo; let hi : U := .ofNat p.q.hi
  let lks := p.q.cells.map (·.link o P p.au lo hi)
  (p.q.cells.zip (p.hx.zip (lks.zip (p.prev :: lks)))).zipIdx.mapM fun ((c, hx, lk, pv), i) => do
    let pos ← c.pos o P p.au (.ofNat (P.x an.n)) nk hx find
    let bd := p.dr.bz && i + 1 == p.q.cells.length
    let rows ← hist (((pos.map (·.key A P (.ofNat (P.x an.n)))).zipIdx).map fun y => if bd && y.2 == 0 then (true, p.dr.gr, p.dr.db) else y.1)
    let f := c.fee.getD (zero o, zero o, 0, 0); let al := alOf o P c.z lo hi
    let cu := i == 0 && p.q.hd.coin != 0 && p.dr.gr == p.q.hd.u o; let cl := cu || hx.any (·.2.2) || bd; let z := zero o
    pure (⟨.ofNat (P.x an.n), an.rt, an.hr, an.sp, al, c.rho, if cl then p.dr.tr else z, if cl then p.dr.gr else z, i == 0 && p.nw, cu,
      c.x1, pos, pv, kOf A f.2.1 f.1, f.2.2.1, f.2.2.2, rows, bd, p.dr.db⟩, ⟨p.au, al, lk.rest A P, c.blinds, lo, hi, sig⟩)
def atFee (n : Note W) (f : Nat) : Note W := { n with v := .ofNat (n.v.toNat - f) }
def Plan.body (p : Plan W) (x fee : Nat) (ws : List (VWit W U Bool × SWit W U Bool)) : Body W :=
  { p.q.hd with
    x := .ofNat x, fee := .ofNat fee, cmF := ((p.q.chg o P).map fun n => (atFee n fee).cm o).getD (zero o)
    pairs := (ws.flatMap fun w => w.1.pos.map fun y => (y.g0 (val o) P Hs w.1.rho w.1.e, y.g1 (val o) P Hs w.1.rho w.1.e)).take
      p.q.hd.n.toNat ++ if p.q.hd.bare (.ofNat fee) then ws.getLast?.toList.map fun w =>
        (Hs.Nf (val o) (w.1.dk (val o) P) w.1.e, Hs.Nf (val o) (w.1.dk (val o) P) (w.1.e + 1)) else [] }

/-- Public data, oldest block first: leaves, views, anchor openings (index = chain length). -/
structure Arch (W X : Type) where
  st : St W X
  (leaves : List (List W)) (views : List (View W)) (ancs : List (Anc W))
def Arch.init : Arch W (Hs.S W) := ⟨genesis o P Hs, [], [], [⟨0, zero o, Hs.root o Hs.init, zero o⟩]⟩
def Arch.push (a : Arch W (Hs.S W)) (b : Blk W) (ms : List W := []) : Arch W (Hs.S W) := match apply o P Hs a.st b ms with
  | .error _ => a
  | .ok s => ⟨s, a.leaves ++ [b.leaves ++ ms], a.views ++ [b.view o P ms],
      a.ancs ++ [⟨s.n, s.fr.root o DomainTagNumber.nd, Hs.root o s.hs, (a.st.sp o P).root o DomainTagNumber.sp⟩]⟩
def arch (ch : List (Blk W)) : Arch W (Hs.S W) := ch.foldr (fun b a => a.push o P Hs b) (Arch.init o P Hs)
def Arch.find (a : Arch W X) (n : Nat) (x : W) : Option (Path W Bool) := do
  let h ← (a.leaves.take n).findIdx? (·.contains x); let l := a.leaves.getD h []
  pure (pathOf o DomainTagNumber.nd P.dI l (l.idxOf x) ++ pathOf o DomainTagNumber.nd P.dH ((a.views.take n).map (·.root)) h)
/-- evidence that anchor n0 lies under anchor n, of the same index or the next -/
def Arch.lift (a : Arch W X) (n0 n : Nat) : Option (LWit W U Bool) := do
  let t ← a.ancs[n]?; let x := P.x n; let d := P.lgE + 1
  let cur := (a.ancs.take n).filter fun y => P.x y.n = x; let old := a.ancs.filter fun y => P.x y.n + 1 = x
  let (l, r) := if P.x n0 = x then (cur, old) else (old, cur)
  let i ← l.findIdx? (·.n = n0); let b ← l[i]?
  pure ⟨b.word o P, .ofNat x, t.rt, t.hr, t.sp,
    pathOf o DomainTagNumber.sp d (l.map (·.word o P)) i ++ [(P.x n0 == x, root o DomainTagNumber.sp d (r.map (·.word o P)))]⟩
/-- no accepted action shows a pair of mk -/
def Arch.live (a : Arch W X) (mk : W) : Bool :=
  let nf := (List.range (P.x a.views.length + 1)).map fun j => Hs.Nf (val o) mk (.ofNat j)
  a.views.all (·.pairs.all fun g => nf[g.1]? != some g.2.1)
abbrev Stp (W : Type) := Step (Fact W) (Wit W) (W × LWit W U Bool)
def proveWith (an : Anc W) (find : W → Option (Path W Bool)) (hist : List (Bool × W × U) → Option (List (Row W U Bool)))
    (live : W → Bool) (nk : Nat → W) (p : Plan W) (sig : List (Row W U Bool)) (fee : Nat) : Option (Pack W × List (Stp W)) := do
  let ws ← p.wits o P nk an find hist sig
  guard (fee < UInt64.size && ws.all (·.1.pos.all fun y => let k := y.key (val o) P (.ofNat (P.x an.n)); !k.1 || live k.2.1) && (!p.dr.bz || live p.dr.gr))
  let b := p.body o P Hs (P.x an.n) fee ws
  guard (ws.zipIdx.all fun (w, k) => (R o P Hs box (.v (b.vpub o P (an.word o P) k)) (.v [] w.1)).isSome)   -- bad advice, fee or window
  pure ([(b, an.n, an.word o P)], ws.zipIdx.flatMap fun (w, k) =>
    [.own (.v (b.vpub o P (an.word o P) k)) (.v [] w.1), .own (.s (b.spub o P k)) (.s w.2)])
def prove (a : Arch W X) (nk : Nat → W) (p : Plan W) (sig : List (Row W U Bool)) (fee n : Nat) : Option (Pack W × List (Stp W)) :=
  a.ancs[n]?.bind fun an => proveWith o P Hs an (a.find o P n) (Hs.build o (a.views.take n)) (a.live o P Hs) nk p sig fee
/-- Host policy with no memory: anchor D blocks below the tip; younger notes wait; a form still alive is resent. -/
def Par.ancAt (n : Nat) : Nat := n - P.D
def Par.ripe (born n : Nat) : Bool := born < P.ancAt n
inductive Next | resend | proveAt (n : Nat) deriving DecidableEq, Repr
/-- reads that fall due at index x, on the epoch clock -/
def due (b x : Nat) : List Nat := (Hs.asks b x).filter (!(Hs.asks b (x - 1)).contains ·)
/-- Scan: credit a delivered note. -/
def accept (a : Arch W X) (k : PK W) (n : Note W) : Bool :=
  (P.off .wPk || n.pk == k.pk o P) && (P.off .wLeaf || a.leaves.any (·.contains (n.cm o))) &&
  (P.off .wSpent || a.live o P Hs (k.mkk o P n))
def postF : W × LWit W U Bool → List (Fact W) → Option (Fact W)
  | (a, l), [.v x] => if unlift o P a [l] = some x.anc then some (.v { x with anc := a }) else none
  | _, _ => none
def post : W × LWit W U Bool → List (Fact W × Wit W) → Option (Fact W × Wit W)
  | y, [(f, .v ls w)] => (postF o P y [f]).map (·, .v (y.2 :: ls) w)
  | _, _ => none
/-- Private reads, one table an epoch j. Item 3 j: a leaf born in j and its path; 3 j + 1: history at index j;
    3 j + 2: note-free upkeep (root of the epoch's subtree, the slot's words). -/
def Arch.born (a : Arch W X) (x : W) : Nat := a.leaves.findIdx (·.contains x) / P.E
def Arch.store (a : Arch W X) : List (Stp W) := let n := a.views.length
  (a.leaves.flatten.filterMap fun x => (a.find o P n x).map fun p => Step.own (.d (3 * a.born P x) (x :: x :: p.map (·.2))) .d) ++
  ((Hs.store o a.views).map fun y => Step.own (.d (3 * y.1 + 1) y.2) .d) ++ (List.range (P.x n)).map fun j => .own (.d (3 * j + 2)
    (zero o :: zero o :: root o DomainTagNumber.nd P.lgE (((a.views.drop (j * P.E)).take P.E).map (·.root)) :: Hs.pub o a.views j)) .d
def wants (k : PK W) (n : Note W) (b : Nat) (pl : Pol) (co : Nat → W) : List (Nat × W) :=
  let mk := k.mkk o P n
  let ms := (if pl.real then [mk] else []) ++ (List.range pl.decoys).map fun i : Nat => if pl.det then o.H DomainTagNumber.co [mk, o.num i] else co i
  (if pl.birth then [(3 * b, n.cm o)] else []) ++ ((List.range' pl.lo (pl.hi - pl.lo)).map fun j => (3 * j + 2, zero o)) ++
  ms.flatMap fun m => (Hs.asks (if pl.birth then pl.lo else pl.lo + 2 - Hs.kept) pl.hi).map fun j => (3 * j + 1, Hs.Nf (val o) m (.ofNat j))
def rowKey : Fact W → Option (Nat × Option W × Option W)
  | .d i (a :: b :: _) => some (i, (some a).filter (· != zero o), (some b).filter (· != zero o))
  | _ => none
def agg (a : Arch W X) : AggOp → List (Pack W) → Option (Pack W × List (Stp W))
  | .merge, ks => if P.pend || Pack.one ks.flatten then some (ks.flatten, []) else none
  | .cut, k :: r => some (k.filter (fun y => !r.flatten.any (·.1 == y.1)), [])
  | .lift d, [k] => do
    let n := a.views.length - d; let w := (← a.ancs[n]?).word o P
    let st ← (k.filter (·.2.1 != n)).mapM fun y => (a.lift o P y.2.1 n).map fun l =>
      (List.range y.1.As.length).map fun j => Step.via (w, l) [.v (y.1.vpub o P y.2.2 j)]
    pure (k.map fun y => (y.1, n, w), st.flatten)
  | _, _ => none
end LedgerRules.ChainCircuits
