import LedgerRules.GateAlgebraLemmas
/-! Objects, slots, facts V, S, lift. -/
namespace LedgerRules.ChainCircuits

namespace DomainTagNumber
abbrev ow := 1
abbrev nk := 2
abbrev pk := 3
abbrev k := 4
abbrev cm := 5
abbrev mk := 6
abbrev nf := 7
abbrev ck := 8
abbrev pad := 9
abbrev as := 10
abbrev ao := 11
abbrev f := 12
abbrev rk := 13
abbrev B := 14
abbrev L := 15
abbrev A := 16
abbrev an := 17
abbrev nd := 18
abbrev sp := 19
abbrev msg := 20
abbrev m := 21
abbrev mm := 22
abbrev r := 34
abbrev port := 35
abbrev rcm := 36
abbrev ta := 37
abbrev tm := 38
abbrev mt := 39
abbrev u := 23
abbrev D := 24
abbrev DV := 25
abbrev DS := 26
abbrev it := 27
abbrev gap := 28
abbrev hn := 29
abbrev al := 30
abbrev key := 31
abbrev co := 32
abbrev dk := 154   -- key of the bare pair
abbrev dig := 33   -- bytes 62, 63; Hist 64.., Virt 128.., Auth 192..
end DomainTagNumber

/-- Names of checks (lower part) and of hash inputs (i_): each can be switched off for negative tests. Numbered checks (slot i) are labels, shared with the folders built on this one; 72 and 80-86 stand for tests that have no slot here. -/
inductive Ck
  | anc | xe | link | cell | new1 | newOk | keep | rho | clrU | hasU | x1 | wmax | capw | fee | cmF
  | rng | g0 | g1 | path | clr | kind | vzero | gapIn | gapLo | gapHi | gapMk | gapAt | cover | slot (i : Nat)
  | sOpen | sLo | sHi | sSig | liftAn | liftIn
  | count | nodup | vbal | branch | expiry | idx | known | age | p0 | p1 | room | coverV | coverS | lnOnce | lnFund | lnPool | mint | one
  | dCell | dLen | dTmp | dNet | dVirt | dFor | dDup | dSome | wPk | wLeaf | wSpent
  | i_pk_o | i_mk_nk | i_mk_psi | i_psi | i_pad_rho | i_a | i_a_kind | i_f_k | i_f_w | i_f_cap | i_L_s | i_L_rho | i_L_owed
  | i_L_x | i_rk_o | i_al_rng | i_cmF_A | i_m_memo | i_m_vbal | i_m_ctx | i_m_lane | i_m_n | i_msg_rng | i_an_e | i_nf_j
  deriving DecidableEq, Repr

abbrev Cks (W N B : Type) := List (Ck × Chk W N B)
/-- One row of slot evidence. -/
structure Row (W N B : Type) where
  ws : List W
  ns : List N
  bs : List B
  path : Path W B
  deriving DecidableEq
def Row.shape (r : Row W N B) : Nat × Nat × Nat × Nat := (r.ws.length, r.ns.length, r.bs.length, r.path.length)

/-- Slot of virtual actions, valueless positions that a payment protocol may add (none by default, so none at genesis): from handle o, index x and a row. a is signed and does not read x. -/
structure Virt where
  on : Bool
  shape : Nat × Nat × Nat × Nat
  a : {W N B : Type} → Alg W N B → W → Row W N B → W
  g : {W N B : Type} → Alg W N B → W → N → Row W N B → W × W      -- the pair, where there is no key
  leaf : {W N B : Type} → Alg W N B → W → N → Row W N B → B × W
  key : {W N B : Type} → Alg W N B → W → N → Row W N B → B × W × N
  chk : {W N B : Type} → Alg W N B → W → N → Row W N B → Cks W N B
def Virt.empty : Virt := ⟨false, (0, 0, 0, 0), fun A _ _ => A.z, fun A _ _ _ => (A.z, A.z), fun A _ _ _ => (A.cB false, A.z),
  fun A _ _ _ => (A.cB false, A.z, A.cN 0), fun _ _ _ _ => []⟩

/-- Dials. E = 2^lgE; position = dI index bits, then dH height bits. -/
structure Par where
  C : Nat := 3
  lgE : Nat := 12
  L : Nat := 512         -- sets close L blocks early
  lag : Nat := 0         -- the index lags
  dI : Nat := 25
  room : Nat := 65536    -- leaves a block
  dH : Nat := 32
  MAX : UInt64 := 2100000000000000
  maxN : Nat := 4095
  branch : UInt64 := 1
  pid : UInt64 := 0      -- names what is fixed of the slots: Nf, window rule, file format
  one : Bool := true     -- a stamp names one anchor
  D : Nat := 0           -- wallet: anchor depth
  pend : Bool := false   -- pool packs may keep their first anchors until the block
  own : Bool := true     -- wallet layout: change rides in the fee slot
  win : UInt64 := 0      -- wallet: signed window in epochs, 0 none
  vt : Virt := .empty
  off : Ck → Bool := fun _ => false
def Par.E (P : Par) : Nat := 2 ^ P.lgE
/-- index of the anchor of a chain of n blocks -/
def Par.x (P : Par) (n : Nat) : Nat := (n - 1 - P.lag) / P.E
/-- block n ends with the first anchor of an index -/
def Par.turn (P : Par) (n : Nat) : Bool := P.lag < n && (n - P.lag) % P.E == 0
structure Par.Ok (P : Par) : Prop where
  on : ∀ c, P.off c = false
  C : 0 < P.C ∧ P.C ≤ 60
  L : P.L < P.E
  d : P.lgE ≤ P.dH ∧ P.dH ≤ 62
  sum : (P.maxN + 2) * P.MAX.toNat < 2 ^ 64 ∧ P.maxN < 2 ^ 16
  room : 2 * P.maxN + 1 ≤ P.room ∧ P.room ≤ 2 ^ P.dI
  lg : 0 < P.lgE
  lag : P.lag + 1 < P.E

def Par.ok [DecidableEq W] (P : Par) (l : Cks W UInt64 Bool) : Bool := l.all fun c => P.off c.1 || c.2.ok

/-- Opening of a cell word A. -/
structure Link (W N B : Type) where
  (rk b rho : W)
  (s x1 : N)
  owed : B
  deriving DecidableEq

section
variable {W N B : Type} (A : Alg W N B) (P : Par)
def u (c : Ck) (x : W) : W := if P.off c then A.z else x
def uN (c : Ck) (x : N) : N := if P.off c then A.cN 0 else x

def owOf (au bl : W) : W := A.H DomainTagNumber.ow [au, bl]
def kOf (rcm pk : W) : W := A.H DomainTagNumber.k [rcm, pk]
def cmOf (k psi : W) (v : N) : W := A.H DomainTagNumber.cm [k, psi, A.n v]
def mkOf (nk o rcm psi : W) : W := A.H DomainTagNumber.mk [u A P .i_mk_nk nk, o, rcm, u A P .i_mk_psi psi]
/-- descriptor of an action -/
def desc (sp : B) (x cm : W) : W := A.Hb sp DomainTagNumber.as (if P.off .i_a_kind then DomainTagNumber.as else DomainTagNumber.ao) [x, u A P .i_a cm]
def feeDesc (k : W) (w cap : N) : W := A.H DomainTagNumber.f [u A P .i_f_k k, A.n2 (uN A P .i_f_w w) (uN A P .i_f_cap cap)]
def rkOf (al : W) (os : List W) : W := A.H DomainTagNumber.rk (al :: os.map (u A P .i_rk_o))
def Link.rest (l : Link W N B) : W := A.H DomainTagNumber.L [l.b, u A P .i_L_rho l.rho,
  A.pk (uN A P .i_L_s l.s) (uN A P .i_L_owed (A.bits [l.owed])) (uN A P .i_L_x l.x1) (A.cN 0)]
def cellOf (rk rest : W) : W := A.H DomainTagNumber.A [rk, rest]
def Link.cell (l : Link W N B) : W := cellOf A l.rk (l.rest A P)
def ancOf (e : N) (rt hr sp : W) : W := A.H DomainTagNumber.an [A.n (uN A P .i_an_e e), rt, hr, sp]
def msgOf (m : W) (lo hi : N) : W := A.H DomainTagNumber.msg [m, u A P .i_msg_rng (A.n2 lo hi)]
end

/-- What history may read of an accepted block: pairs with their index, the root of the block's subtree. -/
structure View (W : Type) where
  pairs : List (Nat × W × W)
  root : W

/-- History slot, with the window rule. step runs on every block t, before its anchor: probe, insert, close. -/
structure Hist where
  (S Un : Type → Type)
  exp : Nat → Nat         -- last height at which an index is accepted
  (early kept cap : Nat)  -- declared: cut in blocks, epochs of state, last index at which every cell has rows
  shape : List (Nat × Nat × Nat × Nat)
  Nf : {W N B : Type} → Alg W N B → W → N → W
  /-- hr, index x, (is a spend, mk, birth epoch) for each position, evidence -/
  chk : {W N B : Type} → Alg W N B → W → N → List (B × W × N) → List (Row W N B) → Cks W N B
  init : {W : Type} → S W
  step : {W : Type} → [DecidableEq W] → Ops W → S W → Nat → View W → Except Ck (S W)
  mark : {W : Type} → Nat → S W → Un W          -- undo record, taken before block t
  undo : {W : Type} → Nat → S W → Un W → S W
  root : {W : Type} → [DecidableEq W] → Ops W → S W → W
  doc : {W : Type} → S W → Doc W
  /-- from public data: views of the anchored chain, oldest first -/
  build : {W : Type} → [DecidableEq W] → Ops W → List (View W) → List (Bool × W × UInt64) →
    Option (List (Row W UInt64 Bool))
  /-- private reads: indices asked for a birth and an index; items (index, lo :: hi :: words; 0 = an end) from public data -/
  asks : Nat → Nat → List Nat := fun _ _ => []
  store : {W : Type} → [DecidableEq W] → Ops W → List (View W) → List (Nat × List W) := fun _ _ => []
  start : Bool := true    -- the slot's start-up condition on the dials
  /-- note-free words that epoch j adds -/
  pub : {W : Type} → [DecidableEq W] → Ops W → List (View W) → Nat → List W := fun _ _ _ => []

/-- Authority slot. met is what the circuit checks of (au, msg); ports are the signatures that R reports. -/
structure Auth where
  shape : List (Nat × Nat × Nat × Nat)
  met : {W N B : Type} → Alg W N B → W → W → List (Row W N B) → Cks W N B
  ports : {W N B : Type} → Alg W N B → W → W → List (Row W N B) → List (W × W)
  au : {W : Type} → Ops W → W → W
  sign : {W : Type} → [DecidableEq W] → Ops W → W → W → List (Row W UInt64 Bool)

/-- A position; o is its handle, z = th. Spend: x = nk, f = psi, t = rcm, r = clears rho. Output: x = s, f = k.
    Virtual: vt, row. -/
structure Pos (W N B : Type) where
  (sp r vt : B)
  v : N
  (o x z f t : W)
  path : Path W B
  row : Row W N B
  deriving DecidableEq
structure VPub (W N B : Type) where
  anc : W
  (first last hasU : B)
  (Ap A u : W)
  g : List (B × W × W)   -- in use, g0, g1
  (vbal fee : N)         -- vbal is 0 off the first cell; fee, cmF are 0 off the last
  cmF : W
  x : N                  -- index
  don : B                -- the bare pair is shown (last cell only)
  (d0 d1 : W)
  deriving DecidableEq
structure VWit (W N B : Type) where
  e : N
  (rt hr sp al rho tr gr : W)   -- rho = H(tr, gr) where it clears
  (nw cu : B)            -- brings a new rho; u clears it
  x1 : N
  pos : List (Pos W N B)
  prev : Link W N B
  kF : W
  (w cap : N)
  hist : List (Row W N B)
  bd : B                 -- the bare key clears rho
  db : N                 -- its first index
  deriving DecidableEq
structure SPub (W N : Type) where
  A : W
  k : N
  (m Ap : W)             -- Ap: the cell before, for instances that chain authority
  deriving DecidableEq
structure SWit (W N B : Type) where
  (au al rest : W)
  blinds : List W           -- the blinding words bl, one per handle
  (lo hi : N)
  auth : List (Row W N B)
  deriving DecidableEq
/-- anchor low lies under the anchor that opens to (e, rt, hr, sp) -/
structure LWit (W N B : Type) where
  low : W
  e : N
  (rt hr sp : W)
  path : Path W B
  deriving DecidableEq

section
variable {W N B : Type} (A : Alg W N B) (P : Par) (Hs : Hist) (Au : Auth)
def Chk.gate (g : B) : Chk W N B → Chk W N B
  | .eqW h x y => .eqW (A.and g h) x y | .eqN h x y => .eqN (A.and g h) x y | .isT h b => .isT (A.and g h) b
def Pos.isV (p : Pos W N B) : B := if P.vt.on then p.vt else A.cB false
/-- pk of a spend, pad of an output -/
def Pos.y (rho : W) (p : Pos W N B) : W :=
  A.Hb p.sp DomainTagNumber.pk DomainTagNumber.pad [A.sel p.sp (u A P .i_pk_o p.o) (u A P .i_pad_rho rho), A.sel p.sp (A.H DomainTagNumber.nk [p.x]) p.x]
def Pos.k (rho : W) (p : Pos W N B) : W := A.sel p.sp (kOf A p.t (p.y A P rho)) p.f
def Pos.psi (rho : W) (p : Pos W N B) : W := A.sel p.sp p.f (u A P .i_psi (p.y A P rho))
def Pos.cm (rho : W) (p : Pos W N B) : W := cmOf A (p.k A P rho) (p.psi A P rho) p.v
/-- birth epoch, from the path -/
def Pos.b (p : Pos W N B) : N := A.bits ((p.path.drop (P.dI + P.lgE)).map (·.1))
def Pos.mkk (p : Pos W N B) : W := mkOf A P p.x p.o p.t p.f
def Pos.a (rho : W) (p : Pos W N B) : W := A.sel (p.isV A P) (P.vt.a A p.o p.row) (desc A P p.sp p.z (p.cm A P rho))
def Pos.clr (on : B) (p : Pos W N B) : B := A.and on (A.and p.sp p.r)
/-- what must lie in the tree -/
def Pos.leaf (rho : W) (e : N) (p : Pos W N B) : B × W := let l := P.vt.leaf A p.o e p.row
  (A.or p.sp (A.and (p.isV A P) l.1), A.sel (p.isV A P) l.2 (p.cm A P rho))
/-- has a nullifier key; the key; its birth -/
def Pos.key (e : N) (p : Pos W N B) : B × W × N := let k := P.vt.key A p.o e p.row; let v := p.isV A P
  (A.or p.sp (A.and v k.1), A.sel v k.2.1 (p.mkk A P), A.selN v k.2.2 (p.b A P))
def Pos.g0 (rho : W) (e : N) (p : Pos W N B) : W := A.sel (p.key A P e).1 (Hs.Nf A (p.key A P e).2.1 e)
  (A.sel (p.isV A P) (P.vt.g A p.o e p.row).1 (p.cm A P rho))
def Pos.g1 (rho : W) (e : N) (p : Pos W N B) : W := A.sel (p.key A P e).1 (Hs.Nf A (p.key A P e).2.1 (A.inc e))
  (A.sel (p.isV A P) (P.vt.g A p.o e p.row).2 (p.y A P rho))
def Pos.cks (w : VWit W N B) (q : (B × W × W) × Pos W N B) : Cks W N B :=
  [(.rng, .isT A.tt (A.le q.2.v (A.cN P.MAX))),
   (.g0, .eqW q.1.1 q.1.2.1 (q.2.g0 A P Hs w.rho w.e)),
   (.g1, .eqW q.1.1 q.1.2.2 (q.2.g1 A P Hs w.rho w.e)),
   (.path, .eqW (A.and q.1.1 (q.2.leaf A P w.rho w.e).1) (A.climb DomainTagNumber.nd (q.2.leaf A P w.rho w.e).2 q.2.path) w.rt),
   (.clr, .eqW (q.2.clr A q.1.1) w.gr (q.2.cm A P w.rho)),
   (.kind, .isT (q.2.isV A P) (A.not q.2.sp)), (.vzero, .eqN (q.2.isV A P) q.2.v (A.cN 0))] ++
  (P.vt.chk A q.2.o w.e q.2.row).map fun c => (c.1, c.2.gate A (A.and q.1.1 (q.2.isV A P)))
def VPub.on (x : VPub W N B) : List B := x.g.map (·.1)
def VWit.clr (x : VPub W N B) (w : VWit W N B) : B := (x.on.zip w.pos).foldl (fun c q => A.or c (q.2.clr A q.1)) (A.or w.cu w.bd)
/-- the opening of this cell's word -/
def VWit.link (x : VPub W N B) (w : VWit W N B) : Link W N B :=
  let qs := x.on.zip w.pos
  { rk := rkOf A P w.al (w.pos.map (·.o)), rho := w.rho, x1 := w.x1
    b := A.H DomainTagNumber.B (qs.map (fun q => A.sel q.1 (q.2.a A P w.rho) A.z) ++ [A.sel x.last (feeDesc A P w.kF w.w w.cap) A.z])
    s := A.sub (qs.foldl (fun s q => A.selN q.1 (A.selN q.2.sp (A.add s q.2.v) (A.sub s q.2.v)) s) (A.sub w.prev.s x.vbal))
      (A.selN x.last w.w (A.cN 0))
    owed := A.and (A.or w.nw w.prev.owed) (A.not (w.clr A x)) }

/-- the bare key; it borrows the history place of the first position -/
def VWit.dk (w : VWit W N B) : W := A.H DomainTagNumber.dk [u A P (.slot 148) (rkOf A P w.al (w.pos.map (·.o))), A.n (uN A P (.slot 149) w.db)]
def VWit.lend (w : VWit W N B) : List (B × W × N) → List (B × W × N)
  | [] => []
  | h :: r => (if P.off (.slot 151) then h else (A.or w.bd h.1, A.sel w.bd (w.dk A P) h.2.1, A.selN w.bd w.db h.2.2)) :: r
def used : List (B × W × N) → B | [] => A.cB false | h :: _ => h.1
def VWit.keys (x : VPub W N B) (w : VWit W N B) : List (B × W × N) :=
  (x.on.zip w.pos).map fun q => (A.and q.1 (q.2.key A P w.e).1, (q.2.key A P w.e).2)
def V (x : VPub W N B) (w : VWit W N B) : Cks W N B :=
  [(.anc, .eqW A.tt x.anc (ancOf A P w.e w.rt w.hr w.sp)), (.xe, .eqN A.tt x.x w.e),
   (.link, .eqW A.tt x.Ap (w.prev.cell A P)), (.cell, .eqW A.tt x.A ((w.link A P x).cell A P)),
   (.new1, .isT x.first w.nw), (.newOk, .isT w.nw (A.not w.prev.owed)),
   (.keep, .eqW (A.not w.nw) w.rho w.prev.rho), (.rho, .eqW (w.clr A x) w.rho (A.H DomainTagNumber.r [w.tr, w.gr])),
   (.clrU, .eqW w.cu w.gr x.u), (.hasU, .isT w.cu x.hasU),
   (.x1, .isT A.tt (A.le w.e w.x1)),
   (.wmax, .isT A.tt (A.le w.w (A.cN P.MAX))), (.capw, .isT A.tt (A.le w.cap w.w)), (.fee, .isT A.tt (A.le x.fee w.cap)),
   (.cmF, .eqW x.last x.cmF (cmOf A w.kF (u A P .i_cmF_A x.A) (A.sub w.w x.fee))),
   (.slot 143, .eqW x.don x.d0 (Hs.Nf A (w.dk A P) w.e)), (.slot 144, .eqW x.don x.d1 (Hs.Nf A (w.dk A P) (A.inc w.e))),
   (.slot 145, .isT w.bd x.don), (.slot 146, .isT w.bd (A.le w.db w.e)), (.slot 147, .eqW w.bd w.gr (w.dk A P)),
   (.slot 150, .isT w.bd (A.not (used A (w.keys A P x))))]
  ++ (x.g.zip w.pos).flatMap (Pos.cks A P Hs w)
  ++ Hs.chk A w.hr w.e (w.lend A P (w.keys A P x)) w.hist

def SWit.msg (x : SPub W N) (w : SWit W N B) : W := msgOf A P x.m w.lo w.hi
def S (x : SPub W N) (w : SWit W N B) : Cks W N B :=
  [(.sOpen, .eqW A.tt x.A (cellOf A (rkOf A P w.al (w.blinds.map (owOf A w.au))) w.rest)),
   (.sLo, .isT A.tt (A.le w.lo x.k)), (.sHi, .isT A.tt (A.lt x.k w.hi))]
  ++ Au.met A w.au (w.msg A P x) w.auth

def Lift (anc : W) (l : LWit W N B) : Cks W N B :=
  [(.liftAn, .eqW A.tt anc (ancOf A P l.e l.rt l.hr l.sp)), (.liftIn, .eqW A.tt (A.climb DomainTagNumber.sp l.low l.path) l.sp)]

/-- Item words: a V lane, an S lane, or one leaf (V and S on one witness). -/
def VPub.words (x : VPub W N B) (k : N) : List W :=
  A.pk (A.bits (x.first :: x.last :: x.hasU :: x.don :: x.on)) k x.vbal x.fee :: x.Ap :: x.A :: x.u :: x.cmF :: A.n x.x :: x.d0 :: x.d1 ::
    x.g.flatMap fun g => [g.2.1, g.2.2]
abbrev VPub.D (x : VPub W N B) : W := A.H DomainTagNumber.DV (x.words A (A.cN 0))   -- a back end may export (D, anc) unhashed
def itemV (x : VPub W N B) : W := A.H DomainTagNumber.it [x.D A, x.anc]
def itemS (x : SPub W N) : W := A.H DomainTagNumber.DS [x.A, x.m, A.n x.k, x.Ap]
def item (x : VPub W N B) (k : N) (m : W) : W := A.H DomainTagNumber.it [A.H DomainTagNumber.D (m :: x.words A k), x.anc]
/-- In a leaf witness the field o of a position holds bl. -/
def leafV (au : W) (w : VWit W N B) : VWit W N B := { w with pos := w.pos.map fun p => { p with o := owOf A au p.o } }
def leafS (x : VPub W N B) (w : VWit W N B) (au : W) (lo hi : N) (auth : List (Row W N B)) : SWit W N B :=
  ⟨au, w.al, ((leafV A au w).link A P x).rest A P, w.pos.map (·.o), lo, hi, auth⟩
def Leaf (x : VPub W N B) (k : N) (m : W) (w : VWit W N B) (au : W) (lo hi : N) (auth : List (Row W N B)) : Cks W N B :=
  V A P Hs x (leafV A au w) ++ S A P Au ⟨x.A, k, m, x.Ap⟩ (leafS A P x w au lo hi auth)
end

def VWit.shape (P : Par) (Hs : Hist) (w : VWit W N B) : Bool :=
  w.pos.length == P.C && w.pos.all (fun p => p.path.length == P.dI + P.dH && p.row.shape == P.vt.shape) && w.hist.map Row.shape == Hs.shape

end LedgerRules.ChainCircuits
