import SeedRecovery.ExtraLeafLedger
import SignedFloor.FloorSafety
import LedgerRules.SafeNonVacuity
/-! Demo kit for the wallet: toy verifier, a Build that may lie, a node with lx leaves (unit 2) and floor rows, verdicts. Builders are untrusted: scenes are fixed by eval% and checked by the kernel. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Lean
deriving instance ToExpr for ChainCircuits.Row
deriving instance ToExpr for ChainCircuits.Link
deriving instance ToExpr for ChainCircuits.Pos
deriving instance ToExpr for ChainCircuits.VPub
deriving instance ToExpr for ChainCircuits.VWit
deriving instance ToExpr for ChainCircuits.SPub
deriving instance ToExpr for ChainCircuits.SWit
deriving instance ToExpr for ChainCircuits.LWit
deriving instance ToExpr for ChainCircuits.Hd
deriving instance ToExpr for ChainCircuits.Body
deriving instance ToExpr for ChainCircuits.Fact
deriving instance ToExpr for ChainCircuits.Wit
deriving instance ToExpr for ChainCircuits.Note
deriving instance ToExpr for ChainCircuits.Act
deriving instance ToExpr for ChainCircuits.Cell
deriving instance ToExpr for ChainCircuits.Cond
deriving instance ToExpr for ChainCircuits.SReq
deriving instance ToExpr for ChainCircuits.FRow
deriving instance ToExpr for ChainCircuits.SeedWallet.Str
deriving instance ToExpr for ChainCircuits.SeedWallet.Pa
deriving instance ToExpr for ChainCircuits.SeedWallet.Pay
deriving instance ToExpr for ChainCircuits.SeedWallet.Evd
deriving instance ToExpr for ChainCircuits.SeedWallet.Cl
def kD : Kit Nat := { kitN mix with
  P := { P0 with lgE := 3, lag := 1, dH := 4, maxN := 4 }, ok := by constructor <;> first | exact fun _ => rfl | decide
  two := false, hl := nofun, slot := fun N => .plain N rfl }
abbrev o := kD.o
abbrev P := kD.P
abbrev HD := hGap P false 2
def ND : Slot o P HD := .plain (hGap_sound o false kD.ok 2 kD.ord kD.num nofun) rfl
/-- off: the tests deleted -/
def XD (off : List Nat) : Ver Nat where
  par := 77
  C := 2
  V := 2
  t := 1
  len := 1
  Lam := 6
  v0 := 5
  ek s := [mix 155 [s.1]]
  ok e := e.length == 1
  enc e m := ([m ^^^ mix 156 e], mix 157 [m])
  dec s c := if off.contains 40 then 0 else mix 157 [c.headD 0 ^^^ mix 156 [mix 155 [s.1]]]
  re _ c := c.length == 1
  xor := (· ^^^ ·)
  un := id
  cut b x := x % 2 ^ (8 * b)
  low _ x := x % 2 ^ 24
  top x := x / 2 ^ 48
  join a b := a * 2 ^ 24 + b
  flag x := x % 2 == 1
  sec _ := false
  off := off.contains
theorem law : Law o P (XD []) := ⟨fun _ => rfl, fun a k => by simp [XD, Nat.xor_assoc], fun _ _ => rfl, fun _ _ _ => rfl, rfl, by decide⟩
abbrev Eβ := List (Nat × Nat)
/-- 18: X != 0 is not tested -/
def BD (off : List Nat) : Bs Nat Eβ (Cl Nat) := if off.contains 18 then
  ⟨fun e q R => (q.cells.zip e).all fun y => y.1.rho == mix DomainTagNumber.r [mix 144 [y.2.1, R], y.2.2], showsX o P off.contains 2⟩ else bsF o P off.contains 2
abbrev Py := Pay Nat (Cl Nat)
def au (sd : Nat) : Nat := box.au o sd
def vr (sd : Nat) : Nat := ChainCircuits.key o sd 4 0
structure Pr where
  sd : Nat
  q : SReq Nat
  ev : Evd Nat Eβ (Cl Nat)
  pin : Nat × Nat × U × Nat × Nat   -- the opening under the pin rule
  deriving ToExpr
/-- blocks newest first; facts with witnesses; floor rows; presses; signatures made with no press -/
structure Sc where
  ch : List (Blk Nat) := []
  X : Tb Nat := []
  fl : List (FRow Nat Bool) := []
  prs : List Pr := []
  sig : List (Nat × Nat) := []
  lxs : List (Nat × Nat) := [] -- a miner's own word for lx
  pin : Bool := false          -- plans carry the pin
  deriving ToExpr
def ixD (h : Nat) : Nat := mix 45 [h]
def lnD (h : Nat) : Nat := mix 47 [h]
def bk (b : Blk Nat) : Bk Nat := ⟨b.flatten.map (·.1, 0), [9], b.leaves.length⟩
/-- blocks with their extra leaves (IX) -/
def mbs (f : List (Nat × Nat)) : List (Blk Nat) → List (MB Nat)
  | [] => []
  | b :: r => (b, ((f.lookup r.length).map ([·])).getD (exX o (fun _ => P) 2 ixD lnD ((b :: r).reverse.map bk) r.length)) :: mbs f r
def Sc.bods (s : Sc) : List (List (Body Nat)) := s.ch.reverse.map (·.flatten.map (·.1))
def Sc.lv (s : Sc) : List (List Nat) := leavesM (mbs s.lxs s.ch)
def Sc.rt (s : Sc) (h : Nat) : Nat := rt2 o P (s.lv.take h)
def Sc.log (s : Sc) : List (Nat × Nat) := s.prs.map (fun p => (p.q.tau.getD (au p.sd), p.q.msg o P)) ++ s.sig
def runM : List (MB Nat) → Option (St Nat (HD.S Nat))
  | [] => some (genesis o P HD)
  | b :: r => (runM r).bind fun s => (apply o P HD s b.1 b.2).toOption
/-- the node accepts, each fact of a mined body has a true witness with its signature in the log -/
def Sc.valid0 (s : Sc) : Bool := (runM (mbs s.lxs s.ch)).isSome && decide (OneUse s.ch) && s.X.all (trueLog kD HD s.log) &&
  s.ch.all (·.flatten.all fun y => (y.1.facts o P y.2.2).all ((s.X.map (·.1)).contains ·))
def Sc.valid (s : Sc) : Bool := s.valid0 &&
  (mkZ o P (s.ch.map (·, lk s.X, 0))).all fun z => (range z.c).all fun k => s.fl.any fun r => r.p.length == P.dH && P.ok (flr (val o) (z.x o P k) (z.vw k) r)
def Pr.lines (off : List Nat) (p : Pr) : Option (List (Line Nat)) := (XD off).check o P HD (BD off) (au p.sd) (vr p.sd) p.q p.ev
def Pr.ok (off : List Nat) (p : Pr) : Bool := (sign o P box (fun _ _ => true) p.sd p.q).isSome && (p.lines off).isSome
/-- every signature of accounts 1 and 2 in the log is on a press -/
def Sc.signed (s : Sc) : Bool := s.log.all fun y => [1, 2].all fun sd => y.1 != au sd || s.prs.any fun p => p.sd == sd && p.q.tau == none && p.q.msg o P == y.2
def Sc.h1 (off : List Nat) (s : Sc) : Bool := s.prs.all (·.ok off) && s.signed
def Sc.log' (off : List Nat) (s : Sc) (sd : Nat) : List (ChainCircuits.SeedWallet.Ev Nat) := (XD off).Rec o P HD (au sd) (vr sd) s.bods
def Sc.mined (s : Sc) : List (Pr × Body Nat × Nat) := s.bods.zipIdx.flatMap fun B => B.1.flatMap fun b => (s.prs.filter (·.q.hd == b.toHd)).map (·, b, B.2)
def adrs : List (Nat × Nat) := [(1, 1), (2, 1), (2, 2)]
/-- a mined line on a shown fp is not credited -/
def Sc.strand (off : List Nat) (s : Sc) : Bool := let X := XD off; s.mined.any fun y => ((y.1.lines off).getD []).any fun l => adrs.any fun a =>
  X.shw o P (au a.1) (vr a.1) a.2 == some (X.fp o l.nt.pk l.hr) && !(s.log' off a.1).contains (.cr ⟨l.nt, a.2, X.fp o l.nt.pk l.hr, l.text, some l.ch, y.2.2⟩)
def Sc.lost (off : List Nat) (s : Sc) : Bool := s.mined.any fun y => !(Ver.crs (s.log' off y.1.sd)).any (·.nt.cm o == y.2.1.cmF)
def Sc.unseen (off : List Nat) (s : Sc) : Bool := s.mined.any fun y => let r := s.log' off y.1.sd
  (y.1.q.acts true).any fun n => (Ver.crs r).any (·.nt == n) && !r.any fun | .sp _ _ m => m == n | _ => false
/-- the payer's record lacks a mined line -/
def Sc.unread (off : List Nat) (s : Sc) : Bool := s.mined.any fun y => ((y.1.lines off).getD []).any fun l => !(Ver.outs (s.log' off y.1.sd)).any (·.nt == l.nt)
/-- a credit off the chain, off the account's keys, off the shown address, or twice -/
def Sc.fake (off : List Nat) (s : Sc) : Bool := [1, 2].any fun sd => let c := Ver.crs (s.log' off sd)
  !decide (c.map (·.nt.cm o)).Nodup || c.any fun c => c.nt.pk != pkJ o P (au sd) (vr sd) c.j || !(s.lv.getD c.t []).contains (c.nt.cm o) ||
    c.ch.isSome && (XD off).shw o P (au sd) (vr sd) c.j != some c.fp

/-! Build. -/
inductive Sl | sp (j : Nat) (n : Note Nat) | out (f : Nat → Note Nat)
structure Ask where
  sd : Nat
  salt : Nat
  cells : List (List Sl × Option Py)
  h : Nat                      -- the floor in tau
  till : Nat := 0
  coin : Nat := 0
  pub : Int := 0
  tau : Option Nat := none     -- another X in tau
  dev : Option Nat := none     -- another X for the device
  as : Option Nat := none      -- the memo under another account's keys
  fee : Option (Nat × Nat) := none
  em : SReq Nat → List Nat → List Nat := fun _ m => m
  press : Bool := true
def void : Sl := .out fun psi => ⟨0, psi, psi + 1, 0⟩
def toP (off : List Nat) (sd : Nat) (y : Py) (v : U) : Sl := .out fun psi => let X := XD off; let f := Ver.Pay.face o X (vr sd) psi y
  X.note o f.1 (X.fp o f.1 f.2.1) f.2.2.1 psi v (X.ht o f.2.2.2)
def Sc.plan (off : List Nat) (s : Sc) (a : Ask) : Option (Plan Nat × Sc) := do
  let X := XD (off ++ [4, 5, 6, 7, 8, 9]); let sl := a.cells.flatMap (·.1); let R := a.tau.getD (s.rt a.h)
  let hd : Hd Nat := ⟨.ofNat sl.length, [], ofInt a.pub, P.branch, .ofNat a.till, a.coin, 0, []⟩
  let ins := sl.filterMap fun | .sp _ n => some n | _ => none
  let gr ← if a.coin = 0 then ins.head?.map (·.cm o) else some (hd.u o)
  let tr := mix 144 [a.salt, R]; let rho := mix DomainTagNumber.r [tr, gr]; let co (i : Nat) := mix DomainTagNumber.co [a.salt, i]
  let acts : List (Act Nat × Nat × HX Nat) := sl.zipIdx.map fun y => match y.1 with
    | .sp j n => (⟨true, n, co (3 * y.2), none⟩, (key kD a.sd j).bl, 0, j, a.coin == 0 && n.cm o == gr)
    | .out f => (⟨false, f (mix DomainTagNumber.pad [rho, co (3 * y.2 + 1)]), co (3 * y.2), none⟩, co (3 * y.2 + 2), co (3 * y.2 + 1), 0, false)
  let w := sumV ins - sumV ((acts.filter (!·.1.sp)).map (·.1.nt)) - a.pub
  let z := co 99; let f := X.feeN o P (au a.sd) (vr a.sd) z 0 0; let f := a.fee.getD (f.pk, f.rcm)
  let p ← Draft.close o P box (fun x => .ofNat x) ⟨hd, acts.map some, a.salt, au a.sd, tr, gr, rho, f.1, ofInt w, 1, 0 - 1, some f.2⟩ (range sl.length)
  let ev : Evd Nat Eβ (Cl Nat) := ⟨a.dev.getD R, z, a.cells.map fun _ => (a.salt, gr), a.cells.map (·.2)⟩
  let k := a.as.getD a.sd
  let es ← (p.q.cells.zip ev.ys).zipIdx.mapM (X.cellE o P HD (BD off) (au k) (vr k) p.q ev.X)
  let an ← (archS o P HD (fun _ => (P, HD)) (mbs s.lxs s.ch)).ancs[a.h]?; let pin := (0, a.till - a.h, UInt64.ofNat (P.x a.h), an.hr, an.sp)
  let p := p.withMemo (lane := if s.pin then pinW o 0 pin.2.1 (an.word o P) else 0) (a.em p.q (X.put o (X.rcd o (X.chg o (vr k)) (← p.q.hd.As.getLast?) [putV o (ofInt w), z]) (es.map (·.1))))
  pure (p, if a.press then { s with prs := ⟨a.sd, p.q, ev, pin⟩ :: s.prs } else { s with sig := (p.au, p.q.msg o P) :: s.sig })
def Sc.prove (s : Sc) (a : Ask) (p : Plan Nat) : Option (Pack Nat × Sc) := do
  let ar := archS o P HD (fun _ => (P, HD)) (mbs s.lxs s.ch); let rs := ar.views.map (·.root)
  let r ← ChainCircuits.prove o P HD ar (nks kD a.sd) p [] 1 s.ch.length
  pure (r.1, { s with X := ← steps kD s.X r.2, fl := ⟨a.salt, rs.getD (a.h - 1) 0, a.h != 0, pathOf o DomainTagNumber.nd P.dH rs (a.h - 1)⟩ :: s.fl })
def Sc.idle (s : Sc) (n : Nat) : Sc := { s with ch := replicate n [] ++ s.ch }
/-- plan all, wait, prove, mine in one block -/
def Sc.go (off : List Nat) (s : Sc) (as : List Ask) (wait := 0) : Option (List (Plan Nat) × Sc) := do
  let (ps, s) ← as.foldlM (fun y a => do let (p, s) ← y.2.plan off a; pure (y.1 ++ [p], s)) ([], s)
  let (b, s) ← (as.zip ps).foldlM (fun y a => do let (k, s) ← y.2.prove a.1 a.2; pure (y.1 ++ [k], s)) (([] : Blk Nat), s.idle wait)
  pure (ps, { s with ch := b :: s.ch })
/-- the fee note of a plan, as an input -/
def chgOf (a : Ask) (p : Plan Nat) : Sl := .sp ((XD []).jF o ((XD []).chg o (vr a.sd)) (mix DomainTagNumber.co [a.salt, 99])) (atFee ((p.q.chg o P).getD ⟨0, 0, 0, 0⟩) 1)
/-- the true climb from cells r1, r2 of body (t, i) to rt h -/
def Sc.cl (s : Sc) (t i r1 r2 h : Nat) : Option (Cl Nat) := do
  let bs := s.ch.reverse; let B := bk (← bs[t]?); let b := (← B.bs[i]?).1; let cs := chunks P.C b.As.length b.pairs
  let c (r : Nat) := (cs.getD r [], pathOf o DomainTagNumber.wt (2 * cs.length - 1).log2 (b.cellW o P) r)
  let e := t / 2 * 2 + 1; let l ← s.lv[e]?
  pure ⟨c r1, c r2, (b.wtxIn o P 0).take 4, .ofNat B.bs.length, .ofNat B.ms.length, .ofNat B.nl, blkPath o (B.ws o P) B.ms i, ixD e, lnD e,
    ((bs.drop (e - 1)).take 2).map fun y => (bk y).head o P, t % 2,
    pathOf o DomainTagNumber.nd P.dI l (l.length - 1) ++ pathOf o DomainTagNumber.nd P.dH ((s.lv.take h).map (root o DomainTagNumber.nd P.dI)) e⟩
def adr (sd j : Nat) : Str Nat := (XD []).adr o P (au sd) (vr sd) j
def fatP (sd j i : Nat) : Py := .fat (adr sd j) i [1000 + i]
def outN (p : Plan Nat) (k : Nat := 0) : Note Nat := ((p.q.acts false).filter (·.pk != 0)).getD k ⟨0, 0, 0, 0⟩
/-- thin to (sd, j) on ch; the parent note n with its text; the own input spent at epoch e -/
def thinP (sd j ch : Nat) (n : Note Nat) (tx : Nat) (inp : Sl) (e : U) (g : Cl Nat) : Py := match inp with
  | .sp a m => .thin (adr sd j).pk ((XD []).hr o (adr sd j)) ch ⟨n.psi, (XD []).ht o [tx], n.v, a, m.rcm, m.psi, e, g⟩ [2000]
  | _ => fatP 0 0 0
def chP (sd : Nat) (y : Py) (n : Note Nat) : Nat := (Ver.Pay.face o (XD []) (vr sd) n.psi y).2.2.1
def askDeposit (sd salt : Nat) (press := true) : Ask := { sd, salt, cells := [([void, void], none)], h := 2, till := 5, coin := salt, pub := -100, press }
/-- The honest run. 2: a deposit that pays the payer's own address fat; 4: fat; 6: thin on a fat parent; 8: a batch, thin on a thin parent and fat;
    14: the payee pays back fat; thin mined at the last block of its parent's life. -/
def story (pin := false) : Option Sc := do
  let a : Ask := { askDeposit 1 11 with cells := [([toP [] 1 (fatP 1 1 0) 40, void], some (fatP 1 1 0))] }
  let ([p], s) ← (Sc.idle { pin } 2).go [] [a] | none
  let n0 := outN p; let i1 := chgOf a p; let y := fatP 2 1 1
  let a : Ask := { sd := 1, salt := 12, cells := [([i1, toP [] 1 y 10], some y)], h := 4, till := 9 }
  let ([p], s) ← (s.idle 1).go [] [a] | none
  let s := s.idle 1; let n1 := outN p; let ch := chP 1 y n1; let i2 := chgOf a p
  let y := thinP 2 1 ch n1 1001 i1 0 (← s.cl 4 0 0 0 6)
  let a : Ask := { sd := 1, salt := 13, cells := [([toP [] 1 y 7, i2], some y)], h := 6, till := 10 }
  let ([p], s) ← s.go [] [a] | none
  let s := s.idle 1; let n2 := outN p; let i3 := chgOf a p
  let y := thinP 2 1 ch n2 2000 i2 0 (← s.cl 6 0 0 0 8); let y' := fatP 2 2 0
  let a : Ask := { sd := 1, salt := 14, cells := [([toP [] 1 y 6, i3], some y), ([.sp 1 n0, toP [] 1 y' 20], some y')], h := 8, till := 12 }
  let ([p], s) ← s.go [] [a] | none
  let s := s.idle 1; let n3 := outN p 1
  let y := thinP 2 2 (chP 1 y' n3) n3 1000 i3 0 (← s.cl 8 0 1 0 10); let u := fatP 1 1 1
  let a : Ask := { sd := 1, salt := 15, cells := [([toP [] 1 y 5, chgOf a p], some y)], h := 10, till := 14 }
  let b : Ask := { sd := 2, salt := 16, cells := [([.sp 1 n1, toP [] 2 u 5], some u)], h := 10, till := 15 }
  pure (← s.go [] [b, a] 4).2
def sum (off : List Nat) (s : Sc) := (s.ch.length, s.valid, s.h1 off, s.prs.map (·.ok off), s.strand off, s.lost off, s.unseen off, s.fake off, s.unread off)
def evS : ChainCircuits.SeedWallet.Ev Nat → Nat × Nat × Nat × Nat
  | .cr c => (0, c.t, c.nt.v.toNat, c.ch.isSome.toNat) | .sp t i n => (1, t, i, n.v.toNat) | .out x => (2, x.t, x.i, x.nt.v.toNat)
  | .own t _ r b => (3, t, r, b.toNat) | .sec t i c _ => (4, t, i, c) | .hist t _ a b => (5, t, a.toNat, b.toNat)
end LedgerRules.Safe.Ex
