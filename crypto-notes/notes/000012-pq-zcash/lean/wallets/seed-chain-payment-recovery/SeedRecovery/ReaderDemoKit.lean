import SeedRecovery.DemoKit
import SeedRecovery.NodeLink
import SeedRecovery.FeeNoteRecord
import SeedRecovery.LeafTrueServer
/-! The demo kit and premises, with ix the digest of the unit's cuts and the reader's calls in D. -/
namespace LedgerRules.Safe.ReaderScenes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Lean Fam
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
  cut b x := if b = 8 then x % 4 else x % 2 ^ (8 * b)   -- W has 2 bits, so that a cell can be copied
  low _ x := x % 2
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
def ZD : Bits Nat := ⟨fun k x => x / 2 ^ (64 - k) * 2 ^ (64 - k), (· % 2 ^ 24)⟩
def bodsOf (ch : List (Blk Nat)) : List (List (Body Nat)) := ch.reverse.map (·.flatten.map (·.1))
/-- the node's list (here in reverse chain order) -/
def lst (ch : List (Blk Nat)) (k : Nat) : List (Cut Nat) := (((XD []).span o (bodsOf ch) (k * 2) ((k + 1) * 2)).map (cutOf o (XD []) ZD (bodsOf ch) 2 k)).reverse
def ixN (ch : List (Blk Nat)) (h : Nat) : Nat := ixOf o (lst ch (h / 2))
def lnD (h : Nat) : Nat := mix 47 [h]
def bk (b : Blk Nat) : Bk Nat := ⟨b.flatten.map (·.1, 0), [9], b.leaves.length⟩
/-- blocks with their extra leaves (IX) -/
def mbs (f : List (Nat × Nat)) : List (Blk Nat) → List (MB Nat)
  | [] => []
  | b :: r => (b, ((f.lookup r.length).map ([·])).getD (exX o (fun _ => P) 2 (ixN (b :: r)) lnD ((b :: r).reverse.map bk) r.length)) :: mbs f r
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
  pure ⟨c r1, c r2, (b.wtxIn o P 0).take 4, .ofNat B.bs.length, .ofNat B.ms.length, .ofNat B.nl, blkPath o (B.ws o P) B.ms i, ixN s.ch e, lnD e,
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
def FD : Fam o P HD := .const box ND kD.ok
abbrev nfD := (FD.N 0).nfC
def Sc.cm (s : Sc) : List (Blk Nat × List (Mt Nat)) := s.ch.map (·, [])
def Sc.bk (s : Sc) : List (Bk Nat) := s.ch.reverse.map Ex.bk
def Sc.lx (s : Sc) := lvX FD 2 (ixN s.ch) lnD s.bk s.cm
def runS : List (MB Nat) → Option (St Nat (HD.S Nat))
  | [] => some (genesis o P HD)
  | b :: r => (runS r).bind fun s => (applyS o P HD FD.sch s b).toOption
theorem runS_ok : ∀ {ch s}, runS ch = some s → ChainS o P HD FD.sch ch s
  | [], _, e => by cases e; exact .nil
  | b :: r, s, e => by
    obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 e
    refine .cons (runS_ok a) ?_
    cases q : applyS o P HD FD.sch s0 b <;> rw [q] at e <;> cases e; rfl
/-- the node accepts under rule IX; each fact has a true witness whose signature is in the log -/
def Sc.node (s : Sc) : Bool := (runS (mbX o (exX o FD.at' 2 (ixN s.ch) lnD s.bk) s.cm)).isSome && decide (OneUse s.ch) && s.bk.all (fun B => B.bs.length < 2 ^ 64 && B.nl < 2 ^ 64) &&
  s.X.all (trueLog kD HD s.log) && s.ch.all (·.flatten.all fun y => (y.1.facts o P y.2.2).all ((s.X.map (·.1)).contains ·))
def Sc.floor (s : Sc) : Bool := s.X.all fun | (.v x, .v _ w) => s.fl.any fun r => r.p.length == P.dH && P.ok (flr (val o) x w r) | _ => true
def back (f : Nat) : Option Nat := some f
def Sc.pinned (s : Sc) : Bool := s.bods.zipIdx.all fun B => B.1.all fun b => s.prs.any fun p => let e := p.pin; let h := b.till.toNat - e.2.1
  e.2.1 ≤ b.till.toNat && h ≤ B.2 && p.ev.X == rtOf o P s.lx h && b.lane == pinW o e.1 e.2.1 (ancOf (val o) P e.2.2.1 p.ev.X e.2.2.2.1 e.2.2.2.2)
def Pr.evP (p : Pr) : Evd Nat (Nat × Nat × U × Nat × Nat) (Cl Nat) := ⟨p.ev.X, p.ev.z, p.pin, p.ev.ys⟩
def recC (off : List Nat) (s : Sc) (sd : Nat) : List (Call Nat) := (Ver.crs (s.log' off sd)).flatMap fun x =>
  crC o (XD off) (au sd) (vr sd) x ++ [0, 1].flatMap (nfD ((pakV o (au sd) (vr sd) x.j).mkk o P x.nt))
def Sc.fd (s : Sc) (k : Nat) : Fd Nat := mkFd o P FD.at' 2 lnD s.bk s.lx (lst s.ch) k
def Sc.an (s : Sc) : ChainCircuits.SeedWallet.Rw Nat → Ans Nat := mkAns o (XD []) FD.at' 2 s.bk
def Sc.rdC (s : Sc) : List (Call Nat) := (range (s.ch.length / 2)).flatMap (fdC o <| s.fd ·) ++ ((XD []).rows o s.bods).flatMap (ansC o <| s.an ·)
/-- every call of node, provers, devices, SHOW and readers -/
def Sc.D (off : List Nat) (s : Sc) : List (Call Nat) := [clearX FD (exX o FD.at' 2 (ixN s.ch) lnD s.bk) s.cm ++ ixC o FD.at' 2 (ixN s.ch) lnD s.bk, s.X.flatMap (witC ND.sc), s.fl.flatMap (flrC o),
  s.prs.flatMap (fun p => devC ND.sc (au p.sd) p.q ++ chkC o P (XD off) (bcF o) nfD (au p.sd) (vr p.sd) p.q p.ev ++ pinC o P p.pin p.ev.X),
  adrs.flatMap (fun a => shwC o P (XD off) (au a.1) (vr a.1) a.2), [1, 2].flatMap (recC off s), s.rdC].flatten
variable {off : List Nat} {s : Sc}
theorem bods_eq : blocks s.cm = s.bods := by simp [blocks, Sc.cm, Sc.bods]
theorem subD : (clearX FD (exX o FD.at' 2 (ixN s.ch) lnD s.bk) s.cm ++ ixC o FD.at' 2 (ixN s.ch) lnD s.bk ⊆ s.D off) ∧ (∀ y ∈ s.X, witC ND.sc y ⊆ s.D off) ∧ (∀ r ∈ s.fl, flrC o r ⊆ s.D off) ∧
    (∀ p ∈ s.prs, (devC ND.sc (au p.sd) p.q ⊆ s.D off ∧ chkC o P (XD off) (bcF o) nfD (au p.sd) (vr p.sd) p.q p.ev ⊆ s.D off) ∧ pinC o P p.pin p.ev.X ⊆ s.D off) ∧
    (∀ a ∈ adrs, shwC o P (XD off) (au a.1) (vr a.1) a.2 ⊆ s.D off) ∧ ∀ sd ∈ [1, 2], ∀ x, .cr x ∈ s.log' off sd → crC o (XD off) (au sd) (vr sd) x ⊆ s.D off := by
  have h := Subset.refl (s.D off)
  conv at h => lhs; simp only [Sc.D, flatten_cons, flatten_nil, append_nil]
  have f {α} {l : List α} {g : α → List (Call Nat)} {D} (h : l.flatMap g ⊆ D) (a) (m : a ∈ l) : g a ⊆ D := fun _ y => h (mem_flatMap.2 ⟨a, m, y⟩)
  obtain ⟨a, h⟩ := append_subset.1 h; obtain ⟨b, h⟩ := append_subset.1 h; obtain ⟨c, h⟩ := append_subset.1 h; obtain ⟨d, h⟩ := append_subset.1 h; obtain ⟨e, h⟩ := append_subset.1 h; replace h := (append_subset.1 h).1
  exact ⟨a, f b, f c, fun p m => (append_subset.1 (f d p m)).imp_left append_subset.1, f e, fun sd m x k => (append_subset.1 (f (f h sd m) x (mem_crs.2 k))).1⟩
theorem node_ok (n : s.node = true) : NodeIX FD (s.D off) 2 (ixN s.ch) lnD s.bk s.cm ∧ ∀ l r, l :: r <:+ s.cm → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o P y.2.2,
    ∃ w, (f, w) ∈ s.X ∧ True1 o P HD box (· ∈ s.log) (f, w) := by
  simp only [Sc.node, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, contains_iff_mem, Option.isSome_iff_exists] at n
  obtain ⟨⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩, e⟩ := n
  have m : mints s.cm = [] := by simp [mints, Sc.cm]
  refine ⟨⟨⟨_, runS_ok a⟩, by simp [Sc.bk, blocks, Sc.cm, Ex.bk, Function.comp_def], by decide, fun B k => ⟨(c B k).1, ?_, (c B k).2⟩,
    ⟨by simpa [Sc.cm, Function.comp_def] using b, by simp [m]⟩, by simp [m], subD.1⟩, fun l r u y my f mf => ?_⟩
  · obtain ⟨_, _, rfl⟩ := mem_map.1 k; exact (by decide : 1 < 2 ^ 64)
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 (u.subset (.head _)); obtain ⟨⟨_, w⟩, mz, rfl⟩ := mem_map.1 (e x mx y my f mf)
    exact ⟨w, mz, trueLog_ok _ _ (d _ mz)⟩
section
variable {β} (B : Bs Nat β (Cl Nat)) (bc : BC Nat β (Cl Nat)) (ev : Pr → Evd Nat β (Cl Nat)) (off s)
/-- the premises of the two main theorems but Law and Base: clean calls (among them those of SHOW and the readers), the ledger facts, presses, H1 -/
structure Pre (ins : Nat → Nat → List (Note Nat)) : Prop where
  cx : Cx o P (s.D off)
  facts : Facts o P HD (s.D off) (· ∈ s.log) nfD s.bods ins
  press : ∀ p ∈ s.prs, ∃ ls, Press o P HD (XD off) B (s.D off) bc nfD (au p.sd) (vr p.sd) p.q (ev p) ls
  h1 : ∀ sd ∈ [1, 2], H1 o P HD (XD off) B (s.D off) bc nfD (· ∈ s.log) (au sd) (vr sd)
variable {B bc ev off s}
theorem pre_of {ins} (c : Cx o P (s.D off)) (f : Facts o P HD (s.D off) (· ∈ s.log) nfD s.bods ins) (g : s.signed = true)
    (k : ∀ p ∈ s.prs, (sign o P box (fun _ _ => true) p.sd p.q).isSome = true ∧ ((XD off).check o P HD B (au p.sd) (vr p.sd) p.q (ev p)).isSome = true ∧
      chkC o P (XD off) bc nfD (au p.sd) (vr p.sd) p.q (ev p) ⊆ s.D off) : Pre off s B bc ev ins := by
  have pr : ∀ p ∈ s.prs, ∃ ls, Press o P HD (XD off) B (s.D off) bc nfD (au p.sd) (vr p.sd) p.q (ev p) ls := fun p m =>
    let ⟨a, b, d⟩ := k p m; let ⟨_, a⟩ := Option.isSome_iff_exists.1 a; let ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    ⟨_, ⟨P, HD, ND, box, _, _, _, kD.ok, a, (subD.2.2.2.1 p m).1.1, rfl⟩, b, d⟩
  refine ⟨c, f, pr, fun sd m y l => ?_⟩
  simp only [Sc.signed, all_eq_true, Bool.or_eq_true, bne_iff_ne, any_eq_true, Bool.and_eq_true, beq_iff_eq] at g
  obtain ⟨p, mp, ⟨rfl, t⟩, e⟩ := (g _ l sd m).resolve_left (· rfl)
  exact let ⟨ls, u⟩ := pr p mp; ⟨_, _, ls, u, t, e⟩
end
def Sc.good (off : List Nat) (s : Sc) (t : BT Nat) : Bool := t.ok kD (s.D off) && s.node && s.floor
def no : Nat → Bool := ([] : List Nat).contains
/-- the floor rule and IX. Base is that of the whole climb test. -/
theorem preF {t} (g : s.good off t = true) (h : s.h1 off = true) : ∃ ins, Pre off s (BD off) (bcF o) (·.ev) ins ∧ Base o (bsF o P no 2) (s.D off) (bcF o) s.bods (rtOf o P s.lx) := by
  simp only [Sc.good, Sc.h1, Pr.ok, Sc.floor, Bool.and_eq_true, all_eq_true] at g h
  have c : Cx o P (s.D off) := ⟨BT.nc g.1.1, kD.num, kD.ok⟩
  obtain ⟨n, w⟩ := node_ok (off := off) g.1.2
  obtain ⟨ins, a, b⟩ := n.endF (Sg := (· ∈ s.log)) (g := 0) (off := no) c (fun _ => rfl) fun l r u y my f mf => by
    obtain ⟨x, m, k⟩ := w l r u y my f mf
    refine ⟨x, k, subD.2.1 _ m, ?_⟩
    have := g.2 _ m
    cases f <;> cases x <;> try trivial
    simp only [any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    exact let ⟨r, p, q, v⟩ := this; ⟨r, q, v, subD.2.2.1 r p⟩
  rw [bods_eq] at a b
  exact ⟨ins, pre_of c a h.2 fun p m => ⟨(h.1 p m).1, (h.1 p m).2, (subD.2.2.2.1 p m).1.2⟩, b⟩
end LedgerRules.Safe.ReaderScenes
