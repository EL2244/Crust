import SeedRecovery.HonestRun
/-! Rules outside Check: whole ranges, the extra-leaf rule IX and the pin rule. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List
set_option maxRecDepth 100000
/-- A joint bundle: 3 signs cell 0 (its input, a planted note), 1 signs cell 1 (its input, a void, its fee note). Then 1 pays thin on the planted key. -/
def joint : Option (Sc × SReq Nat) := do
  let (s, i1, i2, i3) ← pre []
  let .sp j1 _ := i1 | none
  let X := XD []; let f := X.feeN o P (au 1) (vr 1) 5 0 0
  let a : Ask := { sd := 3, salt := 21, cells := [([i3, toP [] 3 (junk i1) 99], none), ([i1, void], none)], h := 4, till := 9, press := false, fee := some (f.pk, f.rcm) }
  let (p, _) ← s.plan [] a; let c0 ← p.q.cells[0]?; let c1 ← p.q.cells[1]?; let c1 := { c1 with blinds := c1.blinds.set 0 (key kD 1 j1).bl }
  let l0 := c0.link o P (au 3) 0 1; let l1 := c1.link o P (au 1) 1 2; let hd := { p.q.hd with As := [l0, l1].map (·.cell (val o) P) }
  let p0 := { p with q := { p.q with hd, cells := [c0] }, hx := p.hx.take 1, prev := l1 }
  let p1 := { p with q := { p.q with hd, lo := 1, cells := [c1] }, hx := p.hx.drop 1, prev := l0, nw := false, au := au 1 }
  let ar := archS o P HD (fun _ => (P, HD)) (mbs [] s.ch); let an ← ar.ancs.getLast?; let x := an.word o P; let rs := ar.views.map (·.root)
  let w (p : Plan Nat) (sd) := p.wits o P (nks kD sd) an (ar.find o P an.n) (HD.build o ar.views) []
  let ws := (← w p0 3) ++ (← w p1 1); let b := p1.body o P HD (P.x an.n) 1 ws
  let s := Sc.idle { s with
    ch := [[(b, an.n, x)]] :: s.ch, sig := (au 3, p0.q.msg o P) :: (au 1, p1.q.msg o P) :: s.sig, fl := ⟨21, rs.getD 3 0, true, pathOf o DomainTagNumber.nd P.dH rs 3⟩ :: s.fl
    X := ws.zipIdx.flatMap (fun (y, j) => [(.v (b.vpub o P x j), .v [] y.1), (.s (b.spub o P j), .s y.2)]) ++ s.X } 1
  pure (← fin (s.go [] [pay [] 1 30 i2 (thinP 2 1 666 (outN p) 2000 i1 0 (← s.cl 4 0 0 1 6)) 7 6 10]), p1.q)
def xJ : Sc × SReq Nat := eval% joint.getD ({}, ⟨⟨0, [], 0, 0, 0, 0, 0, []⟩, 0, [], [], none⟩)
/-- The ledger's own device passes the range, whose outputs are voids and whose fee note is the wallet's; it is the one signature of 1 with no press -/
theorem w_range : (xJ.1.good [] (eval% BT.of kD (xJ.1.D [])) && xJ.1.prs.all (·.ok []) && (sign o P box (fun _ _ => true) 1 xJ.2).isSome && (xJ.2.acts false).all (isVoid o) &&
    (xJ.2.chg o P).any (fun n => n == (XD []).feeN o P (au 1) (vr 1) 5 n.psi n.v) && xJ.1.sig.filter (·.1 == au 1) == [(au 1, xJ.2.msg o P)] && xJ.1.strand []) = true := by decide +kernel
/-- the miner of block 5 writes an lx over a made-up header -/
def noIX : Option Sc := do
  let (s, i1, i2, _) ← pre []; let X := XD []
  let n := X.note o (adr 2 1).pk (X.fp o (adr 2 1).pk (X.hr o (adr 2 1))) 666 5 9 (X.ht o [2000]); let c := ([(n.cm o, 5), (nfI i1, 0)], [])
  let hs := [blkRoot o [mix DomainTagNumber.wtx [Cl.rt o c]] [] 0, 0]
  let s := Sc.idle { s with lxs := [(5, lxOf o 0 0 hs)] } 2; let l ← s.lv[5]?
  fin (s.go [] [pay [] 1 30 i2 (thinP 2 1 666 n 2000 i1 0 ⟨c, c, [], 1, 0, 0, [], 0, 0, hs, 0, pathOf o DomainTagNumber.nd P.dI l 0 ++ pathOf o DomainTagNumber.nd P.dH (s.lv.map (root o DomainTagNumber.nd P.dI)) 5⟩) 7 6 10])
def xI : Sc := eval% noIX.getD {}
theorem w_ix : (xI.valid && xI.h1 [] && !xI.node && xI.strand []) = true := by decide +kernel
/-- pinned on a fork that holds the parent, proved on one that lacks it -/
def noPin : Option Sc := do
  let as := [askDeposit 1 11, askDeposit 1 12]
  let ([u, v], s) ← (Sc.idle { pin := true } 2).go [] as | none
  let s := s.idle 1; let i1 := chgOf (askDeposit 1 11) u; let f := fatP 2 1 0
  let ([p], a) ← s.go [] [pay [] 1 20 i1 f 9 4 9] | none
  let a := a.idle 1; let n := outN p; let r := pay [] 1 30 (chgOf (askDeposit 1 12) v) (thinP 2 1 (chP 1 f n) n 1000 i1 0 (← a.cl 4 0 0 0 6)) 7 6 10
  let (q, a) ← a.plan [] r; let (k, s) ← ({ s.idle 2 with prs := a.prs } : Sc).prove r q
  pure { s with ch := [k] :: s.ch }
def xP : Sc := eval% noPin.getD {}
theorem w_pin : ((eval% BT.of kD (xP.D [])).ok kD (xP.D []) && xP.node && xP.h1 [] && xP.prs.all (fun p => ((XD []).check o P HD (bsP o P no 2) (au p.sd) (vr p.sd) p.q p.evP).isSome) &&
    !xP.pinned && xP.strand []) = true := by decide +kernel
end LedgerRules.Safe.Ex
#print axioms LedgerRules.Safe.Ex.w_range
#print axioms LedgerRules.Safe.Ex.w_ix
#print axioms LedgerRules.Safe.Ex.w_pin
