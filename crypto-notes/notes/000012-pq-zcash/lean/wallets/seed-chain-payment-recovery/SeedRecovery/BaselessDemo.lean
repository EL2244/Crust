import SeedRecovery.BaselessWallet
import SeedRecovery.ScenePremises
/-! The wallet without Base on the demo node (its lx leaves and floor rows are not read): when obeyed, all is credited; with the opening dropped the thin payment passes check0,
    is mined, is in neither record, and the hand-over opens it. Kernel-checked runs, no call certificate. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List
set_option maxRecDepth 100000
abbrev X0 := XD []
def y0 (salt : Nat) : Option (Pay0 Nat) := if salt < 20 then none else some ⟨adr 2 1, 4242, if salt = 20 then some 1 else none, [salt]⟩
def memo0 (a : Ask) (q : SReq Nat) : List Nat :=
  let es := ((q.cells.zip [y0 a.salt]).zipIdx.mapM (X0.cellE0 o (vr 1) q)).getD []; let n := (q.chg o P).getD ⟨0, 0, 0, 0⟩
  X0.put o (X0.rcd o (X0.chg o (vr 1)) n.psi [putV o n.v, mix DomainTagNumber.co [a.salt, 99]]) (es.map (·.1)) ++ es.map (·.2.1)
def ask0 (a : Ask) : Ask := { a with em := fun q _ => memo0 a q }
def pay0 (salt : Nat) (i : Sl) (v : U) : Ask := let s := adr 2 1
  ask0 (one 1 salt i (.out fun psi => X0.note o s.pk (X0.fp o s.pk (X0.hr o s)) (X0.ch0 o (vr 1) s 4242) psi v (X0.ht o [salt])) none 0 10)
def sc0 (opened : Bool) : Option Sc := do
  let a := ask0 (askDeposit 1 11); let b := ask0 (askDeposit 1 12)
  let ([p, r], s) ← (Sc.idle {} 2).go [] [a, b] | none
  let s ← if opened then fin ((s.idle 1).go [] [pay0 20 (chgOf a p) 9]) else some (s.idle 2)
  fin ((s.idle 1).go [] [pay0 21 (chgOf b r) 7])
/-- node accepts, all signatures are presses that pass check0; payee's credits, payer's own reads, history marks, the hand-over on the last body -/
def view0 (s : Sc) := let R sd := X0.Rec0 o P HD (au sd) (vr sd) s.bods
  (s.node && s.signed && s.prs.all fun p => (sign o P box (fun _ _ => true) p.sd p.q).isSome &&
      [11, 12, 20, 21].any fun k => p.ev.z == mix DomainTagNumber.co [k, 99] && (X0.check0 o P (au 1) (vr 1) p.q p.ev.z [y0 k]).isSome,
    [(Ver.crs (R 2)).map (·.nt.v.toNat), (Ver.crs (R 1)).map (·.nt.v.toNat), (Ver.outs (R 1)).map (·.nt.v.toNat), (((R 1).map evS).filter (·.1 == 5)).map (·.2.2.1),
     (s.bods.getLastD []).flatMap fun b => (X0.hand o (vr 1) (adr 2 1) 0 b 0).flatMap fun h => (X0.take0 o P (au 2) (vr 2) h b 0).flatMap fun y => [y.1, y.2.1.v.toNat]])
def z1 : Sc := eval% (sc0 true).getD {}
def z0 : Sc := eval% (sc0 false).getD {}
theorem obeyed0 : view0 z1 = (true, [[9, 7], [99, 99, 89, 91], [9, 7], [1, 1, 0, 0], [1, 7]]) := by decide +kernel
theorem hidden0 : view0 z0 = (true, [[], [99, 99, 91], [], [1, 1, 1], [1, 7]]) := by decide +kernel
end LedgerRules.Safe.Ex
#print axioms LedgerRules.Safe.Ex.hidden0
