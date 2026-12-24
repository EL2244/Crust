import LinkTest.SigningCircuit
import LinkTest.EitherKindSlots
/-! The check for the release circuit r: one straight-line program for each mode. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
def movG (path : Bool) (a : Dv) (q : Dv × Dv × Dv) : G Unit := if path then underG X a q else eqd X a q.2.2
def list2 : G (List Dv × Dv) := do
  let a ← chunk X; let b ← chunk X; let g ← gate X (a.2.add (← h1 X .nd [a.2, b.2])); dot0 X [(add g.1 (X.k 1), b.2.add (X.cw (em X.z 0)))]
  pure (a.1 ++ b.1, ← h1 X .list [⟨X.k 2, g.1, [], []⟩, a.2.add g.2])
def skipPay : G Unit := do let _ ← hh X .fee (.replicate 6 none)
variable (l o : HF)
def lastOf (kid : Bool) (s : Sn) : G Unit := if kid then do
    let q ← hh X .sg [some s.avk, some s.m, some s.top, none]; let n := q.1[3]!; eqd X n ⟨n.a, X.k 1, [], []⟩; eqd X q.2 l.d; le X n.a s.pl
  else eq1 X s.t (X.k 1)
/-- Roots and account word of a whole approval. -/
def approve (kid : Bool) : G (List Dv × Dv) := do let s ← signedG X; let r ← walkG X s; let u ← h1 X .on [s.avk, s.m]; lastOf X l kid s; pure (r, u)
def closeR (A : Dv) : G Unit := do stampOut X o o.b (← oneChunk X .wd [← h1 X .wd [A]])
def sumR (A : Dv) (ws : List Dv) : G Unit := do let a ← list2 X; let b ← list2 X; eqd X a.2 A; netG X (a.1 ++ ws) b.1; closeR X o b.2
def netR (s i j t : Form) : G Unit := do let a ← alu X s i []; eq1 X a.1 t; eq1 X (← band X (← alu X j [] a.2).1 (X.k 255)) []
/-- The five roots of a payment; i, j: the net of a child Act. -/
def payG (q : Dv × Dv × Dv) (i j : Form) (live sp : Bool) : G (List Dv) := do
  let g := fun k => min (k - 2) 1
  let s ← slots X q (X.k MX) [] [⟨X.ch 6 0, live, false, l, if sp then (· - 2) else g⟩, ⟨X.ch 4 1, false, false, l, g⟩, ⟨X.ch 3 0, false, false, l, g⟩, ⟨X.ch 3 1, false, false, l, g⟩]
  let f ← feeG X; netR X s.2.1 i j (← plus X (← plus X f.2.2 f.2.1) s.2.2); pure (s.1 ++ [f.1])
def relJoin (p : Bool) : G Unit := do let a ← approve X l false; less4 X l.d a.2; movG X p l.b (← anchorG X o.b); skipPay X; sumR X o l.c (a.1 ++ .replicate 5 d0)
def relClose (p : Bool) : G Unit := do movG X p l.b (← anchorG X o.b); closeR X o l.c
def relKeep (p : Bool) : G Unit := do
  movG X p l.b (← anchorG X o.b); skipPay X; let _ ← list2 X; let _ ← list2 X; let m ← mem X .wd; eqd X m.2 l.c; nzd X m.1; stampOut X o o.b (← oneChunk X .wd [m.1])
def relPay (kid sp : Bool) : G Unit := do let a ← approve X l kid; let d ← payG X l (← anchorG X o.b) [] [] true sp; sumR X o (X.cw (eps X.z .act)) (a.1 ++ d)
def relAct (p : Bool) : G Unit := do let a ← approve X l false; let q ← anchorG X o.b; movG X p l.b q; let d ← payG X l q l.i l.j false false; sumR X o l.c (a.1 ++ d)
def relPass (p : Bool) : G Unit := do movG X p l.b (← anchorG X o.b); out X o { l with b := o.b }
def relRule (md : Nat) (p : Bool) : Rule := match md with
  | 0 => r1 18 (relJoin · · · p) | 1 => r1 18 (relClose · · · p) | 2 => r1 15 (relKeep · · · p) | 3 => r1 0 (relPay · · · false false)
  | 4 => r1 16 (relPay · · · true false) | 5 => r1 14 (relAct · · · p) | 6 => r1 11 (relPay · · · false true) | 7 => r1 15 (relPass · · · p)
  | 8 => r1 18 (relPass · · · p) | 9 => r1 14 (relPass · · · p) | 10 => r1 16 out | 11 => r1 17 out | _ => r1 8 out
/-- A chain whose first bit is known to be on needs no split. -/
def live (s : Sel) : Sel := fun X f => let u := s X f; if X.e (u.headD []) (X.k 1) then [X.k 1] else u
def planR : Plan := ⟨nth 13 0, [live (nth 4 0)], fun ks => [(relRule ks[1]! (ks[0]! = 1)).go1]⟩
end PrimeDesign.CircuitLink
