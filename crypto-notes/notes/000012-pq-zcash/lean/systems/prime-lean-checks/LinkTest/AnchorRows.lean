import LinkTest.LoadTest
/-! Rows that read an anchor; the small circuit's rules. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
/-- Tree root, its digest, the target. -/
def anchorG (t : Dv) : G (Dv × Dv × Dv) := do let q ← hh X .zb [none]; pure (q.1[0]!, q.2, t)
def liftUnder (a : Dv) (q : Dv × Dv × Dv) : G Unit := do eqd X (← above X a) q.1; eqd X q.2.1 q.2.2
def liftOrSame (a : Dv) (q : Dv × Dv × Dv) : G Unit := do
  let r := (← above X a).add q.1; let b ← bitOn X r.a; dot0 X [(b, r), (add b (X.k 1), a.add q.2.2)]; dot0 X [(b, q.2.1.add q.2.2)]
/-- d and v of a spend under the anchor q: of a child Live header, or of a new note. -/
def payIn (q : Dv × Dv × Dv) : Option HF → G (Dv × Form)
  | some s => do let d ← oldIn X s; liftOrSame X s.b q; pure d
  | none => do
    let n ← note X; let e ← peek X .nf [some n.mky, none]; let f ← nfs X n.mky e; let d ← spendG X n.cm n.ak f.1 f.2; let m ← mem X .tg; eqd X m.1 n.cm
    liftUnder X (← hh X .st [none, some (int e), some m.2]).2 q; pure (d, n.v)
variable (l r o : HF)
def liftRow : G Unit := do let q ← anchorG X o.b; liftUnder X l.b q; out X o { l with b := o.b }
def shutRow : G Unit := do lvOut X o l.i (← hh X .ez [some l.b, some (int l.i), none, none]).2 l.c
def payOld : G Unit := do let s ← left X l; let q ← anchorG X o.b; liftOrSame X l.b q; let t ← twoOut X; net X l t.2; extra X s t.1; bunOut X o o.b s.Y d0
def tickGather : G Unit := do let q ← anchorG X o.b; liftUnder X r.b q; seek 0; gather X l { r with b := o.b } o
def payTwo (a b : Option HF) : G Unit := do
  let q ← anchorG X o.b; let a ← payIn X q a; let b ← payIn X q b; let t ← twoOut X
  eq1 X (← plus X (← plus X (X.k MX) a.2) b.2) t.2; bunOut X o o.b (← oneChunk X .act (a.1 :: b.1 :: t.1)) d0
def small : List Rule := [r1 8 rangeStart, ⟨17, 17, rangeJoin⟩, r1 17 rangeOpen, r0 (rangeOut · · d0), r1 17 rangeSub, r0 fileOpen, r1 8 fileNext, ⟨8, 8, clearJoin⟩, r0 noteStart,
  ⟨8, 9, bindRow⟩, r1 10 fileMember, ⟨11, 10, lvExtend⟩, ⟨11, 9, spendAttach⟩, ⟨12, 0, spendRoot⟩, r0 outputAttach, r1 13 outputRoot, ⟨14, 14, actSum⟩, r1 14 liftRow, r1 18 liftRow,
  r1 15 liftRow, r1 11 liftRow, r1 14 feeJoin, r0 feeStart, r1 16 authWalk, ⟨18, 16, authJoin⟩, r1 18 closeRow, ⟨15, 15, gather⟩, r1 15 gather1, r1 15 out, r1 18 out, r1 14 out,
  r1 16 out, r1 17 out, ⟨18, 16, joinClose⟩, ⟨11, 11, spendTwo⟩, r1 14 payOld, ⟨15, 15, tickGather⟩, r0 (payTwo · · none none), r1 11 fun X l o => payTwo X o l none,
  ⟨11, 11, fun X l r o => payTwo X o l r⟩, r1 9 lvOpen, ⟨11, 10, lvCross⟩, r1 11 shutRow]
end PrimeDesign.CircuitLink
