import LinkTest.LoadTest
/-! Null and identity ids, then the plans. -/
namespace PrimeDesign.CircuitLink
/-- Hints: runs of rows to use, an order of blocks. -/
abbrev Hint := List (Nat × Nat) × Array Nat
def File.only (f : File) (l : List (Nat × Nat)) : File := { f with rows := l.flatMap fun p => (f.rows.drop p.1).take p.2 }
def loadAll (ps : List Plan) (h : File → Hint) (z : Cf) (f : File) : Option Form := let o := (h f).2; let f := f.only (h f).1; let X := base o z f
  if X.ed f.pub d0 || (1 < f.kid.length / 4 && X.ed f.pub (f.root 0)) then some (X.k 1) else load ps X f
end PrimeDesign.CircuitLink
