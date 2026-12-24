import HostPrograms.SharedHost
import LedgerSpec.TickHistory
/-! Host code shared by the histories. -/
namespace PrimeDesign.BuilderHist
variable (c : Cfg) (x : W)
abbrev Stp := W × List W
def tip (s : W × List (Nat × W)) (e : Nat) : W := (s.2.lookup e).getD 0
/-- The stamps of epoch e; with the anchor before each. -/
def eps (B : List (List Stp)) (e : Nat) : List Stp := (B.zipIdx.filter (c.ep ·.2 = e)).flatMap (·.1)
def wds (M : List (W × Stp)) : List W := M.flatMap (·.2.2)
/-- The path to x in the full list l of depth d. -/
def pth (d : Nat) (l : List W) (j : Nat) (up : List W) : Pg Pth := do
  let i := l.idxOf x / c.ch; pure ⟨(l.drop (c.ch * i)).take c.ch, i, ← sibs .nd (h .ch) c.ch i d l, j, up⟩
end BuilderHist
namespace SparseTrees
/-- Siblings of place i in a sparse tree, from the top. -/
def ssib (t : Tag) (i : Nat) : Nat → List W → Pg (List W)
  | 0, _ => pure []
  | d + 1, l => if i.testBit d then do pure ((← sparse t d (l.take (2 ^ d))) :: (← ssib t i d (l.drop (2 ^ d))))
    else do pure ((← sparse t d (l.drop (2 ^ d))) :: (← ssib t i d (l.take (2 ^ d))))
def gaps (l : List W) : List (W × W) := (0 :: sorted (l.map swap)).zip (sorted (l.map swap) ++ [-1])
end PrimeDesign.SparseTrees
