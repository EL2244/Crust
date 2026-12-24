import PolyMultipliers.ArgumentDefinitions
/-! # Definition for the expansion of long challenges (non-interactive form) -/
namespace ProjQuotientTest
open PolyMultLevels (Prog Log Query)
variable {Col Lab Ctr Str Inp : Type}

/-- One oracle with answers in `Lab`. An input is an ordinary one or `(expand, label, counter)`. The log pairs
an ordinary query with its label and the expansion of that label, from which a challenge is decoded. -/
def runX (tag : Inp → Query Col Lab Str) (H : Inp ⊕ Lab × Ctr → Lab) :
    Prog (Inp ⊕ Lab × Ctr) Lab → Log Col Lab (Ctr → Lab) Str → Log Col Lab (Ctr → Lab) Str
  | .stop, log => log
  | .ask (.inl x) next, log =>
      runX tag H (next (H (.inl x))) ((tag x, H (.inl x), fun c => H (.inr (H (.inl x), c))) :: log)
  | .ask (.inr p) next, log => runX tag H (next (H (.inr p))) log
end ProjQuotientTest
