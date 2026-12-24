import DepthHierarchy.Formulas.ThreeCNF
/-!
# The ordering principle (Section 11.3)
-/
namespace DepthHierarchy
open ProofSystems

namespace OP
variable (m : ℕ)

inductive Var
  | precedes (a b : Fin m)
  | aux (b : Fin m) (j : Fin (m + 1))

inductive Clause
  | irreflexive (a : Fin m)
  | transitive (a b c : Fin m)
  | notMinimal (b : Fin m) (piece : Piece m)

def lit : Clause m → Fin 3 → Literal (Var m)
  | .irreflexive a => fun _ => (.precedes a a, false)
  | .transitive a b c => ![(.precedes a b, false), (.precedes b c, false), (.precedes a c, true)]
  | .notMinimal b piece => split (.aux b) (fun a => (.precedes a b, true)) piece

instance : Finite (Var m) := .of_equiv _ (proxy_equiv% _)
instance : Finite (Clause m) := .of_equiv _ (proxy_equiv% _)

end OP

/-- "In a strict partial order on `m` points, every point has another below it." -/
abbrev OP (m : ℕ) : ThreeCNF := { Var := OP.Var m, Clause := OP.Clause m, lit := OP.lit m }

end DepthHierarchy
