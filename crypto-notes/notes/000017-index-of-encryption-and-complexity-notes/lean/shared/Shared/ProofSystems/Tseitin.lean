import Shared.Algebra.Graphs.MultigraphDefs
import Shared.ProofSystems.CNF
/-!
# Tseitin formulas

A graph has a variable on each edge and a charge, 0 or 1, at each vertex. The formula says that the variables at each vertex
add up to its charge modulo 2. The edges at `u` are `G.cut {u}`; a loop would be counted twice, so it is left out.
-/
noncomputable section
namespace ProofSystems.Tseitin
variable {V E : Type} [Fintype E] (G : Multigraph V E) (charge : V → ZMod 2)

/-- The variables at `u` add up to its charge. -/
def HoldsAt (u : V) (x : E → Bool) : Prop := (((G.cut {u}).filter fun e => x e).card : ZMod 2) = charge u

variable [DecidableEq E]

/-- For each set `T` of edges at `u` that has the wrong parity, a clause says that the true edges at `u` are not exactly `T`. -/
def clausesAt (u : V) : CNF E :=
  ((G.cut {u}).powerset.filter fun T => (T.card : ZMod 2) ≠ charge u).toList.map fun T =>
    (G.cut {u}).toList.map fun e => (e, decide (e ∉ T))

def formula [Fintype V] : CNF E := Finset.univ.toList.flatMap (clausesAt G charge)

end ProofSystems.Tseitin
