import ProjectedQuotients.StaggeredTestDefinitions
/-! # Definitions: the value at a point and the fibre of a plane -/
open Polynomial
namespace ProjQuotientTest
variable {B K W ι : Type} [Field B] [Field K] [Algebra B K]

/-- The value `φ(ξ) ∈ K^(1+w)`. -/
noncomputable def valAt (ξ : K) (φ : Vec B W) : K × (W → K) := (aeval ξ φ.1, fun i => aeval ξ (φ.2 i))

/-- `(1, U(x))` lies in the fibre of `Pl` at `x`. -/
def InFibre (x : ι → B) (U : ι → W → B) (Pl : Submodule B[X] (Vec B W)) (p : ι) : Prop :=
  ∃ a ∈ Pl, a.1.eval (x p) = 1 ∧ ∀ i, (a.2 i).eval (x p) = U p i
end ProjQuotientTest
