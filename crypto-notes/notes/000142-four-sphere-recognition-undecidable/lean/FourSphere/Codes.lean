import FourSphere.Statements
import Shared.Complexity.Computability.PartrecTypes

/-!
# Complexes and knots as the inputs of Turing machines

The statements speak of partial recursive functions. The proofs use the Turing machines of the shared library, with its tactic
`computable`. The library shows that the two compute the same functions, and here we apply this to complexes and knots.
-/
noncomputable section

namespace FourSphere

open Complexity

instance : Coded SimplicialComplex := .comap SimplicialComplex.faces fun _ _ => SimplicialComplex.ext

instance : Coded PlacedPair := .comap PlacedPair.data <| by rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟩; rfl

theorem decidableFrom_faces {P : SimplicialComplex → Prop} {S : Set (Subtype P)} :
    DecidableFrom (·.1.faces) S ↔ IsDecidable S :=
  computableFrom_iff_ctime.trans (computable_iff_ctime (α := Subtype P)).symm

theorem decidableFrom_data {S : Set TwoKnot} : DecidableFrom (·.1.data) S ↔ IsDecidable S :=
  computableFrom_iff_ctime.trans (computable_iff_ctime (α := TwoKnot)).symm

variable {α : Type} [Coded α] [Primcodable α] [ComputablyCoded α]

theorem computable_faces {n : ℕ} {M : α → TriangulatedManifold n} : Computable (fun a => (M a).1.faces) ↔ TuringComputable M :=
  computable_iff_turingComputable

theorem computable_data {K : α → TwoKnot} : Computable (fun a => (K a).1.data) ↔ TuringComputable K :=
  computable_iff_turingComputable

/-- A machine can read the faces of a manifold, since they are its code. -/
theorem turingComputable_faces : TuringComputable fun M : TriangulatedManifold 4 => M.1.faces :=
  show TuringComputable fun M : TriangulatedManifold 4 => M by computable

end FourSphere
