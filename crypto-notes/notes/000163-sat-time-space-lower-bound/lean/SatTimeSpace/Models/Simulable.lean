import SatTimeSpace.Definitions.RAM
import SatTimeSpace.Models.SmallSpace
/-!
# The models for which the lower bound holds
-/
namespace SatTimeSpace

/-- Random access to a string, with zeros beyond its end. -/
def bitAt (x : List Bool) (i : ℕ) : Bool := x.getD i false

/-- One process simulates all programs of the model. It is given the code of a program, a bound on
its space in unary, and the length of the input in binary. So a step is simulated in time and space
polynomial in the size of the program, its space and log n.

The polynomial is the same for all programs, and that is why ε will be. -/
def Model.Simulable (M : Model) : Prop :=
  ∃ (δ : Type) (_ : Enc δ) (_ : Data δ) (code : M.Program → δ),
    SmallSpace fun (p : δ × Unary × ℕ) X b T =>
      ∃ P x s S, s ≤ S ∧ p = (code P, ⟨S⟩, x.length) ∧ X = bitAt x ∧ M.Answers P x b T s

end SatTimeSpace
