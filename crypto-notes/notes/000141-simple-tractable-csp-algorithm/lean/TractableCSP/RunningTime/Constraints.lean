import TractableCSP.Definitions
import Shared.Complexity.PolyTime.Tactic

/-! # Checking the constraints of an instance in polynomial time -/

namespace TractableCSP
open Complexity

variable {α D E : Type} {Γ : ConstraintLanguage D} [Finite E] [Coded E] {e : α → Tree} {n : α → ℕ}

/-- Given values s from a fixed finite set, each constraint is checked by looking its values up in a fixed table. -/
theorem pdec_constraints (allowed : ∀ i, (Fin (Γ.arity i) → E) → Prop) {I : ∀ a, Instance Γ (Fin (n a))}
    {s : ∀ a, Fin (n a) → E} (hI : PTime e I) (hs : PTime e s) :
    PDec e fun a => ∀ c ∈ I a, allowed c.1 fun j => s a (c.2 j) := by
  have values : PTime (ext e fun a => Constraint Γ (Fin (n a)))
      fun x => (⟨x.2.1, fun j => s x.1 (x.2.2 j)⟩ : Constraint Γ E) := by polytime
  exact PDec.ballList hI (PDec.of_finite (fun c : Constraint Γ E => allowed c.1 c.2) values)

end TractableCSP
