import MappingClasses.Definitions

/-!
# Words in Dehn twists

Lift a twist so that it fixes the cusp `∞`. Seen from there, everything beyond a lift of the curve slides along that
lift by one period.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- All lifts of the curve `γ`, in both directions. -/
def Triangulation.axes (T : Triangulation) (γ : Perm Cusp) : Set (Perm Cusp) :=
  {β | (∃ δ ∈ T.deck, δ * γ * δ⁻¹ = β) ∨ ∃ δ ∈ T.deck, δ * γ⁻¹ * δ⁻¹ = β}

/-- `L` lists, in order, the axes in `R` that the arc from `x` to `y` crosses from right to left. -/
def AxesCrossed (R : Set (Perm Cusp)) (x y : Cusp) (L : List (Perm Cusp)) : Prop :=
  (∀ β, β ∈ L ↔ β ∈ R ∧ x ∉ leftOf β ∧ y ∈ leftOf β) ∧ L.Pairwise fun β β' => leftOf β' ⊂ leftOf β

/-- `φ` is a lift of the right-handed Dehn twist about the curve `γ`. The direction of `γ` does not matter. -/
def Triangulation.IsTwist (T : Triangulation) (γ φ : Perm Cusp) : Prop :=
  ∀ x, ∃ L, AxesCrossed (T.axes γ) ⊤ x L ∧ φ x = L.prod x

/-- A word in Dehn twists lists curves, by their normal coordinates, with an exponent for each. -/
abbrev TwistWord : Type := List (SystemCode × Binary ℤ)

/-- `φ` is the product of the twists in the word. The last letter acts first. -/
inductive Triangulation.Spells (T : Triangulation) : TwistWord → Perm Cusp → Prop
  | nil : Spells T [] 1
  | cons {γ τ φ w} (k : ℤ) : T.IsCurve γ → T.IsTwist γ τ → Spells T w φ →
      Spells T ((T.systemCode (T.axes γ), ⟨k⟩) :: w) (τ ^ k * φ)

end MappingClasses
