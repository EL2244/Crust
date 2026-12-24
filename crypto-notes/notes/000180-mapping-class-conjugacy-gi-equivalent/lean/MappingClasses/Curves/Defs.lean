import MappingClasses.Arcs.Defs

/-!
# Curves on a punctured surface

As in `Definitions`, a deck transformation without a fixed cusp stands for its oriented *axis*, which is a lift of a
closed geodesic. A class with the lift `f` takes the axis `γ` to the axis `f * γ * f⁻¹`. This file restates the notions
of Section 6.2 in the simpler form that they take on a punctured surface, where the deck group is the fundamental group.
`Curves/Punctured` shows that they agree with those of `Definitions`.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The axis of `γ` crosses the chord from `x` to `y`. -/
def Separates (γ : Perm Cusp) (x y : Cusp) : Prop := ¬ (x ∈ leftOf γ ↔ y ∈ leftOf γ)

/-- The class `f` maps the curves in `R` onto themselves. -/
def Preserves (f : Perm Cusp) (R : Set (Perm Cusp)) : Prop := ∀ γ, f * γ * f⁻¹ ∈ R ↔ γ ∈ R

namespace Triangulation

variable (T : Triangulation)

/-- The two axes are lifts of the same oriented closed path. -/
def SameCurve (γ γ' : Perm Cusp) : Prop := ∃ δ ∈ T.deck, δ * γ * δ⁻¹ = γ'

/-- All lifts, in both directions, of the curves in a list. -/
def curves (L : List Lift) : Set (Perm Cusp) := {γ | ∃ β ∈ L, T.SameCurve β.1 γ ∨ T.SameCurve β.1⁻¹ γ}

/-- `γ` is a curve whose orbit under `f` is finite. -/
def HasFiniteOrbit (f γ : Perm Cusp) : Prop := T.IsCurve γ ∧ ∃ n : ℕ, 0 < n ∧ T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹)

/-- The class has infinite order, and no curve has a finite orbit (compare Fact 6.3(a)). -/
def IsPseudoAnosov (f : Perm Cusp) : Prop := ¬ T.IsPeriodic f ∧ ∀ γ, ¬ T.HasFiniteOrbit f γ

/-- The canonical reduction system: the curves that have a finite orbit and cross no curve with a finite orbit. -/
def crs (f : Perm Cusp) : Set (Perm Cusp) := {γ | T.HasFiniteOrbit f γ ∧ ∀ δ, T.HasFiniteOrbit f δ → ¬ Crosses γ δ}

end Triangulation

end MappingClasses
