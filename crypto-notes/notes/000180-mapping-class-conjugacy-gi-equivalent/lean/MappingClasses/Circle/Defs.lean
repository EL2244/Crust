import MappingClasses.Circle.Tactic

/-!
# Maps of a circle

A *circle* is any linearly ordered set, closed up, with the cyclic order `Ccw`. The main example is the set of cusps.
For a closed surface, the simple arcs that leave its vertex form another. This file defines the maps that keep the
cyclic order, their translation numbers, and rotations.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The map keeps the cyclic order. -/
def PreservesOrder (φ : α → β) : Prop := ∀ ⦃x y z⦄, Ccw x y z → Ccw (φ x) (φ y) (φ z)

/-- `g` has translation number `θ` (Section 6.3). On a line that is ordered by `lt`, the orbit of `x` under `g` advances
`θ` times as fast as its orbit under `τ`. Only rational translation numbers occur in the proof. -/
def Translates {α : Type*} (lt : α → α → Prop) (τ g : Perm α) (x : α) (θ : ℚ) : Prop :=
  ∀ (n : ℕ) (k : ℤ), (k < n * θ → lt ((τ ^ k) x) ((g ^ n) x)) ∧ (n * θ < k → lt ((g ^ n) x) ((τ ^ k) x))

/-- `ψ` turns the circle counterclockwise by one `n`-th of a full turn. It has order `n`, and takes each point to the
next point of its orbit. -/
structure IsRotation (ψ : Perm α) (n : ℕ) : Prop where
  two_le : 2 ≤ n
  orderOf_eq : orderOf ψ = n
  next : ∀ (x : α) (k : ℕ), ¬ Ccw x ((ψ ^ k) x) (ψ x)

end MappingClasses
