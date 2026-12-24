import MappingClasses.Returns.Layers

/-!
# Crossings and closest returns

Two arcs that leave the same puncture are lifted to chords from one cusp `p` to cusps `r` and `s`, and we call them the
arcs `r` and `s`. Think of `r` as a long leaf and of `s` as a transversal. A crossing of the two is named by the deck
transformation `u` that moves the second chord across the first. Following `r` up to the crossing and going back along
`s` gives *the arc of* `u`, from `p` to `u p`. Its reverse is the arc from `p` to `u⁻¹ p`.

A *closest return*, or just a *return*, is a crossing at which `r` comes nearer to the start of `s` than ever before.
For simple `r` and `s` these are exactly the crossings whose arcs are simple (`mem_returns_iff`). We take the second
description as the definition, since it is symmetric in the two arcs.

The *step* from a return `u` to the next return `v` is `v * u⁻¹`. A *spiral* is a run of equal steps, such as `r` makes
while it winds around a curve.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The direction of the crossing `u`. It *rises* if `s` comes from the side of `r` that is earlier in the order around
`p`. -/
def Rises (p r s : Cusp) (u : Perm Cusp) : Prop := Ccw p (u p) r ∧ Ccw p r (u s)

/-- An arc from `p` that makes the crossings `u` and `v` with `s` makes `u` first, or else `u = v`. -/
def Before (p s : Cusp) (u v : Perm Cusp) : Prop := Shields p (u p) (u s) (v p) (v s)

namespace Triangulation

variable (T : Triangulation) (p r s : Cusp)

/-- The crossings of the arcs from `p` to `r` and from `p` to `s`. -/
def meets : Set (Perm Cusp) := {u | u ∈ T.deck ∧ Linked p r (u p) (u s)}

/-- The closest returns of `r` to the transversal `s` are the crossings whose arcs are simple. -/
def returns : Set (Perm Cusp) := {u | u ∈ T.meets p r s ∧ T.IsArc (p, u p)}

/-- `u` is the first crossing along `r`. -/
structure IsFirst (u : Perm Cusp) : Prop where
  mem : u ∈ T.meets p r s
  before : ∀ {v}, v ∈ T.meets p r s → Before p s u v

/-- `v` is the next return after `u`. -/
structure Consecutive (u v : Perm Cusp) : Prop where
  left : u ∈ T.returns p r s
  right : v ∈ T.returns p r s
  ne : u ≠ v
  before : Before p s u v
  between : ∀ w ∈ T.returns p r s, Before p s u w → Before p s w v → w = u ∨ w = v

/-- A spiral ends at the return `v`: the step from `v` to the next return differs from the step that led to `v`. -/
def EndsSpiral (v : Perm Cusp) : Prop :=
  ∃ u w, T.Consecutive p r s u v ∧ T.Consecutive p r s v w ∧ w * v⁻¹ ≠ v * u⁻¹

/-- `u` is a closest return of each of `r₀` and `r₁` to each of `s₀` and `s₁`. -/
def IsCommonReturn (r₀ r₁ s₀ s₁ : Cusp) (u : Perm Cusp) : Prop :=
  u ∈ T.returns p r₀ s₀ ∧ u ∈ T.returns p r₀ s₁ ∧ u ∈ T.returns p r₁ s₀ ∧ u ∈ T.returns p r₁ s₁

end Triangulation

end MappingClasses
