import MappingClasses.Curves.Defs

/-!
# The language of closed surfaces

A closed surface is given by a triangulation `T` with one vertex, which we think of as a puncture that has been filled
in. We need a circle at infinity for it. The paper takes one from hyperbolic geometry. We use the oriented simple arcs
instead, in the order in which they leave the puncture. To compare the two, think of an arc as a loop of the closed
surface, and of that loop as the forward end of its axis.

The classes of the punctured surface act on this circle, and they are the lifts of the classes of the closed surface.
The fundamental group acts by the classes that push the puncture around a loop (Fact 8.1(a)). So both groups, `T.mod`
and `T.pi`, are groups of permutations, and we never have to form a quotient.

Pushing along a simple arc `x` moves all other points away from its reverse `x.rev` and towards `x`. So the chord from
`x.rev` to `x` is an axis, a lift of a curve to the universal cover of the closed surface. We call it the *wall* `x`.
Thus one object `x` is an arc, a point at infinity and an oriented line.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation)

/-- The triangulation describes a closed surface. -/
class IsClosed : Prop where
  vertices_eq : T.vertices = 1
  two_le_genus : 2 ≤ T.genus

/-- The loops that become contractible when the puncture is filled in. -/
def contractible : Subgroup (Perm Cusp) := Subgroup.closure {γ | γ ∈ T.deck ∧ ∃ x, γ x = x}

/-- A deck transformation that takes `∞` to `p`. It is unique up to contractible loops. -/
def position (p : Cusp) : Perm Cusp := Classical.epsilon fun γ => γ ∈ T.deck ∧ γ ⊤ = p

/-- The circle of the closed surface. A simple arc is represented by the end of a lift that begins at `∞`, within one
turn of the edge from `∞` to `0`. -/
def Circle : Type := {q : Cusp // q = 0 ∨ T.IsArc (⊤, q) ∧ 0 < q ∧ q < T.loop ⊤ 0}

instance : LinearOrder T.Circle := Subtype.instLinearOrder _

instance : Inhabited T.Circle := ⟨⟨0, .inl rfl⟩⟩

/-- The standard lift of a point of the circle. -/
def Circle.chord {T : Triangulation} (x : T.Circle) : Chord := (⊤, x.1)

/-- The point of the circle of which the simple chord `a` is a lift. -/
def point (a : Chord) : T.Circle := Classical.epsilon fun x => T.SameArc a x.chord

open Classical in
/-- The action of a class of the punctured surface on the circle. It determines the class. -/
def act (φ : Perm Cusp) : Perm T.Circle :=
  if h : Function.Bijective fun x : T.Circle => T.point (φ x.chord.1, φ x.chord.2) then .ofBijective _ h else 1

/-- `φ` fixes the base point, and acts on the fundamental group of the closed surface as conjugation by `γ`. -/
structure IsPush (γ φ : Perm Cusp) : Prop where
  isLift : IsLift T T φ
  apply_top : φ ⊤ = ⊤
  conj : ∀ δ ∈ T.deck, φ * δ * φ⁻¹ * (γ * δ * γ⁻¹)⁻¹ ∈ T.contractible

/-- A lift of the class that pushes the puncture around the loop `γ`. -/
def pushLift (γ : Perm Cusp) : Perm Cusp := Classical.epsilon (T.IsPush γ)

/-- The loop `γ` as a deck transformation of the closed surface. -/
def push (γ : Perm Cusp) : Perm T.Circle := T.act (T.pushLift γ)

/-- The fundamental group of the closed surface. -/
def pi : Subgroup (Perm T.Circle) := Subgroup.closure {p | ∃ γ ∈ T.deck, T.push γ = p}

/-- The classes of the punctured surface, which are the lifts of the classes of the closed one. -/
def mod : Subgroup (Perm T.Circle) := Subgroup.closure {g | ∃ φ, IsLift T T φ ∧ T.act φ = g}

/-- Once the punctures are filled in, the lifts of a simple arc join up to form lines. This is the line through `a`. -/
def wall (a : Chord) : T.Circle := T.push (T.position a.1) (T.point a)

/-- The wall that the axis of the curve `γ` becomes once the punctures are filled in. -/
def axis (γ : Perm Cusp) : T.Circle := Classical.epsilon fun x : T.Circle => T.push (T.position x.chord.2) = T.push γ

namespace Circle

variable {T} (x y : T.Circle)

/-- The same arc in the other direction, which is the other end of the wall. -/
def rev : T.Circle := T.point x.chord.swap

/-- The push along the arc `x`, which translates along the wall `x`. This is the paper's `P_ℓ` or its inverse. -/
def push : Perm T.Circle := T.push (T.position x.chord.2)

/-- The points strictly on the left of the wall. -/
def side : Set T.Circle := {z | Ccw x z x.rev}

/-- The two walls cross. As arcs, they close up to curves that cross at the puncture. -/
def Transverse : Prop := Linked x x.rev y y.rev

/-- Each of the two walls lies on the left of the other. -/
def Facing : Prop := Ccw x y.rev y ∧ Ccw x y x.rev

/-- The wall `y` lies on the left of `x`, and its own left side lies further away. -/
def Nested : Prop := Ccw x y y.rev ∧ Ccw x y.rev x.rev

/-- All the walls, in both directions, that cover the same curve of the closed surface as `x`. -/
def walls : Set T.Circle := {y | ∃ p ∈ T.pi, y = p x ∨ y = p x.rev}

/-- Among the regions between the walls of the curve of `x`, one has both `x` and `y` as sides, and lies on their
left. -/
def Adjacent : Prop := y ∈ x.walls ∧ x.Facing y ∧ ∀ z ∈ x.walls, ¬ (x.Nested z ∧ z.Facing y)

end Circle

/-- The class `f` has finite order on the closed surface. -/
def ClosedPeriodic (f : Perm Cusp) : Prop := ∃ n : ℕ, 0 < n ∧ T.act f ^ n ∈ T.pi

/-- The curve under the wall `x` has a finite orbit on the closed surface. -/
def ClosedFiniteOrbit (f : Perm Cusp) (x : T.Circle) : Prop := ∃ n : ℕ, 0 < n ∧ ∃ p ∈ T.pi, (T.act f ^ n) x = p x

/-- On the closed surface, the class `f` is neither periodic nor reducible. -/
def ClosedPseudoAnosov (f : Perm Cusp) : Prop := ¬ T.ClosedPeriodic f ∧ ∀ x, ¬ T.ClosedFiniteOrbit f x

end Triangulation

/-- On the closed surfaces, the class `ψ` from `T` to `T'` conjugates `f` to `f'`. -/
structure ClosedConjugates (T T' : Triangulation) (ψ f f' : Perm Cusp) : Prop where
  isLift : IsLift T T' ψ
  mem : T'.act (ψ * f * ψ⁻¹ * f'⁻¹) ∈ T'.pi

end MappingClasses
