import MappingClasses.Cover.Defs

/-!
# Arcs

An oriented arc, simple or not, is represented by any of its lifts, which is a chord between two cusps. As in Section
6.1 we think of it as a geodesic, so two arcs cross exactly if they have lifts whose ends alternate on the circle.
Unlike the paper, we let a set that describes an arc system mention an arc more than once.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A lift of an oriented arc. -/
abbrev Chord : Type := Cusp × Cusp

namespace Triangulation

variable (T : Triangulation)

/-- The two chords are lifts of the same oriented arc. -/
def SameArc (a b : Chord) : Prop := ∃ γ ∈ T.deck, γ a.1 = b.1 ∧ γ a.2 = b.2

/-- The two arcs do not cross. -/
def Apart (a b : Chord) : Prop := ∀ γ ∈ T.deck, ¬ Linked a.1 a.2 (γ b.1) (γ b.2)

/-- The chord is a lift of a simple arc. -/
structure IsArc (a : Chord) : Prop where
  ne : a.1 ≠ a.2
  apart : T.Apart a a

/-- The chords in `A` are lifts of simple arcs that do not cross each other. -/
structure IsArcSystem (A : Set Chord) : Prop where
  ne : ∀ a ∈ A, a.1 ≠ a.2
  apart : ∀ a ∈ A, ∀ b ∈ A, T.Apart a b

end Triangulation

end MappingClasses
