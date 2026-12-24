import Mathlib

/-!
# Loops as chords of a circle

Take a surface with a base point on its boundary. The universal cover is a disc, and the lifts of the base point lie on
the circle around it, one for each element of the fundamental group. So the group is circularly ordered, and left
multiplication preserves the circular order. The lifts of a loop `s` are the chords from `u` to `u * s`, and two loops
can be drawn apart exactly when no two of their chords cross. This is all that the proof uses of topology.

We cut the circle at `1` to get a linear order. It compares the directions in which two loops leave the base point.
-/

namespace BraidConjugacy

section
variable {α : Type*} [LinearOrder α]

/-- The points `a`, `b`, `c` are distinct and lie in this order around the circle, which is the line with its ends joined. -/
def Cyc (a b c : α) : Prop := (LinearOrder.toCircularOrder α).sbtw a b c

theorem cyc_def {a b c : α} : Cyc a b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b := .rfl

/-- The chord from `a` to `b` crosses the chord from `c` to `d`. Chords with a common end do not cross. -/
def Cross (a b c d : α) : Prop := Cyc a c b ∧ Cyc a b d ∨ Cyc a d b ∧ Cyc a b c

theorem Cross.symm {a b c d : α} (h : Cross a b c d) : Cross c d a b := by grind (splits := 30) [Cross, cyc_def]

end

/-- The linear order of the group comes from a left-invariant circular order, cut at `1`. -/
class CircularGroup (G : Type*) [Group G] [LinearOrder G] : Prop where
  one_le (a : G) : 1 ≤ a
  cyc_mul (g : G) {a b c : G} : Cyc a b c → Cyc (g * a) (g * b) (g * c)

variable {G : Type*} [Group G] [LinearOrder G]

theorem Cross.mul [CircularGroup G] {a b c d : G} (h : Cross a b c d) (g : G) : Cross (g * a) (g * b) (g * c) (g * d) :=
  have k {a b c : G} := CircularGroup.cyc_mul g (a := a) (b := b) (c := c)
  h.imp (.imp k k) (.imp k k)

/-- The crossings of the loops `r` and `s`. A crossing is named by the loop `u` that follows `r` up to it and then
returns to the base point backwards along `s`. -/
def crossings (r s : G) : Set G := {u | Cross 1 r u (u * s)}

/-- The loops `r` and `s` meet only at the base point. -/
def Apart (r s : G) : Prop := ∀ u, u ∉ crossings r s

/-- The loop `x` does not cross itself. -/
def Simple (x : G) : Prop := Apart x x

/-- The closest returns of `r` to the transversal `s`: the crossings whose loops are simple. They are the crossings that
lie nearer to the start of `s` than all earlier ones, as in the paper's Lemma 10.3. -/
def returns (r s : G) : Set G := {u | u ∈ crossings r s ∧ Simple u}

end BraidConjugacy
