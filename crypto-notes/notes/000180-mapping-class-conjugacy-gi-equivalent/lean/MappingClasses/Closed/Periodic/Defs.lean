import MappingClasses.Closed.Pushing.Defs
import MappingClasses.Periodic.Defs

/-!
# Nielsen's invariants on a closed surface

As on a punctured surface, the invariants are read off the circle at infinity (see the remarks after Definition 7.1).
The points that a periodic class fixes correspond to its lifts of finite order, up to conjugation by the fundamental
group. We call such a lift a *rotation* only if it has order `n ≥ 2` and turns by `2π / n`, and we count the *centres*
of the rotations over each power of the class. These numbers determine the multiset of rotation types.

The rest of the language comes from `Closed/Pushing/Defs`. A point `x` of the circle stands for three things: an
oriented simple arc at the puncture, the *curve* to which this arc closes up, and the lift of that curve from `x.rev` to
`x`, which we call a *wall*. The *side* of a wall is the open interval of the circle on its left. The group `T.pi` is
the fundamental group, whose members we call *loops* or *pushes*, and `T.mod` consists of the lifts of all classes.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation) (f : Perm Cusp)

/-- The order of a periodic class on the closed surface. -/
def closedOrder : ℕ := orderMod T.pi (T.act f)

/-- All lifts of all powers of `f`. This is the paper's `Ĝ`. -/
def extended : Subgroup (Perm T.Circle) := Subgroup.closure (insert (T.act f) T.pi)

/-- The lifts of `f ^ j` that turn the circle by the least positive angle that their order allows. -/
def rotations (j : ℕ) : Set (Perm T.Circle) := {ψ | ψ * (T.act f ^ j)⁻¹ ∈ T.pi ∧ ∃ n, IsRotation ψ n}

/-- The conjugates of a lift by the fundamental group. For a rotation, they stand for its centre on the surface. -/
def centre (ψ : Perm T.Circle) : Set (Perm T.Circle) := {ψ' | ∃ p ∈ T.pi, p * ψ * p⁻¹ = ψ'}

variable {T} in
theorem centre_eq_centre_iff {ψ χ : Perm T.Circle} : T.centre ψ = T.centre χ ↔ χ ∈ T.centre ψ := by
  refine ⟨fun eq => eq ▸ ⟨1, one_mem _, by simp⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact Set.ext fun _ => ⟨fun ⟨r, hr, eq⟩ => ⟨_, mul_mem hr (inv_mem hp), by simp [← eq, mul_assoc]⟩,
    fun ⟨r, hr, eq⟩ => ⟨_, mul_mem hr hp, by simp [← eq, mul_assoc]⟩⟩

/-- The number of points about which `f ^ j` turns by the least positive angle that its order allows. -/
def closedCentres (j : ℕ) : ℕ := (T.centre '' T.rotations f j).ncard

/-- Nielsen's invariants (Definition 7.1). The number of edges stands for the genus, and the length of the list is the
order. -/
def closedInvariants : ℕ × List ℕ := (T.size, (List.range (T.closedOrder f)).map (T.closedCentres f))

/-- All walls, in both directions, over all images of the curve `x`. -/
def lines (x : T.Circle) : Set T.Circle := {y | ∃ g ∈ T.extended f, y = g x ∨ y = g x.rev}

/-- The curve `x` crosses none of its images, so that its orbit is a curve system. -/
def Reduces (x : T.Circle) : Prop := ∀ g ∈ T.extended f, ¬ x.Transverse (g x)

variable {T} in
/-- The wall `y` crosses `x` from right to left. Its left side begins within that of `x`, and reaches further. -/
def Circle.Follows (y x : T.Circle) : Prop := Ccw x y x.rev ∧ Ccw x.rev y.rev x

variable {T} in
/-- The curves `x` and `y` cross at most `n` times: up to translation along `x`, at most `n` walls of `y` follow it. -/
def Circle.CrossesAtMost (x y : T.Circle) (n : ℕ) : Prop :=
  ∃ L : List T.Circle, L.length ≤ n ∧ ∀ z ∈ y.walls, z.Follows x → ∃ k : ℤ, (x.push ^ k) z ∈ L

end Triangulation

end MappingClasses
