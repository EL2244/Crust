import OneWayActions.Definitions.Oracles
import Shared.Cryptography.Definitions.Encodings

/-!
# One-way and pseudorandom group actions

Groups act on the left here, so the paper's `x g` is `A.act g⁻¹ x`. The samples have the same law either way, but an attacker
on one-wayness writes the inverse of the element that it would write in the paper.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

/-- An action of `G` on all the bit strings of one length, with an invariant distribution of points. A point is its own
string, so encodings are unique and there is no membership to test. -/
structure Action (G : Type) [Group G] where
  length : ℕ
  act : G →* Equiv.Perm (Str length)
  points : Law (Str length)
  invariant : ∀ g, points.map (act g) = points

namespace Action

section OneGroup
variable {G : Type} [Group G] (A : Action G)

/-- The action is free on the points that can be drawn. -/
def Free : Prop := ∀ x ∈ A.points.support, ∀ g, A.act g x = x → g = 1

/-- The probability of the orbit of `x`. -/
def orbitMass (x : Str A.length) : ℝ := A.points.pr fun y => ∃ g, A.act g x = y

variable [Finite G] (O : Oracle) (S : ℝ)

/-- The pair `(x, g x)`, for `x` drawn from `μ` and a uniform `g`. -/
def sample (μ : Law (Str A.length)) : Law (Str A.length × Str A.length) := μ.bind fun x => law fun g => (x, A.act g x)

/-- Given `(x, g x)` with `x` drawn from `μ`, it is hard to find any element that takes the first point to the second. -/
def OneWayFrom [Bits G] (μ : Law (Str A.length)) : Prop :=
  O.HardToSolve S (A.sample μ) fun (x, y) (g : G) => A.act g x = y

/-- The action is one-way from a random point, and even from each fixed point that can be drawn. -/
protected def OneWay [Bits G] : Prop :=
  A.OneWayFrom O S A.points ∧ ∀ x ∈ A.points.support, A.OneWayFrom O S (.pure x)

/-- It is hard to tell `(x, g x)` from two independent points. This says something only if there are several orbits. -/
protected def Pseudorandom : Prop := O.HardToDistinguish S (A.sample A.points) (A.points.prod A.points)

/-- It is hard to tell `t` independent points, with their images under one secret `g`, from `2 t` independent points
(Definition 4.1). For `t ≥ 2` this says something even if there is only one orbit. -/
def PseudorandomOn (t : ℕ) : Prop :=
  O.HardToDistinguish S ((unif G).bind fun g => (A.points.map fun x => (x, A.act g x)).iid (Fin t))
    ((A.points.prod A.points).iid (Fin t))

end OneGroup

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Coded (G n)] (O : Oracle) (A : ∀ n, Action (G n))

/-- Machines with the oracle compute the actions and sample their points in polynomial time. -/
structure IsEfficient : Prop where
  length : PolyTime fun n => (A n).length
  act : O.Efficient fun n (p : G n × Str (A n).length) => (A n).act p.1 p.2
  points : O.Samples fun n => (A n).points

/-- There is an efficient transporter algorithm for the subgroups in `C`. Given two points and generators of such a
subgroup, it finds a member that takes the first point to the second, or reports that there is none. -/
def InvertsWithin (C : ∀ n, Subgroup (G n) → Prop) : Prop :=
  ∃ find : ∀ n, Str (A n).length × Str (A n).length × List (G n) → Option (G n), O.Efficient find ∧
    ∀ n x y generators H, H = Subgroup.closure {g | g ∈ generators} → C n H →
      match find n (x, y, generators) with
      | some h => h ∈ H ∧ (A n).act h x = y
      | none => ∀ h ∈ H, (A n).act h x ≠ y

end Action
end OneWayActions
