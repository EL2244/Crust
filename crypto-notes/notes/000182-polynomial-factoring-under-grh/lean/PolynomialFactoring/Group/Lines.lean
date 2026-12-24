import PolynomialFactoring.Rank.Fix

/-!
# Objects of rank one as the points of a projective space

Interdefinable objects are the same point, and two independent ones span a line.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] (M : Coloring Ω)

/-- Three objects of rank one, any two of which are independent and determine the third. -/
structure Collinear (x : A) (y : B) (z : C) : Prop where
  dims : M.rank x = 1 ∧ M.rank y = 1 ∧ M.rank z = 1 ∧ M.rank (x, y, z) = 2
  det : M.Determines (x, y) z ∧ M.Determines (x, z) y ∧ M.Determines (y, z) x

/-- `p` and `q` meet in a point: both determine the same object of rank one. -/
def Meet (p : A) (q : B) : Prop :=
  ∃ (C : Type) (_ : Coding Ω C) (_ : M.Short 900 C) (e : C), M.rank e = 1 ∧ M.Determines p e ∧ M.Determines q e

variable {M}

/-- Both halves, in the form that the tactic `ranks` reads. -/
theorem Collinear.facts {x : A} {y : B} {z : C} (h : M.Collinear x y z) :
    (M.rank x = 1 ∧ M.rank y = 1 ∧ M.rank z = 1 ∧ M.rank (x, y, z) = 2) ∧
      M.Determines (x, y) z ∧ M.Determines (x, z) y ∧ M.Determines (y, z) x := ⟨h.dims, h.det⟩

@[invariant] theorem invariant_collinear [M.Short 100 A] [M.Short 100 B] [M.Short 100 C] :
    M.Invariant () fun p : A × B × C => M.Collinear p.1 p.2.1 p.2.2 := by
  simp only [fun (x : A) (y : B) (z : C) => Iff.intro (Collinear.facts (M := M) (x := x) (y := y) (z := z))
    fun h => ⟨h.1, h.2⟩]
  invariant

end PolynomialFactoring.Coloring
