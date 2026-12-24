import FourSphere.Definitions.PiecewiseLinear
import FourSphere.Semilinear.Formula

/-!
# Semilinear sets, and computable families of them

A set is *semilinear* if it is a finite union of sets that are cut out by linear inequalities with integer coefficients.
A continuous map with a semilinear graph is a piecewise linear map with rational data. A family of such sets or maps is
*effective* if an algorithm finds the inequalities.
-/
noncomputable section

namespace FourSphere

open Complexity

/-- The elements of the type are tuples of real numbers. -/
class RealTuple (X : Type) where
  dim : ℕ
  entries : X ≃ R dim

/-- A normed space with finitely many coordinates, in which the norm is the largest absolute value of a coordinate. -/
class Coords (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] extends RealTuple E where
  entries_add : ∀ x y, entries (x + y) = entries x + entries y
  entries_smul : ∀ (c : ℝ) x, entries (c • x) = c • entries x
  norm_entries : ∀ x, ‖entries x‖ = ‖x‖

open RealTuple

variable {α X Y E F : Type} [Coded α] [RealTuple X] [RealTuple Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] {n : ℕ}

instance : RealTuple ℝ := ⟨1, (Equiv.funUnique (Fin 1) ℝ).symm⟩

instance : RealTuple (R n) := ⟨n, .refl _⟩

instance : RealTuple (X × Y) := ⟨dim X + dim Y, (entries.prodCongr entries).trans (Fin.appendEquiv _ _)⟩

instance : Coords ℝ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun x => pi_norm_const (ι := Fin 1) x⟩

instance : Coords (R n) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem norm_append {m : ℕ} (x : R m) (y : R n) : ‖Fin.append x y‖ = max ‖x‖ ‖y‖ :=
  (Fin.appendIsometry (α := ℝ) m n).isometry.norm_map_of_map_zero
    (funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _))) (x, y)

instance : Coords (E × F) where
  entries_add x y := show Fin.append (entries (x.1 + y.1)) (entries (x.2 + y.2)) =
      Fin.append (entries x.1) (entries x.2) + Fin.append (entries y.1) (entries y.2) from
    funext (Fin.addCases (by simp [Coords.entries_add]) (by simp [Coords.entries_add]))
  entries_smul c x := show Fin.append (entries (c • x.1)) (entries (c • x.2)) =
      c • Fin.append (entries x.1) (entries x.2) from
    funext (Fin.addCases (by simp [Coords.entries_smul]) (by simp [Coords.entries_smul]))
  norm_entries x := (norm_append (entries x.1) (entries x.2)).trans (by
    rw [Coords.norm_entries, Coords.norm_entries, Prod.norm_def])

/-- The coordinates, as a linear isometry. -/
def Coords.coord : E ≃ₗᵢ[ℝ] R (dim E) :=
  { entries with map_add' := entries_add, map_smul' := entries_smul, norm_map' := norm_entries }

instance (priority := low) Coords.finiteDimensional : FiniteDimensional ℝ E :=
  (coord (E := E)).symm.toLinearEquiv.finiteDimensional

/-- The values that a tuple gives to the variables of a formula: its entries, and then zeros. -/
def RealTuple.values (x : X) (i : ℕ) : ℝ := if h : i < dim X then entries x ⟨i, h⟩ else 0

/-- A finite union of sets that are cut out by linear inequalities with integer coefficients. -/
def IsSemilinear (S : Set E) : Prop := ∃ φ : Formula, ∀ x, x ∈ S ↔ φ.Holds (values x)

/-- A map with a semilinear graph. -/
def IsSemilinearMap (f : E → F) : Prop := IsSemilinear {p : E × F | f p.1 = p.2}

/-- A point with rational coordinates. -/
def IsRational (c : E) : Prop := IsSemilinear {x | c = x}

/-- A computable family of semilinear sets. -/
def Effective (S : α → Set E) : Prop := ∃ φ : α → Formula, TuringComputable φ ∧ ∀ a x, x ∈ S a ↔ (φ a).Holds (values x)

/-- A computable family of semilinear maps. -/
def EffectiveMap (f : α → E → F) : Prop := Effective fun a => {p : E × F | f a p.1 = p.2}

/-- A computable family of rational points. -/
def EffectivePoint (c : α → E) : Prop := Effective fun a => {x | c a = x}

end FourSphere
