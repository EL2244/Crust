import FourierGrowth.Existence.Setting
import FourierGrowth.Triangulated.Stability
/-!
# Forgetting and adding a variable

The property (Twist), and the parts of Lemma 4.2 that follow formally from the list in `Setting.lean`.
-/
namespace FourierGrowth
open CategoryTheory Limits Real Set Arrows

variable {C D : Type*}
  [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {ϑ : ℝ} [Arrows C ϑ] [Arrows D ϑ]

/-- **(Twist)** The twist by `k` adds `k ϑ` to the phase of a semistable object. -/
def Slicing.Twist (P : Slicing C) : Prop :=
  ∀ (k : ℤ) {φ E}, P.semistable φ E → P.semistable (φ + k * ϑ) ((twist k).obj E)

namespace Slicing.Twist
variable {P : Slicing C} (twists : P.Twist) {E : C} {b : ℝ}
include twists

theorem within (k : ℤ) {I J : Set ℝ} (hE : P.within I E) (maps : ∀ φ ∈ I, φ + k * ϑ ∈ J) :
    P.within J ((twist k).obj E) :=
  P.turn_within (.of_isTriangulated _) (twists k) hE maps

variable [IsTriangulated C]

theorem turns (k : ℤ) : P.cuts.TurnedBy (twist k) (k * ϑ) :=
  .of_maps (.of_isTriangulated _) (fun h => twists.within k h (by simp)) fun h => twists.within k h (by simp)

theorem above (hE : P.cuts.above b E) : P.cuts.above (b - ϑ) ((twist (-1)).obj E) :=
  P.cuts.above_mono ((twists.turns (-1)).above.2 hE) (by push_cast; linarith)

theorem atMost (hE : P.cuts.atMost b E) (nonneg : 0 ≤ ϑ) : P.cuts.atMost b ((twist (-1)).obj E) :=
  P.cuts.atMost_mono ((twists.turns (-1)).atMost.2 hE) (by push_cast; linarith)

end Slicing.Twist

namespace NewVariable
variable (V : NewVariable ϑ C D) {X Y : C} {E : D}

/-- **Lemma 4.2 (a).** Forgetting the variable does not make an object vanish. -/
theorem isZero_of_Res (zero : IsZero (V.Res.obj E)) : IsZero E :=
  have := V.isLE_Res.1 (standard.isLE_of_isZero zero 0)
  have := V.isGE_Res.1 (standard.isGE_of_isZero zero 1)
  standard.isZero E 0 1

/-- **Lemma 4.2 (a).** Res Ind X is an extension of X(-1) by `X`. -/
theorem triangle_Res_Ind (X : C) : IsExtension X (V.Res.obj (V.Ind.obj X)) ((twist (-1)).obj X) :=
  ⟨_, V.unit_triangle X⟩

/-- **Lemma 4.2 (a).** Negating the variable does not change the arrow. -/
theorem Z_negate (E : D) : Z (V.negate.obj E) = Z E := by rw [← V.Z_Res, Z_additive.congr (V.Res_negate E), V.Z_Res]

/-- **Lemma 4.2 (a).** A free variable adds a turned copy of the arrow. -/
theorem Z_Ind (X : C) : Z (V.Ind.obj X) = (1 + arrow (-ϑ)) * Z X := by
  rw [← V.Z_Res, Z_additive (V.triangle_Res_Ind X), Z_twist, add_mul, one_mul]
  simp [arrow]

/-- So it turns the arrow by exactly ϑ/2, and multiplies its length by 2 cos (ϑ/2). -/
theorem across_Ind (γ : ℝ) (X : C) : across γ (Z (V.Ind.obj X)) = 2 * cos (ϑ / 2) * across (γ + ϑ / 2) (Z X) := by
  rw [Z_Ind, one_add_arrow, smul_mul_assoc, map_smul, across_arrow_mul, sub_neg_eq_add, smul_eq_mul]

/-- **Lemma 4.2 (b).** -/
theorem orthogonal_Ind (orth : X ⟂ V.Res.obj E) : V.Ind.obj X ⟂ E :=
  fun _ => (V.adjunction.homEquiv X E).injective ((orth _).trans (orth _).symm)

/-- **Lemma 4.2 (c).** -/
theorem triangle_Ind_Res (E : D) : IsExtension ((twist (-1)).obj (V.negate.obj E)) (V.Ind.obj (V.Res.obj E)) E :=
  (V.counit_triangle E).elim fun _ t => t.isExtension

/-- **Lemma 4.2 (d).** Subtracting Ind X from `E` leaves an object `E'`. Once the variable is forgotten, it is `Y` with
X(-1) removed. It is also an extension of E^ι(-1)[1] by Ind Y. -/
theorem subtract [IsTriangulated C] [IsTriangulated D] : IsExtension X (V.Res.obj E) Y →
    ∃ E', IsExtension (V.Ind.obj X) E E' ∧ IsExtension ((twist (-1)).obj X) Y (V.Res.obj E') ∧
      IsExtension (V.Ind.obj Y) E' (((twist (-1)).obj (V.negate.obj E))⟦(1 : ℤ)⟧) := by
  rintro ⟨i, p, t⟩
  obtain ⟨E', _, cone⟩ := exists_cone (V.Ind.map i ≫ V.adjunction.counit.app E)
  obtain ⟨_, unit⟩ := V.unit_triangle X
  obtain ⟨_, counit⟩ := V.counit_triangle E
  obtain ⟨_, counit⟩ := counit.rotate
  obtain ⟨_, _, first, -⟩ := unit.octahedron (v := p) (by simpa using t) (cone.map V.Res)
  obtain ⟨_, _, second, -⟩ := (t.map V.Ind).octahedron cone counit
  exact ⟨E', cone.isExtension, first.isExtension, second.isExtension⟩

end NewVariable

end FourierGrowth
