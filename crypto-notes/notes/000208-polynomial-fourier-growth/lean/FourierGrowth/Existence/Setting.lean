import FourierGrowth.Triangulated.Triangles
/-!
# What the inductive step uses (Section 4.1)

The passage from `n - 1` to `n` variables uses only the properties of the categories that are listed here. The folder
`Modules` proves them for the categories Dₙ.
-/
namespace FourierGrowth
open CategoryTheory Limits

/-- Every object has an arrow `Z`, and twists E(k) that turn the arrow by kϑ. The objects are bounded complexes. -/
class Arrows (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (ϑ : outParam ℝ) where
  /-- The central charge. -/
  Z : C → ℂ
  Z_additive : IsAdditive Z
  /-- The twist E ↦ E(k). -/
  twist : ℤ → C ⥤ C
  [twist_commShift : ∀ k, (twist k).CommShift ℤ]
  [twist_isTriangulated : ∀ k, (twist k).IsTriangulated]
  [twist_isEquivalence : ∀ k, (twist k).IsEquivalence]
  /-- Equation (4.1). -/
  Z_twist : ∀ (k : ℤ) E, Z ((twist k).obj E) = Complex.exp ((k * ϑ : ℝ) * Complex.I) * Z E
  /-- The standard t-structure of Fact 3.1 (d). -/
  standard : Triangulated.TStructure C
  bounded : ∀ E, standard.bounded E
  twist_isLE : ∀ (k : ℤ) {E ν}, standard.IsLE E ν → standard.IsLE ((twist k).obj E) ν

attribute [instance_reducible, instance] Arrows.twist_commShift
attribute [instance] Arrows.twist_isTriangulated Arrows.twist_isEquivalence
export Arrows (twist)

open Arrows in
/-- **Lemma 4.2.** The category `D` has one variable more than `C`, and that variable turns arrows by `ϑ`. -/
structure NewVariable (ϑ : ℝ) (C D : Type*)
    [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [Arrows C ϑ] [Arrows D ϑ] where
  /-- Forget the variable. -/
  Res : D ⥤ C
  [Res_commShift : Res.CommShift ℤ]
  [Res_isTriangulated : Res.IsTriangulated]
  /-- Add it as a free variable. -/
  Ind : C ⥤ D
  [Ind_commShift : Ind.CommShift ℤ]
  [Ind_isTriangulated : Ind.IsTriangulated]
  /-- Negate the variable: the equivalence ι. -/
  negate : D ⥤ D
  [negate_commShift : negate.CommShift ℤ]
  [negate_isTriangulated : negate.IsTriangulated]
  [negate_isEquivalence : negate.IsEquivalence]
  /-- (a) Forgetting the variable loses neither any cohomology nor the arrow. -/
  isLE_Res : ∀ {E ν}, standard.IsLE (Res.obj E) ν ↔ standard.IsLE E ν
  isGE_Res : ∀ {E ν}, standard.IsGE (Res.obj E) ν ↔ standard.IsGE E ν
  Z_Res : ∀ E, Z (Res.obj E) = Z E
  Res_negate : ∀ E, Res.obj (negate.obj E) ≅ Res.obj E
  Res_twist : ∀ k E, Res.obj ((twist k).obj E) ≅ (twist k).obj (Res.obj E)
  /-- (b) `Ind` is left adjoint to `Res`. -/
  adjunction : Ind ⊣ Res
  /-- (a) The unit has the cone X(-1). -/
  unit_triangle : ∀ X, ∃ p : Res.obj (Ind.obj X) ⟶ (twist (-1)).obj X, IsTriangle (adjunction.unit.app X) p
  /-- (c) The counit has the cocone E^ι(-1). -/
  counit_triangle : ∀ E, ∃ κ : (twist (-1)).obj (negate.obj E) ⟶ Ind.obj (Res.obj E),
    IsTriangle κ (adjunction.counit.app E)

open NewVariable in
attribute [instance] Res_commShift Res_isTriangulated Ind_commShift Ind_isTriangulated negate_commShift
  negate_isTriangulated negate_isEquivalence

end FourierGrowth
