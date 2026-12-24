import FourierGrowth.Triangulated.Triangles
/-!
# Classes of objects, and symmetries (Section 3.1)

All classes of objects that occur in the proof are closed under extensions. They are moved by three symmetries: the
shift, the twist and the negation of a variable.
-/
namespace FourierGrowth
open CategoryTheory Limits

variable {C D : Type*}
  [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {X Y E : C}

/-! ## Classes that are closed under extensions -/

/-- The class contains zero and is closed under extensions. -/
class ExtClosed (𝒳 : ObjectProperty C) : Prop where
  zero (𝒳) : ∀ {X}, IsZero X → 𝒳 X
  extension (𝒳) : ∀ {X E Y}, IsExtension X E Y → 𝒳 X → 𝒳 Y → 𝒳 E

namespace ExtClosed
variable (𝒳 : ObjectProperty C)

/-- Mathlib says the same with three conditions. -/
instance (priority := low) [𝒳.IsTriangulatedClosed₂] [𝒳.ContainsZero] [𝒳.IsClosedUnderIsomorphisms] : ExtClosed 𝒳 :=
  ⟨𝒳.prop_of_isZero, fun ⟨_, _, _, t⟩ => 𝒳.ext_of_isTriangulatedClosed₂ _ t⟩

variable [ExtClosed 𝒳]

theorem congr (e : X ≅ Y) (hX : 𝒳 X) : 𝒳 Y :=
  extension 𝒳 ((IsExtension.self_zero X).congr (.refl _) e (.refl _)) hX (zero 𝒳 (isZero_zero C))

theorem congr_iff (e : X ≅ Y) : 𝒳 X ↔ 𝒳 Y := ⟨congr 𝒳 e, congr 𝒳 e.symm⟩

instance (F : D ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] : ExtClosed (𝒳.inverseImage F) :=
  ⟨fun h => zero 𝒳 (F.map_isZero h), fun t => extension 𝒳 (t.map F)⟩

instance (T : C) : ExtClosed (Orthogonal T) := ⟨fun h => h.eq_zero_of_tgt, IsExtension.orthogonal_right⟩

end ExtClosed

/-- The extension closure ⟨S⟩. -/
inductive extClosure (S : ObjectProperty C) : ObjectProperty C
  | basic {E : C} : S E → extClosure S E
  | zero {E : C} : IsZero E → extClosure S E
  | extension {X E Y : C} : IsExtension X E Y → extClosure S X → extClosure S Y → extClosure S E

variable {S S' : ObjectProperty C}

instance : ExtClosed (extClosure S) := ⟨.zero, .extension⟩

theorem extClosure_le (𝒳 : ObjectProperty C) [ExtClosed 𝒳] (basic : ∀ X, S X → 𝒳 X) (hE : extClosure S E) : 𝒳 E :=
  extClosure.rec (basic _) (ExtClosed.zero 𝒳) (fun t _ _ => ExtClosed.extension 𝒳 t) hE

theorem orthogonal_extClosure (basic : ∀ X Y, S X → S' Y → X ⟂ Y) (hX : extClosure S X) (hY : extClosure S' Y) :
    X ⟂ Y := fun f =>
  extClosure_le (extClosure S').leftOrthogonal
    (fun X hX _ f hY => extClosure_le (Orthogonal X) (basic X · hX) hY f) hX f hY

/-! ## Symmetries -/

/-- An autoequivalence that respects extensions. This includes the shift, which changes the signs of a triangle. -/
structure IsSymmetry (σ : C ⥤ C) : Prop where
  isEquivalence : σ.IsEquivalence
  isExtension : ∀ {X E Y}, IsExtension (σ.obj X) (σ.obj E) (σ.obj Y) ↔ IsExtension X E Y

theorem isSymmetry_shift : IsSymmetry (shiftFunctor C (1 : ℤ)) :=
  ⟨inferInstance, fun t => t.unrotate.unrotate.unrotate, fun t => t.shift 1⟩

namespace IsSymmetry

theorem of_isTriangulated (σ : C ⥤ C) [σ.CommShift ℤ] [σ.IsTriangulated] [σ.IsEquivalence] : IsSymmetry σ :=
  ⟨inferInstance, .of_map σ, fun t => t.map σ⟩

variable {σ : C ⥤ C} (symmetry : IsSymmetry σ)
include symmetry

theorem surjective (Y : C) : σ.essImage Y := symmetry.isEquivalence.essSurj.mem_essImage Y

theorem orthogonal : σ.obj X ⟂ σ.obj Y ↔ X ⟂ Y :=
  have := symmetry.isEquivalence
  orthogonal_map_iff σ

theorem isZero (zero : IsZero X) : IsZero (σ.obj X) := (symmetry.orthogonal.2 zero.eq_zero_of_src).isZero

protected theorem extClosure (basic : ∀ X, S X → S' (σ.obj X)) (hE : extClosure S E) : extClosure S' (σ.obj E) := by
  induction hE with
  | basic h => exact .basic (basic _ h)
  | zero h => exact .zero (symmetry.isZero h)
  | extension t _ _ hX hY => exact .extension (symmetry.isExtension.2 t) hX hY

end IsSymmetry

end FourierGrowth
