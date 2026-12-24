import AESIndependence.Rounds.Mixes

/-! # Inversion and the scalings of one word -/

noncomputable section
namespace AESIndependence
open Equiv
open Subgroup (normalizer)

variable {F : Type} [Field F]

variable (F) in
/-- Inversion in the field, with `0⁻¹ = 0`. -/
def inversion : Perm F := Equiv.inv F

@[simp] theorem inversion_apply (x : F) : inversion F x = x⁻¹ := rfl

@[simp] theorem inversion_inv : (inversion F)⁻¹ = inversion F := rfl

/-- Multiplication by a constant that is not zero. -/
def scale : Fˣ →* Perm F := MulAction.toPermHom Fˣ F

@[simp] theorem scale_apply (c : Fˣ) (x : F) : scale c x = c * x := rfl

variable (F) in
/-- The group `D` of the scalings. -/
def scalings : Subgroup (Perm F) := scale.range

theorem scale_mem (c : Fˣ) : scale c ∈ scalings F := ⟨c, rfl⟩

theorem inversion_mul_scale (c : Fˣ) : inversion F * scale c = scale c⁻¹ * inversion F := by
  ext x
  simp only [Perm.mul_apply, inversion_apply, scale_apply, mul_inv, Units.val_inv_eq_inv_val]

theorem scalings_normalize : scalings F ≤ normalizer (translations F) := by
  rintro _ ⟨c, rfl⟩
  exact linear_normalizes ⟨scale c, mul_add (c : F)⟩

theorem inversion_normalizes : inversion F ∈ normalizer (scalings F) := by
  have slide (c : Fˣ) : inversion F * scale c * (inversion F)⁻¹ = scale c⁻¹ :=
    mul_inv_eq_of_eq_mul (inversion_mul_scale c)
  refine fun x => ⟨by rintro ⟨c, rfl⟩; exact ⟨_, (slide c).symm⟩, fun ⟨c, hc⟩ => ⟨c⁻¹, ?_⟩⟩
  rw [← inv_inv c, ← slide] at hc
  exact mul_left_cancel (mul_right_cancel hc)

end AESIndependence
