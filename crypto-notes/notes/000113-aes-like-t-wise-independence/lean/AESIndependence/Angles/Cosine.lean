import AESIndependence.Angles.Representation

/-! # The angle between two subgroups -/

noncomputable section
namespace AESIndependence
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [Finite G]

/-- **Definition 8.1.** The cosine of the angle between `X` and `Y` in `U` is at most `c`. That is, in every
representation, once the vectors that `U` fixes are set aside, a vector fixed by `X` and a vector fixed by `Y` make an
angle whose cosine is at most `c`. -/
structure CosLE (U X Y : Subgroup G) (c : ℝ) : Prop where
  left_le : X ≤ U
  right_le : Y ≤ U
  nonneg : 0 ≤ c
  inner_le : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) {f g : E},
    ρ.Fixed X f → ρ.Fixed Y g → ρ.avg U f = 0 → ⟪f, g⟫ ≤ c * (‖f‖ * ‖g‖)

end AESIndependence
