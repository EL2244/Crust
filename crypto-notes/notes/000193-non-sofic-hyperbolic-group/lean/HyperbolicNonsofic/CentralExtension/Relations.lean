import HyperbolicNonsofic.Construction

/-! # The relations of `E` -/

namespace HyperbolicNonsofic

/-- The relations (4.1), for elements `γ e` and `z` of any group. -/
structure Relations {Γ : Type} [Group Γ] (I : Finset K) (γ : Edge → Γ) (z : Γ) : Prop where
  involution : z ^ 2 = 1
  central : ∀ e, z * γ e = γ e * z
  triangle : ∀ g, γ (edge g 0) * γ (edge g 1) * γ (edge g 2) = z ^ (φ I g).val

end HyperbolicNonsofic
