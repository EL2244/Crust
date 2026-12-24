import Mathlib
import Shared.LinearAlgebra.Subspaces
/-!
# Spaces of forms (Section 7)

The forms make up a finite vector space `E` over `𝔽₂`. A point gives every form a value, linearly. The paper's linear
assignment to a space `X` is represented by a point that extends it, so two points stand for the same assignment when
they agree on `X`.
-/
noncomputable section
namespace DenseCNF
open Submodule

scoped notation "𝔽₂" => ZMod 2

variable (E : Type) [AddCommGroup E] [Module 𝔽₂ E]

abbrev Space := Submodule 𝔽₂ E

abbrev Point := Module.Dual 𝔽₂ E

instance [Finite E] : Finite (Point E) := DFunLike.finite _
instance [Finite E] (X : Space E) : Finite (E ⧸ X) := .of_surjective _ X.mkQ_surjective

variable {E} {X Y X' Y' : Space E}

/-- The points `x` and `y` give the same value to every form of `X`. -/
abbrev Agree (X : Space E) (x y : Point E) : Prop := Set.EqOn x y X

/-! ## Dimension -/

/-- `Module.finrank` as a function of the subspace instead of its type, so that the subspace can be rewritten. -/
def dim (X : Space E) : ℕ := Module.finrank 𝔽₂ X

/-- The paper's `dim(Y | X)`: the number of independent forms that `Y` adds to `X`. -/
def dimOver (Y X : Space E) : ℕ := dim (X ⊔ Y) - dim X

@[simp] theorem dim_bot : dim (⊥ : Space E) = 0 := finrank_bot _ _

@[simp] theorem dimOver_bot : dimOver Y ⊥ = dim Y := by simp [dimOver]

theorem dimOver_of_le (h : Y ≤ X) : dimOver Y X = 0 := by simp [dimOver, sup_eq_left.2 h]

theorem dim_span_le (s : Finset E) : dim (Submodule.span 𝔽₂ (s : Set E)) ≤ s.card := finrank_span_finset_le_card s

theorem dim_span_singleton_le (f : E) : dim (Submodule.span 𝔽₂ {f}) ≤ 1 := by simpa using dim_span_le {f}

variable [Finite E]

@[gcongr] theorem dim_mono (h : X ≤ Y) : dim X ≤ dim Y := finrank_mono h

theorem dim_lt_dim (h : X < Y) : dim X < dim Y := finrank_lt_finrank_of_lt h

theorem eq_of_le_of_dim_le (h : X ≤ Y) (hd : dim Y ≤ dim X) : X = Y := eq_of_le_of_finrank_le h hd

theorem dim_eq_zero : dim X = 0 ↔ X = ⊥ := finrank_eq_zero

theorem dim_sup_add_dim_inf (X Y : Space E) : dim (X ⊔ Y) + dim (X ⊓ Y) = dim X + dim Y :=
  finrank_sup_add_finrank_inf_eq X Y

theorem dim_sup_le (X Y : Space E) : dim (X ⊔ Y) ≤ dim X + dim Y := Nat.le.intro (dim_sup_add_dim_inf X Y)

theorem dimOver_add_dim (Y X : Space E) : dimOver Y X + dim X = dim (X ⊔ Y) :=
  Nat.sub_add_cancel (dim_mono le_sup_left)

theorem dimOver_add_dim_inf (Y X : Space E) : dimOver Y X + dim (Y ⊓ X) = dim Y := by
  have := dimOver_add_dim Y X
  have := dim_sup_add_dim_inf X Y
  rw [inf_comm]; omega

theorem cast_dimOver (Y X : Space E) : (dimOver Y X : ℝ) = dim (X ⊔ Y) - dim X := Nat.cast_sub (dim_mono le_sup_left)

theorem dimOver_le_dim (Y X : Space E) : dimOver Y X ≤ dim Y := Nat.le.intro (dimOver_add_dim_inf Y X)

/-- `dim(Y | X)` is nondecreasing in `Y` and nonincreasing in `X`. -/
theorem dimOver_mono (hY : Y ≤ Y') (hX : X' ≤ X) : dimOver Y X ≤ dimOver Y' X' := by
  have : dimOver Y X ≤ dimOver Y' X := Nat.sub_le_sub_right (dim_mono (sup_le_sup_left hY X)) _
  have := dimOver_add_dim_inf Y' X
  have := dimOver_add_dim_inf Y' X'
  have := dim_mono (inf_le_inf_left Y' hX)
  omega

/-- `dim(Y | X)` is the dimension of `Y` modulo `X`. -/
theorem dim_map {E' : Type} [AddCommGroup E'] [Module 𝔽₂ E'] (π : E →ₗ[𝔽₂] E') (Y : Space E) :
    dim (Y.map π) = dimOver Y (LinearMap.ker π) :=
  Nat.add_right_cancel ((finrank_map_add_finrank_inf_ker π Y).trans (dimOver_add_dim_inf Y _).symm)

end DenseCNF
