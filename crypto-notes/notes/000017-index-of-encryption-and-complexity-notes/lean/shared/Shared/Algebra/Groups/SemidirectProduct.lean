import Shared.Algebra.Groups.Subgroups

/-!
# Wreath products

An element `⟨n, g⟩` of the semidirect product `N ⋊[φ] G` stands for the product `n g`, and `g n g⁻¹ = φ g n`.
-/

variable {N G H : Type*} [Group N] [Group G] [Group H]

theorem SemidirectProduct.lift_apply {φ : G →* MulAut N} (f : N →* H) (k : G →* H) (h) (a : N ⋊[φ] G) :
    lift f k h a = f a.left * k a.right := rfl

/-- `mulAutArrow` permutes the coordinates. -/
@[simp high] theorem mulAutArrow_apply_eq {α : Type*} [MulAction G α] (g : G) (f : α → N) (a : α) :
    mulAutArrow g f a = f (g⁻¹ • a) := rfl

variable (N G) in
/-- The wreath product of `N` with a group `G` that acts on `α`. For infinite `α` it is the unrestricted one. -/
abbrev WreathProduct (α : Type*) [MulAction G α] : Type _ := (α → N) ⋊[mulAutArrow] G
