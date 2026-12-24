import Lueck.Definitions.Construction
import Shared.Algebra.Groups.FreeProduct

/-!
# Walks on the grid

The position of a walk, and the fact that the closed walks form a free group on the rectangles.
-/

noncomputable section

open Monoid Multiplicative

namespace Lueck.Setting

variable {S : Setting}

theorem d_lt_card : S.d < (Finset.univ : Finset S.F).card := by
  have := S.prime.out.two_le
  have := S.h_large
  rw [Finset.card_univ, card_F, d, sq]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

@[simp] theorem u₁_zero : S.u₁ 0 = 1 := map_one Coprod.inl
@[simp] theorem u₂_zero : S.u₂ 0 = 1 := map_one Coprod.inr
theorem u₁_add (s t : S.F) : S.u₁ (s + t) = S.u₁ s * S.u₁ t := map_mul Coprod.inl _ _
theorem u₂_add (s t : S.F) : S.u₂ (s + t) = S.u₂ s * S.u₂ t := map_mul Coprod.inr _ _
theorem u₁_neg (t : S.F) : S.u₁ (-t) = (S.u₁ t)⁻¹ := map_inv Coprod.inl _
theorem u₂_neg (t : S.F) : S.u₂ (-t) = (S.u₂ t)⁻¹ := map_inv Coprod.inr _

/-- Induction on the steps of a walk. -/
@[elab_as_elim] theorem walk_induction {C : S.G → Prop} (g : S.G) (one : C 1) (row : ∀ g t, C g → C (g * S.u₁ t))
    (column : ∀ g t, C g → C (g * S.u₂ t)) : C g := by
  suffices ∀ g', C g' → C (g' * g) by simpa using this 1 one
  induction g using Coprod.induction_on with
  | inl t => exact fun g => row g t.toAdd
  | inr t => exact fun g => column g t.toAdd
  | mul a b ha hb => exact fun g hg => mul_assoc g a b ▸ hb _ (ha g hg)

/-- The first coordinate of the position. -/
def x (g : S.G) : S.F := (S.position g).1.toAdd

/-- The second coordinate of the position. -/
def y (g : S.G) : S.F := (S.position g).2.toAdd

@[simp] theorem x_one : x (1 : S.G) = 0 := by simp [x]
@[simp] theorem y_one : y (1 : S.G) = 0 := by simp [y]
@[simp] theorem x_mul (g g' : S.G) : x (g * g') = x g + x g' := by simp [x]
@[simp] theorem y_mul (g g' : S.G) : y (g * g') = y g + y g' := by simp [y]
@[simp] theorem x_inv (g : S.G) : x g⁻¹ = -x g := by simp [x]
@[simp] theorem y_inv (g : S.G) : y g⁻¹ = -y g := by simp [y]
@[simp] theorem x_u₁ (t : S.F) : x (S.u₁ t) = t := by simp [x, position, u₁]
@[simp] theorem y_u₁ (t : S.F) : y (S.u₁ t) = 0 := by simp [y, position, u₁]
@[simp] theorem x_u₂ (t : S.F) : x (S.u₂ t) = 0 := by simp [x, position, u₂]
@[simp] theorem y_u₂ (t : S.F) : y (S.u₂ t) = t := by simp [y, position, u₂]

theorem mem_H {g : S.G} : g ∈ S.H ↔ x g = 0 ∧ y g = 0 := Prod.ext_iff

@[simp] theorem x_coe (g : S.H) : x g.val = 0 := (mem_H.1 g.2).1
@[simp] theorem y_coe (g : S.H) : y g.val = 0 := (mem_H.1 g.2).2

theorem index_H : S.H.index = S.q ^ 2 := by
  have onto : Function.Surjective S.position := fun (a, b) => ⟨Coprod.inl a * Coprod.inr b, by simp [position]⟩
  have card : Nat.card (Multiplicative S.F) = S.q := (Nat.card_eq_fintype_card (α := S.F)).trans S.card_F
  rw [H, Subgroup.index_ker, MonoidHom.range_eq_top.2 onto, Subgroup.card_top, Nat.card_prod, card, sq]

/-- The two ways to the far corner of a rectangle differ by the walk around it. -/
theorem γ_mul (a b : S.F) : (S.γ a b).val * S.u₂ b * S.u₁ a = S.u₁ a * S.u₂ b := by simp [γ, u₁_neg, u₂_neg]

/-- The kernel of a free product onto the direct product is free on the nontrivial commutators. -/
theorem bijective_lift_γ :
    Function.Bijective (FreeGroup.lift fun z : {a : S.F // a ≠ 0} × {b : S.F // b ≠ 0} => S.γ z.1 z.2) := by
  have same := DFunLike.congr_fun <| FreeGroup.ext_hom
    (S.H.subtype.comp (FreeGroup.lift fun z : {a : S.F // a ≠ 0} × {b : S.F // b ≠ 0} => S.γ z.1 z.2))
    (Coprod.ofCommutators (Multiplicative S.F) (Multiplicative S.F)) fun z => by
      refine .trans ?_ (Coprod.ofCommutators_of (A := Multiplicative S.F) (B := Multiplicative S.F) z).symm
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact congrArg₂ (_ * · * ·) (u₁_neg _) (u₂_neg _)
  refine ⟨fun w w' e => Coprod.ofCommutators_injective (A := Multiplicative S.F) (B := Multiplicative S.F) ?_,
    fun g => ?_⟩
  · exact (same w).symm.trans ((congrArg Subtype.val e).trans (same w'))
  · obtain ⟨w, hw⟩ := Coprod.range_ofCommutators.ge g.2
    exact ⟨w, Subtype.ext ((same w).trans hw)⟩

/-- A homomorphism from `H` can take any values on the rectangles that are not degenerate. -/
theorem exists_hom {Q : Type*} [Group Q] (f : S.F → S.F → Q) (hf : ∀ a b, a = 0 ∨ b = 0 → f a b = 1) :
    ∃ φ : S.H →* Q, ∀ a b, φ (S.γ a b) = f a b := by
  let e := MulEquiv.ofBijective _ (bijective_lift_γ (S := S))
  refine ⟨(FreeGroup.lift fun z => f z.1.1 z.2.1).comp e.symm.toMonoidHom, fun a b => ?_⟩
  by_cases h : a = 0 ∨ b = 0
  · rw [hf a b h, show S.γ a b = 1 by rcases h with rfl | rfl <;> simp [γ, u₁_neg, u₂_neg], map_one]
  · have : S.γ a b = e (.of (⟨a, (not_or.1 h).1⟩, ⟨b, (not_or.1 h).2⟩)) := by simp [e]
    rw [this]
    simp

variable (S) in
/-- The group `H` is free of rank `(q - 1)²`. -/
theorem nonempty_mulEquiv_freeGroup : Nonempty (S.H ≃* FreeGroup (Fin ((S.q - 1) ^ 2))) := by
  classical
  have card : Fintype.card ({a : S.F // a ≠ 0} × {b : S.F // b ≠ 0}) = (S.q - 1) ^ 2 := by simp [card_F, q, sq]
  exact ⟨(MulEquiv.ofBijective _ bijective_lift_γ).symm.trans
    (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq card))⟩

end Lueck.Setting
