import Foundations.Math.F2

/-! # Types with polynomially many elements

A block has only O(log N) bits, so there are only polynomially many blocks, and the same is true of tuples of them. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

/-- The type α has at most B^e elements. The exponent is found by following the structure of the type. -/
class IsSmall (B : ℕ) (α : Type) (e : outParam ℕ) : Prop where
  finite : Finite α
  nat_card_le : Nat.card α ≤ B ^ e

/-- B can serve as the base of such bounds. -/
class IsBase (B : ℕ) : Prop where
  two_le : 2 ≤ B

variable {B a b e e' : ℕ} {α β : Type}

theorem IsBase.pow_le [h : IsBase B] (le : e ≤ e') : B ^ e ≤ B ^ e' :=
  Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_two h.two_le) le

theorem IsBase.add_le [h : IsBase B] (ha : a ≤ B ^ e) (hb : b ≤ B ^ e') : a + b ≤ B ^ (max e e' + 1) := by
  have := ha.trans (IsBase.pow_le (Nat.le_max_left e e'))
  have := hb.trans (IsBase.pow_le (Nat.le_max_right e e'))
  have := Nat.mul_le_mul_left (B ^ max e e') h.two_le
  rw [Nat.pow_succ]
  omega

theorem IsBase.one_le [IsBase B] : 1 ≤ B ^ e := IsBase.pow_le (B := B) (Nat.zero_le e)

namespace IsSmall

theorem card_le (B : ℕ) (α : Type) [Fintype α] [h : IsSmall B α e] : Fintype.card α ≤ B ^ e := by
  rw [← Nat.card_eq_fintype_card]
  exact h.nat_card_le

theorem of_card_le [Fintype α] (h : Fintype.card α ≤ B) : IsSmall B α 1 :=
  ⟨inferInstance, by rwa [Nat.card_eq_fintype_card, Nat.pow_one]⟩

theorem fin (h : a ≤ B) : IsSmall B (Fin a) 1 := of_card_le (by rwa [Fintype.card_fin])

theorem of_injective [IsBase B] {f : α → β} (inj : Injective f) [h : IsSmall B β e] (le : e ≤ e' := by omega) :
    IsSmall B α e' :=
  have := h.finite
  ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans (h.nat_card_le.trans (IsBase.pow_le le))⟩

instance prod [h : IsSmall B α e] [h' : IsSmall B β e'] : IsSmall B (α × β) (e + e') :=
  have := h.finite
  have := h'.finite
  ⟨inferInstance, by rw [Nat.card_prod, Nat.pow_add]; exact Nat.mul_le_mul h.nat_card_le h'.nat_card_le⟩

instance sum [IsBase B] [h : IsSmall B α e] [h' : IsSmall B β e'] : IsSmall B (α ⊕ β) (max e e' + 1) :=
  have := h.finite
  have := h'.finite
  ⟨inferInstance, by rw [Nat.card_sum]; exact IsBase.add_le h.nat_card_le h'.nat_card_le⟩

instance subtype [IsBase B] [h : IsSmall B α e] {p : α → Prop} : IsSmall B {a // p a} e :=
  of_injective (h := h) Subtype.val_injective le_rfl

theorem sigma {γ : α → Type} [Fintype α] [IsSmall B α e] (h : ∀ a, IsSmall B (γ a) e') : IsSmall B (Σ a, γ a) (e + e') := by
  have := fun a => (h a).finite
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_sigma, Nat.pow_add]
  refine (sum_le_sum fun a _ => (h a).nat_card_le).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le B α)

theorem pi {γ : Fin a → Type} (h : ∀ i, IsSmall B (γ i) e) : IsSmall B (∀ i, γ i) (e * a) := by
  have := fun i => (h i).finite
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_pi, Nat.pow_mul]
  refine (prod_le_prod fun i _ => (h i).nat_card_le).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]

end IsSmall

end ManyRounds
