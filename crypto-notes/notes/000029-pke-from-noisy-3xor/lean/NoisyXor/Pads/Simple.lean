import Shared.Complexity.Math.F2

/-! # Simple functions of several blocks

A function of blocks `y p` is simple if it is a short sum of products in which each factor ignores its own block. With two
blocks, the number of products is the rank. -/

noncomputable section
namespace NoisyXor.Pads
open Complexity Finset

variable {P P' B : Type} [Fintype P] [Fintype P'] {c c' : ℕ}

/-- The function `h` does not depend on the block `p`. -/
abbrev Ignores (p : P) (h : (P → B) → F2) : Prop := DependsOn h {p}ᶜ

/-- `F` is a combination of `c` products, in each of which the factor `p` ignores the block `p`. -/
def IsSimple (c : ℕ) (F : (P → B) → F2) : Prop :=
  ∃ (used : Fin c → F2) (h : Fin c → P → (P → B) → F2), (∀ ι p, Ignores p (h ι p)) ∧ ∀ y, F y = ∑ ι, used ι * ∏ p, h ι p y

namespace IsSimple
variable {F F' : (P → B) → F2}

theorem of_card_le {J : Type} [Fintype J] (few : Fintype.card J ≤ c) (used : J → F2) (h : J → P → (P → B) → F2)
    (blind : ∀ ι p, Ignores p (h ι p)) (eq : ∀ y, F y = ∑ ι, used ι * ∏ p, h ι p y) : IsSimple c F := by
  obtain ⟨e⟩ : Nonempty (J ↪ Fin c) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  refine ⟨Function.extend e used 0, Function.extend e h 0, fun ι p => ?_, fun y => (eq y).trans ?_⟩
  · by_cases hit : ∃ j, e j = ι
    · obtain ⟨j, rfl⟩ := hit
      rw [e.injective.extend_apply]
      exact blind j p
    · rw [Function.extend_apply' _ _ _ hit]
      exact fun _ _ _ => rfl
  · exact Fintype.sum_of_injective e e.injective _ _ (fun ι hι => by rw [Function.extend_apply' _ _ _ hι]; exact zero_mul _)
      fun j => by rw [e.injective.extend_apply, e.injective.extend_apply]

theorem zero : IsSimple c fun _ : P → B => 0 := ⟨0, 0, fun _ _ _ _ _ => rfl, by simp⟩

theorem mono (h : IsSimple c F) (le : c ≤ c') : IsSimple c' F :=
  let ⟨used, h, blind, eq⟩ := h; of_card_le (by simpa using le) used h blind eq

theorem const_mul (h : IsSimple c F) (b : F2) : IsSimple c fun y => b * F y :=
  let ⟨used, h, blind, eq⟩ := h; ⟨fun ι => b * used ι, h, blind, fun y => by simp only [eq, mul_sum, mul_assoc]⟩

theorem add (h : IsSimple c F) (h' : IsSimple c' F') : IsSimple (c + c') fun y => F y + F' y := by
  obtain ⟨used, h, blind, eq⟩ := h
  obtain ⟨used', h', blind', eq'⟩ := h'
  exact of_card_le (J := Fin c ⊕ Fin c') (by simp) (Sum.elim used used') (Sum.elim h h')
    (by rintro (ι | ι); exacts [blind ι, blind' ι]) fun y => by simp [eq, eq', Fintype.sum_sum_type]

theorem sum {J : Type} [Fintype J] {F : J → (P → B) → F2} (h : ∀ j, IsSimple c (F j)) :
    IsSimple (Fintype.card J * c) fun y => ∑ j, F j y := by
  choose used h blind eq using h
  exact of_card_le (J := J × Fin c) (by simp) (fun ι => used ι.1 ι.2) (fun ι => h ι.1 ι.2) (fun ι => blind ι.1 ι.2)
    fun y => by simp only [eq, Fintype.sum_prod_type]

/-- If there is a block at all, then one factor can absorb the coefficient. -/
theorem exists_products [Nonempty P] (h : IsSimple c F) :
    ∃ h : Fin c → P → (P → B) → F2, (∀ ι p, Ignores p (h ι p)) ∧ ∀ y, F y = ∑ ι, ∏ p, h ι p y := by
  classical
  obtain ⟨used, h, blind, eq⟩ := h
  obtain ⟨p₀⟩ := ‹Nonempty P›
  refine ⟨fun ι p y => (if p = p₀ then used ι else 1) * h ι p y,
    fun ι p y y' same => by simp only [blind ι p same], ?_⟩
  simp only [eq, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, implies_true]

/-- It is enough to be simple in some of the blocks, for every value of the others. -/
theorem of_left [Nonempty P] {F : (P → B) → (P' → B) → F2} (h : ∀ y', IsSimple c (F · y')) :
    IsSimple c fun y : P ⊕ P' → B => F (y ∘ .inl) (y ∘ .inr) := by
  choose h blind eq using fun y' => (h y').exists_products
  refine ⟨1, fun ι => Sum.elim (fun p y => h (y ∘ .inr) ι p (y ∘ .inl)) 1, ?_, fun y => by simp [eq, Fintype.prod_sum_type]⟩
  rintro ι (p | p) y y' same
  · have others : y ∘ Sum.inr = y' ∘ Sum.inr := funext fun p' => same _ Sum.inr_ne_inl
    simp only [Sum.elim_inl, others]
    exact blind _ ι p fun p' ne => same _ (by simpa using ne)
  · rfl

theorem of_right [Nonempty P'] {F : (P → B) → (P' → B) → F2} (h : ∀ y, IsSimple c (F y)) :
    IsSimple c fun y : P ⊕ P' → B => F (y ∘ .inl) (y ∘ .inr) := by
  obtain ⟨used, h, blind, eq⟩ := of_left (F := fun y' y => F y y') h
  refine ⟨used, fun ι p y => h ι p.swap (y ∘ Sum.swap), fun ι p y y' same => blind _ _ fun p' ne => same _ ?_,
    fun y => (eq (y ∘ Sum.swap)).trans (sum_congr rfl fun ι _ => congrArg _ ?_)⟩
  · rintro rfl
    exact ne (Sum.swap_swap _).symm
  · rw [Fintype.prod_sum_type, Fintype.prod_sum_type, mul_comm]
    rfl

end IsSimple
end NoisyXor.Pads
