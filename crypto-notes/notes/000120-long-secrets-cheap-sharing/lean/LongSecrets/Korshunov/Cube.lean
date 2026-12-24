import Mathlib
/-!
# The levels of the Boolean lattice, and its up-sets
-/
namespace LongSecrets
open Finset
open scoped FinsetFamily

/-- A family of sets of parties. -/
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

/-- The sets of size `j`. -/
def level (n j : ℕ) : Family n := powersetCard j univ

open scoped Classical in
/-- The families that are closed under taking supersets. These are the access structures and the family of all sets. -/
noncomputable def upSets (n : ℕ) : Finset (Family n) := {Γ : Family n | IsUpperSet (Γ : Set (Finset (Fin n)))}

variable {n j : ℕ} {x y : Finset (Fin n)} {Γ : Family n}

/-- The upper neighbours of `x`, which are the sets made by adding one element. -/
def above (x : Finset (Fin n)) : Family n := ∂⁺ {x}

@[simp] theorem mem_level : x ∈ level n j ↔ #x = j := mem_powersetCard_univ

@[simp] theorem card_level : #(level n j) = n.choose j := by simp [level]

theorem mem_upSets : Γ ∈ upSets n ↔ IsUpperSet (Γ : Set (Finset (Fin n))) := by simp [upSets]

theorem card_upSets_pos : 0 < #(upSets n) := card_pos.2 ⟨∅, by simp [mem_upSets, isUpperSet_empty]⟩

theorem mem_above : y ∈ above x ↔ x ⊆ y ∧ #y = #x + 1 := by simp [above, mem_upShadow_iff_exists_mem_card_add_one]

theorem above_eq_image : above x = xᶜ.image (insert · x) := sup_singleton

theorem card_above : #(above x) = n - #x := by
  rw [above_eq_image, card_image_of_injOn (insert_inj_on' x), card_compl, Fintype.card_fin]

/-- A set of size `j + 1` has `j + 1` lower neighbours. -/
theorem card_below (hy : y ∈ level n (j + 1)) : #{x ∈ level n j | y ∈ above x} = j + 1 := by
  rw [mem_level] at hy
  rw [show {x ∈ level n j | y ∈ above x} = powersetCard j y by ext x; simp [mem_above, hy]; tauto]
  simp [hy]

/-- The edges that go down from `U`, counted from their lower ends. -/
theorem sum_card_above_inter {U : Family n} (hU : U ⊆ level n (j + 1)) : ∑ x ∈ level n j, #(above x ∩ U) = #U * (j + 1) := by
  simp only [inter_comm _ U, ← filter_mem_eq_inter (s := U), card_filter]
  rw [sum_comm]
  exact sum_const_nat fun y hy => by rw [← card_filter, card_below (hU hy)]

end LongSecrets
