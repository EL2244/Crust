import Superlinear.Gates.Numbers

/-! # Lists with gaps, and letters (Section 17.2)

A circuit has room for a fixed number of items, so each location has a flag that says whether it holds a real item or a
dummy. Such a *list with gaps* is a function `ι → Bool × α`. We seldom care where in the list an item is, so we describe
a list by its *totals*, the sums of all functions over its items. Two lists hold the same items if they have the same
totals.

A *letter* is an item that consists of a destination and a word. In the paper's send-receive, a receiver obtains the
word of one sender with its key. Here it obtains the sum of all these words, its *inbox*. This is the same if there is
one sender. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι ι' α β K : Type} [Fintype ι] [Fintype ι'] [DecidableEq K] {v : ℕ}

/-! ## Lists with gaps -/

/-- The sum of `φ` over the items of the list `x`. -/
def total (x : ι → Bool × α) (φ : α → ℕ) : ℕ := ∑ i, if (x i).1 then φ (x i).2 else 0

/-- The number of items in the list. -/
abbrev numItems (x : ι → Bool × α) : ℕ := total x fun _ => 1

/-- Applies a function to each item. -/
def mapItems (f : α → β) (x : ι → Bool × α) (i : ι) : Bool × β := ((x i).1, f (x i).2)

@[gate_rule] theorem hasCirc_mapItems {γ : Type} [Bits α] [Bits β] [Bits γ] {f : α → β} {x : γ → ι → Bool × α} {s : ℕ}
    (wiring : HasCirc f 0) (circuit : HasCirc x s) : HasCirc (fun z => mapItems f (x z)) s := by
  have free : HasCirc (mapItems (ι := ι) f) 0 := by unfold mapItems; gates
  exact (free.comp circuit).mono (by omega)

theorem numItems_eq_card (x : ι → Bool × α) : numItems x = (univ.filter fun i => (x i).1).card :=
  (card_filter _ _).symm

theorem total_eq_zero {x : ι → Bool × α} {φ : α → ℕ} : total x φ = 0 ↔ ∀ i, (x i).1 → φ (x i).2 = 0 := by
  simp only [total, sum_eq_zero_iff, mem_univ, true_imp_iff, ite_eq_right_iff]

theorem total_of_no_items {x : ι → Bool × α} (empty : numItems x = 0) (φ : α → ℕ) : total x φ = 0 :=
  total_eq_zero.2 fun i present => absurd (total_eq_zero.1 empty i present) one_ne_zero

theorem total_sumElim (x : ι → Bool × α) (y : ι' → Bool × α) (φ : α → ℕ) :
    total (Sum.elim x y) φ = total x φ + total y φ := Fintype.sum_sum_type _

/-! ## Letters -/

/-- A flag, a destination in `K`, and a word of `v` bits. -/
abbrev Letter (K : Type) (v : ℕ) : Type := Bool × K × Word v

/-- The sum of the words that are sent to `p`, as numbers. -/
def inbox (x : ι → Letter K v) (p : K) : ℕ := total x fun a => if a.1 = p then num a.2 else 0

theorem exists_of_inbox_ne_zero {x : ι → Letter K v} {p : K} (h : inbox x p ≠ 0) :
    ∃ i, (x i).1 ∧ (x i).2.1 = p :=
  by_contra fun nobody => h (total_eq_zero.2 fun i present => ite_eq_right fun same => nobody ⟨i, present, same⟩)

/-- If no other letter has the destination of the letter `i`, a sum over the letters for this destination has one
term. -/
theorem total_single {x : ι → Letter K v} {i : ι} (unique : ∀ j, (x j).1 → (x j).2.1 = (x i).2.1 → j = i)
    (ψ : Word v → ℕ) :
    total x (fun a => if a.1 = (x i).2.1 then ψ a.2 else 0) = if (x i).1 then ψ (x i).2.2 else 0 := by
  rw [total, Fintype.sum_eq_single i fun j other =>
    ite_eq_right_iff.2 fun present => ite_eq_right fun same => other (unique j present same)]
  simp

@[simp] theorem num_bin_zero : num (bin v 0) = 0 := num_bin (Nat.two_pow_pos v)

/-- If the destinations are distinct, an inbox is empty or holds the word of one letter. So a function `ψ` that vanishes
on the empty inbox may as well be applied to the letters. -/
theorem apply_inbox {x : ι → Letter K v} {p : K} (unique : ∀ i j, (x i).1 → (x j).1 → (x j).2.1 = (x i).2.1 → j = i)
    {ψ : Word v → ℕ} (empty : ψ (bin v 0) = 0) :
    ψ (bin v (inbox x p)) = total x fun a => if a.1 = p then ψ a.2 else 0 := by
  by_cases h : ∃ i, (x i).1 ∧ (x i).2.1 = p
  · obtain ⟨i, present, rfl⟩ := h
    rw [inbox, total_single (unique i · present), total_single (unique i · present), ite_eq_left present, ite_eq_left present,
      Complexity.bin_num]
  · have none (f : Word v → ℕ) : total x (fun a => if a.1 = p then f a.2 else 0) = 0 :=
      total_eq_zero.2 fun i present => ite_eq_right fun same => h ⟨i, present, same⟩
    rw [inbox, none, none, empty]

/-- An empty inbox, read as a location of a list with gaps, holds no item. -/
theorem recode_zero_flag [Strings α] : (recode (Bool × α) (bin v 0)).1 = false := by
  have zero (j : Idx (Word v)) : bit j (bin v 0) = 0 := by show binDigit 0 _ = 0; simp [binDigit]
  have flag : bit (.inl () : Idx (Bool × α)) (recode (Bool × α) (bin v 0)) = 0 :=
    (bit_ofBits _ _).trans (by simp only [zero, dite_eq_ite, ite_self])
  exact (by decide : ∀ b : Bool, (if b then (1 : F2) else 0) = 0 → b = false) _ flag

end Superlinear.Recursion
