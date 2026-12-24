import Superlinear.Definitions
import Shared.Complexity.Circuit.Boolean
import Shared.Complexity.Bits.Binary

/-! # Types of bit strings

A sum ranges over all strings of some length. It is convenient to let it range over any type `α` that is built from bits
by pairs and arrays; `len α` is its number of bits. A proposition counts as one bit, so `HasCirc P s` says that `s`
gates test the property `P`. -/

noncomputable section
namespace Superlinear
open Complexity

/-- Every string of bits stands for exactly one element. -/
class Strings (α : Type) : Type 1 extends Bits α where
  bijective : Function.Bijective (bits (α := α))

attribute [instance 50] Strings.toBits

variable {α β : Type}

instance (priority := 50) Strings.faithful [Strings α] : Faithful α := ⟨Strings.bijective.1⟩

/-- The element with the given bits. -/
def ofBits (α : Type) [Strings α] (v : Idx α → F2) : α := (Strings.bijective.2 v).choose

@[simp] theorem bit_ofBits [Strings α] (v : Idx α → F2) (i : Idx α) : bit i (ofBits α v) = v i :=
  congrFun (Strings.bijective.2 v).choose_spec i

theorem ext_bits [Bits α] [Faithful α] {x y : α} (h : ∀ i, bit i x = bit i y) : x = y := Faithful.inj (funext h)

/-- The string of zeros. -/
def blank (α : Type) [Strings α] : α := ofBits α 0

instance (priority := 50) Strings.nonempty [Strings α] : Nonempty α := ⟨blank α⟩

instance : Strings F2 := { bijective := ⟨Faithful.inj, LinearBits.surj⟩ }

instance : Strings Unit := { bijective := ⟨Faithful.inj, fun _ => ⟨(), funext fun i => Empty.elim i⟩⟩ }

instance : Strings Bool :=
  { bijective := ⟨Faithful.inj, fun v => ⟨decide (v () = 1), funext fun _ =>
      (by decide : ∀ b : F2, (if decide (b = 1) = true then 1 else 0) = b) (v ())⟩⟩ }

instance [Strings α] [Strings β] : Strings (α × β) :=
  { bijective := ⟨Faithful.inj, fun v => ⟨(ofBits α fun i => v (.inl i), ofBits β fun i => v (.inr i)), funext fun
      | .inl i => bit_ofBits _ i
      | .inr i => bit_ofBits _ i⟩⟩ }

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i, Strings (α i)] : Strings (∀ i, α i) :=
  { bijective := ⟨Faithful.inj, fun v => ⟨fun i => ofBits (α i) fun j => v ⟨i, j⟩, funext fun p => bit_ofBits _ p.2⟩⟩ }

open Classical in
/-- A proposition is the bit 1 if it holds. -/
scoped instance propBits : Bits Prop := ⟨Unit, fun _ P => if P then 1 else 0⟩

@[simp] theorem len_prop : len Prop = 1 := Nat.card_unique (α := Unit)

@[simp high] theorem len_word (k : ℕ) : len (Word k) = k := by simp

theorem card_strings (α : Type) [Strings α] [Fintype α] : Fintype.card α = 2 ^ len α := by
  classical
  simpa [card_idx] using Fintype.card_of_bijective (Strings.bijective (α := α))

@[simp high] theorem card_word (k : ℕ) {_ : Fintype (Word k)} : Fintype.card (Word k) = 2 ^ k := by
  rw [card_strings, len_word]

/-! ## Reading a string as an element of another type -/

/-- A numbering of the bits. -/
def place (α : Type) [Bits α] : Idx α ≃ Fin (len α) := Fintype.equivFinOfCardEq card_idx

/-- The bits of `x`, cut off or padded with zeros, as an element of `β`. -/
def recode (β : Type) [Strings β] [Bits α] (x : α) : β :=
  ofBits β fun j => if h : (place β j).val < len α then bit ((place α).symm ⟨_, h⟩) x else 0

theorem recode_recode [Strings α] [Strings β] (h : len α ≤ len β) (x : α) : recode α (recode β x) = x :=
  ext_bits fun i => by simp [recode, (place α i).2.trans_le h]

theorem recode_injective [Strings α] [Strings β] (h : len α ≤ len β) : Function.Injective (recode β : α → β) :=
  Function.LeftInverse.injective (recode_recode h)

/-- Types of the same length are the same, up to the order of the bits. -/
def recodeEquiv [Strings α] [Strings β] (h : len α = len β) : α ≃ β :=
  ⟨recode β, recode α, recode_recode h.le, recode_recode h.ge⟩

@[fun_prop] theorem isProj_recode [Bits α] [Strings β] : IsProj (recode β : α → β) := by
  intro j
  by_cases h : (place β j).val < len α
  · simpa only [recode, bit_ofBits, dite_eq_left h] using bit_mem_inputs _
  · simpa only [recode, bit_ofBits, dite_eq_right h] using const_mem_inputs 0

end Superlinear
