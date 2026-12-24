import Shared.Complexity.Bits.Basic

/-! # Registers

A register is a finite type whose elements are written as distinct bit strings. A circuit holds a superposition of its
elements on `len α` qubits, and never sees the strings that stand for no element. -/

noncomputable section
namespace Shared.Quantum
open Complexity

/-- A finite nonempty type whose elements are written as distinct bit strings. -/
class Register (α : Type) : Type 1 where
  [toBits : Bits α]
  [toFintype : Fintype α]
  [toDecidableEq : DecidableEq α]
  [toNonempty : Nonempty α]
  [toFaithful : Faithful α]

attribute [reducible, instance 50] Register.toBits Register.toFintype Register.toDecidableEq
attribute [instance 50] Register.toNonempty Register.toFaithful

variable {α β ι κ : Type}

instance : Register Unit := {}
instance : Register Bool := {}
instance [Register α] [Register β] : Register (α × β) := {}
instance [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Register (α i)] : Register (∀ i, α i) := {}
instance [Fintype ι] [DecidableEq ι] [Nonempty ι] : Register (Hot ι) := {}

/-- The bijection only renames the positions of the bits, so a circuit applies it without any gate. -/
def IsWiring [Bits α] [Bits β] (e : α ≃ β) : Prop := ∃ w : Idx α ≃ Idx β, ∀ i a, bit (w i) (e a) = bit i a

end Shared.Quantum
