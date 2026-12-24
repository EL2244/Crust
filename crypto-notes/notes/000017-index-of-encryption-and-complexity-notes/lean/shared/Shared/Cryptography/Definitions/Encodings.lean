import Shared.Cryptography.Definitions.Attackers

/-! # How further kinds of data are presented to a circuit -/

noncomputable section
namespace Cryptography
open Complexity

variable {X Y : Type} [Bits Y]

/-- `x` is written as `f x`, so that `f` and its inverse cost a circuit nothing. This is harmless if they are easy to
compute. The bits determine `x` if those of `Y` determine its elements (`Faithful`). -/
@[reducible] def bitsOfInjective (f : X → Y) (_ : Function.Injective f) : Bits X := ⟨Idx Y, fun i x => bit i (f x)⟩

/-- A member of a subset is written as itself. An attacker's outputs and queries must always lie in the subset, so
membership should be easy to test. -/
instance {p : Y → Prop} : Bits (Subtype p) := bitsOfInjective Subtype.val Subtype.val_injective

/-- A bijection is written as its table of values. -/
instance [Finite X] : Bits (X ≃ Y) := bitsOfInjective (fun π : X ≃ Y => (π : X → Y)) DFunLike.coe_injective

/-- An element of a disjoint union is written as two optional values, of which one is present. -/
instance [Bits X] : Bits (X ⊕ Y) :=
  bitsOfInjective (fun s : X ⊕ Y => (s.getLeft?, s.getRight?)) (by rintro (_ | _) (_ | _) <;> simp)

end Cryptography
