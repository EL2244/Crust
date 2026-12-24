import ShannonKEM.Background.TermOfSum
import ShannonKEM.Specification.Sampler.FirstPassingDraw
import ShannonKEM.Background.ReadingOrder
/-! This file proves `cn_swap`: for types `α` and `β`, the number of elements of `α ⊕ β` that
satisfy a predicate equals the number of elements of `β ⊕ α` that satisfy it after the two halves
are swapped. -/
noncomputable section
namespace ShannonKEM.Tables
variable {α β : Type}
/-- Exchanging the two halves of the positions does not change a count. -/
theorem cn_swap (p : α ⊕ β → Prop) : Nat.card {x : β ⊕ α // p x.swap} = Nat.card {x // p x} :=
  Nat.card_congr ((Equiv.sumComm β α).subtypeEquiv fun _ => Iff.rfl)
end ShannonKEM.Tables
end
